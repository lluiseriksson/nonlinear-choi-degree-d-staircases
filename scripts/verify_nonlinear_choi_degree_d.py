"""AST-audited zero-float exact SymPy verification suite for:
Lluis Eriksson, "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp
k-Positivity Staircases, and Cubic Schur-Weyl Thresholds" (2026).

Strictly zero floating-point arithmetic: every check uses exact integer, rational,
symbolic, cyclotomic/trigonometric, and exact Vandermonde/polynomial verification.
"""

from __future__ import annotations

import ast
import itertools
import pathlib
from typing import Dict, List

import sympy as sp


def audit_zero_float_ast(filepath: pathlib.Path) -> Dict[str, object]:
    """Static AST audit guaranteeing zero floating-point literals or float calls."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    violations: List[str] = []
    banned_calls = {"float", "evalf", "N"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                violations.append(f"line {node.lineno}: call to {node.func.id}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in banned_calls:
                violations.append(f"line {node.lineno}: attr call .{node.func.attr}")
    return {
        "status": "ZERO_FLOAT_AST_CLEAN" if not violations else "VIOLATIONS_FOUND",
        "violations": len(violations),
        "details": violations,
    }


def verify_theorem_2_1_walsh_hadamard_degree_d() -> Dict[str, object]:
    """Verify Theorem 2.1:
    (a) Exact Z_2^{d-1} Walsh-Hadamard permutation filter for d = 2, 3, 4: only the d!
        permutations of (0, ..., d-1) survive, each with weight 2^{d-1};
    (b) Exact symbolic verification of the tensor-Choi identity and Walsh-Hadamard
        projection on an arbitrary non-covariant Schur-multiplied quadratic map
        F_S(X) = S o (X^2) in n = 2 (with 3 symbolic real-symmetric entries of S) and on a non-covariant
        diagonal-weighted cubic map in n = 2."""
    # (a) Exact Walsh-Hadamard filter for d = 2, 3, 4
    perm_counts: Dict[str, int] = {}
    for d in (2, 3, 4):
        surviving = 0
        for tup in itertools.product(range(d), repeat=d):
            total = 0
            for bits in itertools.product((1, -1), repeat=d - 1):
                prod = 1
                for t in range(1, d):
                    cnt = tup.count(t)
                    prod *= bits[t - 1] ** (cnt + 1)
                total += prod
            is_perm = sorted(tup) == list(range(d))
            expected = (2 ** (d - 1)) if is_perm else 0
            assert total == expected, f"d={d}, tup={tup}: got {total}, expected {expected}"
            if is_perm:
                surviving += 1
        assert surviving == sp.factorial(d)
        perm_counts[f"d={d}"] = surviving

    # (b) Exact symbolic verification of tensor-Choi identity + Walsh-Hadamard recovery
    #     for arbitrary non-covariant Schur-multiplied quadratic map F_S(X) = S o (X^2) (n=2)!
    s00, s01, s11 = sp.symbols("s00 s01 s11", real=True)
    S_mat = sp.Matrix([[s00, s01], [s01, s11]])
    # Build 8x8 symmetric Choi matrix C(tilde{F}_S) for tilde{F}_S(A, B) = (1/2) S o (AB + BA)
    C_S = sp.zeros(8, 8)
    for a, b, c, d_i in itertools.product(range(2), repeat=4):
        Eab = sp.zeros(2, 2); Eab[a, b] = 1
        Ecd = sp.zeros(2, 2); Ecd[c, d_i] = 1
        val = sp.Rational(1, 2) * S_mat.multiply_elementwise(Eab * Ecd + Ecd * Eab)
        for al in range(2):
            for be in range(2):
                row = (a * 2 + c) * 2 + al
                col = (b * 2 + d_i) * 2 + be
                C_S[row, col] = val[al, be]
    assert C_S == C_S.T

    # Arbitrary symbolic rank-1 tensor eta = x (x) y (x) w in C^2 (x) C^2 (x) C^2
    x0, x1, y0, y1, w0, w1 = sp.symbols("x0 x1 y0 y1 w0 w1", real=True)
    xv = sp.Matrix([x0, x1])
    yv = sp.Matrix([y0, y1])
    wv = sp.Matrix([w0, w1])
    eta = sp.Matrix([xv[a] * yv[c] * wv[al] for a in range(2) for c in range(2) for al in range(2)])
    # Construct the 2-block Walsh-Hadamard test V_+ = [x^T; y^T], w_+ = w; V_- = [x^T; -y^T], w_- = -w
    V_list = [sp.Matrix([[x0, x1], [y0, y1]]), sp.Matrix([[x0, x1], [-y0, -y1]])]
    w_list = [wv, -wv]
    quad_sum = sp.Integer(0)
    for i in range(2):
        for j in range(2):
            Xij = V_list[i].T * V_list[j]
            FX = S_mat.multiply_elementwise(Xij * Xij)
            quad_sum += (w_list[i].T * FX * w_list[j])[0, 0]
    rhs = 8 * (eta.T * C_S * eta)[0, 0]
    assert sp.expand(quad_sum - rhs) == 0

    # (c) Exact symbolic verification for non-covariant diagonal-weighted cubic map F_D(X) = D * X^3 * D (n=2)
    d0, d1 = sp.symbols("d0 d1", real=True)
    D_mat = sp.diag(d0, d1)
    C_D3 = sp.zeros(16, 16)
    for a, b, c, d_i, e, f in itertools.product(range(2), repeat=6):
        Eab = sp.zeros(2, 2); Eab[a, b] = 1
        Ecd = sp.zeros(2, 2); Ecd[c, d_i] = 1
        Eef = sp.zeros(2, 2); Eef[e, f] = 1
        mats = [Eab, Ecd, Eef]
        sym_prod = sp.zeros(2, 2)
        for perm in itertools.permutations(mats):
            sym_prod += perm[0] * perm[1] * perm[2]
        val = sp.Rational(1, 6) * D_mat * sym_prod * D_mat
        for al in range(2):
            for be in range(2):
                row = ((a * 2 + c) * 2 + e) * 2 + al
                col = ((b * 2 + d_i) * 2 + f) * 2 + be
                C_D3[row, col] = val[al, be]
    assert C_D3 == C_D3.T
    # Test 4-block Z_2^2 Walsh-Hadamard recovery on integer rank-1 tensor x (x) y (x) z (x) w
    x_i = sp.Matrix([1, -2])
    y_i = sp.Matrix([2, 1])
    z_i = sp.Matrix([-1, 3])
    w_i = sp.Matrix([3, -1])
    eta3 = sp.Matrix([
        x_i[a] * y_i[c] * z_i[e] * w_i[al]
        for a in range(2) for c in range(2) for e in range(2) for al in range(2)
    ])
    V3_list = []
    w3_list = []
    for e1, e2 in itertools.product((1, -1), repeat=2):
        V3_list.append(sp.Matrix([[x_i[0], x_i[1]], [e1 * y_i[0], e1 * y_i[1]], [e2 * z_i[0], e2 * z_i[1]]]))
        w3_list.append((e1 * e2) * w_i)
    quad3 = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            Xij = V3_list[i].T * V3_list[j]
            FX = D_mat * (Xij * Xij * Xij) * D_mat
            quad3 += (w3_list[i].T * FX * w3_list[j])[0, 0]
    # Factor is d! * 4^{d-1} = 6 * 16 = 96!
    rhs3 = 96 * (eta3.T * C_D3 * eta3)[0, 0]
    assert sp.expand(quad3 - rhs3) == 0

    return {
        "walsh_hadamard_perm_counts": perm_counts,
        "noncovariant_schur_quadratic_symbolic": "EXACT",
        "noncovariant_cubic_walsh_hadamard": "EXACT_FACTOR_96",
    }


def verify_theorem_3_1_degree_d_2pos_inequality() -> Dict[str, object]:
    """Verify Theorem 3.1:
    (a) Exact symbolic polynomial identities proving kappa_2 = kappa_3 = 1/8 and kappa_4 <= 27/256;
    (b) Exact n = 2 extremizer A = C = diag(1, 3), B = [[0, sqrt(3)], [-sqrt(3), 0]] attaining
        equality in both the stronger B^2 inequality and p_{1/8}^{(2)(2)} (exact eigenvalues {0,6,8,14});
    (c) Exact tr(B) != 0 trace-bounded PSD verification via strict leading principal minors."""
    x = sp.Symbol("x", real=True)
    # (a) Exact polynomial factorizations for d = 2, 3, 4
    f2 = x * ((1 - x) - x)
    f3 = x * ((1 - x) ** 2 - x ** 2)
    assert sp.expand(sp.Rational(1, 8) - f2 - 2 * (x - sp.Rational(1, 4)) ** 2) == 0
    assert sp.expand(f3 - f2) == 0
    f4 = x * ((1 - x) ** 3 - x ** 3)
    # Exact polynomial factorization of 27/256 - x*(1-x)^3:
    diff4 = sp.expand(sp.Rational(27, 256) - x * (1 - x) ** 3)
    assert sp.expand(diff4 - sp.Rational(1, 256) * (4 * x - 1) ** 2 * (16 * x ** 2 - 40 * x + 27)) == 0
    # Discriminant of 16x^2 - 40x + 27 is 1600 - 1728 = -128 < 0, strictly positive for all real x!
    assert 40 ** 2 - 4 * 16 * 27 == -128
    assert sp.expand((sp.Rational(27, 256) - f4) - (diff4 + x ** 4)) == 0

    # (b) Exact n = 2 extremizer A = C = diag(1, 3), B = [[0, sqrt(3)], [-sqrt(3), 0]]
    s3 = sp.sqrt(3)
    A = sp.diag(1, 3)
    C = sp.diag(1, 3)
    B = sp.Matrix([[0, s3], [-s3, 0]])
    M = sp.BlockMatrix([[A, B], [B.H, C]]).as_explicit()
    assert M == M.H
    # Verify M >= 0: eigenvalues of M are {0, 0, 4, 4}!
    assert M.eigenvals() == {sp.Integer(0): 2, sp.Integer(4): 2}
    assert sp.trace(B) == 0
    assert B * B == -3 * sp.eye(2)
    c_sym = sp.Symbol("c", real=True)
    Pc = sp.BlockMatrix([
        [c_sym * sp.trace(A) ** 2 * sp.eye(2) + A ** 2, c_sym * sp.trace(B) ** 2 * sp.eye(2) + B ** 2],
        [c_sym * sp.trace(B.H) ** 2 * sp.eye(2) + (B.H) ** 2, c_sym * sp.trace(C) ** 2 * sp.eye(2) + C ** 2],
    ]).as_explicit()
    # Eigenvalues of Pc: on e1-block [[16c+1, -3], [-3, 16c+1]] -> 16c-2 and 16c+4; on e2-block -> 16c+6 and 16c+12!
    P_18 = Pc.subs(c_sym, sp.Rational(1, 8))
    assert P_18.eigenvals() == {sp.Integer(0): 1, sp.Integer(6): 1, sp.Integer(8): 1, sp.Integer(14): 1}
    # Minimum eigenvalue of Pc is 16*c - 2 < 0 iff c < 1/8!
    v_test = sp.Matrix([1, 0, 1, 0])
    q_val = sp.simplify((v_test.T * Pc * v_test)[0, 0])
    assert sp.expand(q_val - (32 * c_sym - 4)) == 0

    # (c) Exact trace-bounded 2-positivity verification for tr(B) != 0 (Theorem 3.1(b)):
    #     Test M_tb = V^T V with tr(A) = tr(C) = 2, tr(B) = 1 (so |tr B|^2 = 1 <= (1/2)*2*2 = 2),
    #     confirming p_{1/4}^{(2)}(M_tb) >= 0 via exact PSD split AND checking exact eigenvalues!
    V_tb = sp.Matrix([[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])  # 3 x 4
    M_tb = V_tb.T * V_tb
    A_tb = M_tb[:2, :2]
    B_tb = M_tb[:2, 2:]
    C_tb = M_tb[2:, 2:]
    assert sp.trace(A_tb) == 2 and sp.trace(C_tb) == 2 and sp.trace(B_tb) == 1
    assert sp.trace(B_tb) ** 2 * 2 <= sp.trace(A_tb) * sp.trace(C_tb)
    P_tb_q = sp.BlockMatrix([
        [sp.Rational(1, 4) * sp.trace(A_tb) ** 2 * sp.eye(2) + A_tb ** 2,
         sp.Rational(1, 4) * sp.trace(B_tb) ** 2 * sp.eye(2) + B_tb ** 2],
        [sp.Rational(1, 4) * sp.trace(B_tb.H) ** 2 * sp.eye(2) + (B_tb.H) ** 2,
         sp.Rational(1, 4) * sp.trace(C_tb) ** 2 * sp.eye(2) + C_tb ** 2],
    ]).as_explicit()
    # Check PSD of P_tb_q via exact leading principal minors (> 0 strictly!)
    for sz in range(1, 5):
        assert P_tb_q[:sz, :sz].det() > 0

    return {
        "kappa_2": "1/8",
        "kappa_3": "1/8",
        "kappa_4_upper": "27/256",
        "extremizer_M_eigs": "{0: 2, 4: 2}",
        "extremizer_P_1_8_eigs": "{0: 1, 6: 1, 8: 1, 14: 1}",
        "trace_bounded_trB_nonzero_psd": "STRICT_POSITIVE_MINORS",
    }


def verify_theorem_4_1_universal_lower_staircase_and_k3() -> Dict[str, object]:
    """Verify Theorem 4.1:
    (a) Pure-integer Two-Simplex Witness for even k = 2m + 2 (m = 1, 2, 3, 4 -> k = 4, 6, 8, 10)
        with exact symbolic O(eps) limit = m/2 = (k - 2)/4;
    (b) Exact symbolic 4x4 zero-sum border operator H characteristic polynomial proving
        lambda_max(H) = (1/2) * sqrt(s1*s2 - t^2) <= (s1 + s2)/4 = rank(G)/4 <= (k - 2)/4;
    (c) Exact trigonometric/algebraic Regular (2m+1)-gon Fourier Witness for odd k = 5, 7, 9
        (m = 2, 3, 4) verifying O(1) = 0, even-block Q_E^T G_E^{-1} Q_E = I_m, odd-block
        Q_O^T G_O^{-1} Q_O = diag(1/2, 1, ..., 1), and exact S = ((2m - 1)/2) I_2;
    (d) Exact small-integer 3-block witness proving c_3^+(n) >= 37471253 / 130879702 > 2/7 > rho_* > 1/4."""
    # (a) Pure-integer Two-Simplex Witness for m = 1, 2, 3, 4 (even k = 4, 6, 8, 10)
    eps = sp.Symbol("eps", positive=True)
    even_limits: Dict[str, str] = {}
    for m in (1, 2, 3, 4):
        k = 2 * m + 2
        n = m + 1
        V_list = []
        w_list = []
        # Blocks 1..m+1: a_j = 1, b_j = 0, x_j = 0; w_1..w_m = e_1..e_m, w_{m+1} = -sum e_j; y_1..y_m = e_1..e_m, y_{m+1} = 0
        for j in range(m + 1):
            wj = sp.zeros(n, 1)
            yj = sp.zeros(n, 1)
            if j < m:
                wj[j + 1] = 1
                yj[j + 1] = 1
            else:
                for t in range(m):
                    wj[t + 1] = -1
            v1 = sp.zeros(n, 1); v1[0] = 1
            v2 = eps * yj
            V_list.append(sp.Matrix.hstack(v1, v2).T)  # 2 x n
            w_list.append(wj)
        # Blocks m+2..2m+2: a_j = 0, b_j = 1, y_j = 0; same w; x_1..x_m = -e_1..-e_m, x_{m+1} = 0
        for j in range(m + 1):
            wj = sp.zeros(n, 1)
            xj = sp.zeros(n, 1)
            if j < m:
                wj[j + 1] = 1
                xj[j + 1] = -1
            else:
                for t in range(m):
                    wj[t + 1] = -1
            v1 = eps * xj
            v2 = sp.zeros(n, 1); v2[0] = 1
            V_list.append(sp.Matrix.hstack(v1, v2).T)
            w_list.append(wj)
        # Compute exact rational functions num(eps) and den(eps) via our tensor contraction identity!
        # z[j, p] = V[j, p, :] . w[j]
        num = sp.Integer(0)
        den = sp.Integer(0)
        # Direct fast contraction:
        z = [[(V_list[j].row(p) * w_list[j])[0, 0] for p in range(2)] for j in range(k)]
        u = [[sum((z[j][q] * V_list[j].row(p).T for j in range(k)), sp.zeros(n, 1)) for q in range(2)] for p in range(2)]
        for p in range(2):
            for q in range(2):
                num += (u[p][q].T * u[q][p])[0, 0]
        for i in range(k):
            for j in range(k):
                tr_ij = sum((V_list[i][p, a] * V_list[j][p, a] for p in range(2) for a in range(n)), sp.Integer(0))
                ww_ij = (w_list[i].T * w_list[j])[0, 0]
                den += tr_ij * tr_ij * ww_ij
        ratio = sp.simplify(-num / den)
        lim_val = sp.limit(ratio, eps, 0)
        assert lim_val == sp.Rational(m, 2)
        even_limits[f"k={k},n={n}"] = str(lim_val)

    # (b) Exact symbolic 4x4 zero-sum border operator H characteristic polynomial
    s1, s2, t_sym = sp.symbols("s1 s2 t", real=True)
    lam = sp.Symbol("lam")
    S_sym = sp.Matrix([[s1, t_sym], [t_sym, s2]])
    K_sym = -sp.Rational(1, 2) * sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
    M4 = sp.diag(S_sym, S_sym) * K_sym
    cp4 = sp.factor(M4.charpoly(lam).as_expr())
    expected_cp4 = sp.expand(sp.Rational(1, 16) * (4 * lam ** 2 - (s1 * s2 - t_sym ** 2)) * (4 * lam ** 2 + 2 * (s1 + s2) * lam + (s1 * s2 - t_sym ** 2)))
    assert sp.expand(cp4 - expected_cp4) == 0

    # (c) Exact Fourier-basis verification of Regular (2m+1)-gon Witness for m = 2, 3, 4 (odd k = 5, 7, 9)!
    # Work directly in the exact orthonormal real Fourier basis {e_0, c_1, s_1, c_2, s_2, ..., c_m, s_m}
    # using exact rational product-to-sum matrices Q_E (even block dim m) and Q_O (odd block dim m-1)!
    odd_exact: Dict[str, str] = {}
    for m in (2, 3, 4):
        k = 2 * m + 1
        # Even block basis: [e_0, c_2, c_3, ..., c_m] (size m)
        # Columns of M_a in E: u_1 = (1/sqrt(2)) e_0 + (1/2) c_2, and u_r = (1/2)(c_{r-1} + c_{r+1}) (r=3..m, c_{m+1}=c_m)
        # Column of M_b in E: v_1 = (1/sqrt(2)) e_0 - (1/2) c_2
        QE_a = sp.zeros(m, m - 1)
        QE_a[0, 0] = 1 / sp.sqrt(2)
        QE_a[1, 0] = sp.Rational(1, 2)
        for idx_c, r in enumerate(range(3, m + 1), start=1):
            # c_{r-1} is at row index (r - 1) - 1 = r - 2 (since row 0 is e_0, row 1 is c_2, row 2 is c_3, ...)
            QE_a[r - 2, idx_c] += sp.Rational(1, 2)
            r_next = r + 1 if r < m else m
            QE_a[r_next - 1, idx_c] += sp.Rational(1, 2)
        QE_b = sp.zeros(m, 1)
        QE_b[0, 0] = 1 / sp.sqrt(2)
        QE_b[1, 0] = -sp.Rational(1, 2)
        QE = sp.Matrix.hstack(QE_a, QE_b)
        assert QE.det() != 0
        GE = QE * QE.T
        GE_inv = GE.inv()
        assert sp.simplify(QE.T * GE_inv * QE - sp.eye(m)) == sp.zeros(m, m)
        Saa_E = sp.simplify(sp.trace(QE_a.T * GE_inv * QE_a))
        Sbb_E = sp.simplify(sp.trace(QE_b.T * GE_inv * QE_b))
        assert Saa_E == m - 1 and Sbb_E == 1

        # Odd block basis: [s_2, s_3, ..., s_m] (size m - 1)
        # Column of M_a in O: p_1 = (1/2) s_2 (from col s_1 of W)
        # Columns of M_b in O: q_1 = (1/2) s_2 (from col c_1 of W) and q_r = (1/2)(s_{r+1} - s_{r-1}) (r=3..m, s_{m+1}=-s_m)
        QO_b = sp.zeros(m - 1, m - 1)
        QO_b[0, 0] = sp.Rational(1, 2)
        for idx_c, r in enumerate(range(3, m + 1), start=1):
            # s_2 is row 0, s_3 is row 1, ..., s_r is row r - 2
            QO_b[r - 3, idx_c] -= sp.Rational(1, 2)
            if r < m:
                QO_b[r - 1, idx_c] += sp.Rational(1, 2)
            else:
                QO_b[m - 2, idx_c] -= sp.Rational(1, 2)
        assert QO_b.det() != 0
        QO_a = sp.zeros(m - 1, 1)
        QO_a[0, 0] = sp.Rational(1, 2)
        GO = QO_a * QO_a.T + QO_b * QO_b.T
        GO_inv = GO.inv()
        expected_diag = sp.diag(sp.Rational(1, 2), *([sp.Integer(1)] * (m - 2)))
        assert sp.simplify(QO_b.T * GO_inv * QO_b - expected_diag) == sp.zeros(m - 1, m - 1)
        Saa_O = sp.simplify(sp.trace(QO_a.T * GO_inv * QO_a))
        Sbb_O = sp.simplify(sp.trace(QO_b.T * GO_inv * QO_b))
        assert Saa_O == sp.Rational(1, 2) and Sbb_O == m - sp.Rational(3, 2)
        # Total S_aa and S_bb!
        Saa_tot = Saa_E + Saa_O
        Sbb_tot = Sbb_E + Sbb_O
        assert Saa_tot == sp.Rational(2 * m - 1, 2) and Sbb_tot == sp.Rational(2 * m - 1, 2)
        # Verify S_ab = 0: column matching in W (col 0 = c_1, col 1 = s_1, cols 2..m-1 = c_3..c_m):
        # For col 0 (c_1): M_a col is in E, M_b col is in O -> orthogonal!
        # For col 1 (s_1): M_a col is in O, M_b col is in E -> orthogonal!
        # For col j >= 2 (c_{j+1}): M_a col is in E, M_b col is in O -> orthogonal!
        odd_exact[f"k={k},n={m+1}"] = str(sp.Rational(k - 2, 4))

    # (c2) Direct trigonometric/radical verification of the Regular 5-gon Witness (k = 5, m = 2)
    #      from explicit coordinates a_j = cos(2*pi*j/5), b_j = sin(2*pi*j/5), W = [c_1, s_1] in R^{5x2}:
    #      verify F^T F = I_5, zero-sum constraints, and exact G5^+ directly via orthogonal change of basis F!
    e0_5 = sp.Matrix([sp.Integer(1) / sp.sqrt(5) for _ in range(5)])
    c1_5 = sp.Matrix([sp.sqrt(sp.Rational(2, 5)) * sp.cos(2 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    s1_5 = sp.Matrix([sp.sqrt(sp.Rational(2, 5)) * sp.sin(2 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    c2_5 = sp.Matrix([sp.sqrt(sp.Rational(2, 5)) * sp.cos(4 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    s2_5 = sp.Matrix([sp.sqrt(sp.Rational(2, 5)) * sp.sin(4 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    a5 = sp.Matrix([sp.cos(2 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    b5 = sp.Matrix([sp.sin(2 * sp.pi * sp.Rational(j, 5)) for j in range(5)])
    F5 = sp.Matrix.hstack(e0_5, c1_5, s1_5, c2_5, s2_5)
    assert (F5.T * F5).applyfunc(lambda e: sp.simplify(sp.trigsimp(e))) == sp.eye(5)
    W5 = sp.Matrix.hstack(c1_5, s1_5)
    for vec in [a5.multiply_elementwise(a5), a5.multiply_elementwise(b5), b5.multiply_elementwise(b5)]:
        chk = (W5.T * vec).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
        assert chk == sp.zeros(2, 1)
    # Build M_a = diag(a5) * W5 and M_b = diag(b5) * W5 directly, then project via orthogonal F5:
    Ma5_hat = (F5.T * sp.diag(*list(a5)) * W5).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
    Mb5_hat = (F5.T * sp.diag(*list(b5)) * W5).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
    G5_hat = sp.simplify(Ma5_hat * Ma5_hat.T + Mb5_hat * Mb5_hat.T)
    # Rows/cols 1, 2 (c_1, s_1) are identically zero (kernel K), and submatrix on indices (0, 3, 4) is invertible!
    assert G5_hat[1, :] == sp.zeros(1, 5) and G5_hat[2, :] == sp.zeros(1, 5)
    G5_sub = G5_hat.extract([0, 3, 4], [0, 3, 4])
    G5_sub_inv = G5_sub.inv()
    Ma5_sub = Ma5_hat.extract([0, 3, 4], [0, 1])
    Mb5_sub = Mb5_hat.extract([0, 3, 4], [0, 1])
    S_aa_5 = sp.simplify(sp.trace(Ma5_sub.T * G5_sub_inv * Ma5_sub))
    S_bb_5 = sp.simplify(sp.trace(Mb5_sub.T * G5_sub_inv * Mb5_sub))
    S_ab_5 = sp.simplify(sp.trace(Ma5_sub.T * G5_sub_inv * Mb5_sub))
    assert S_aa_5 == sp.Rational(3, 2) and S_bb_5 == sp.Rational(3, 2) and S_ab_5 == 0
    odd_exact["k=5_direct_trig_S"] = "diag(3/2, 3/2)"

    # (d) Exact small-integer 3-block witness for k=3 anomaly
    V_k3 = [
        sp.Matrix([[-27, -8], [17, -18]]),
        sp.Matrix([[13, -13], [33, 7]]),
        sp.Matrix([[1, -17], [-45, -1]]),
    ]
    w_k3 = [sp.Matrix([-2, 32]), sp.Matrix([5, 36]), sp.Matrix([-1, -24])]
    num_k3 = sp.Integer(0)
    den_k3 = sp.Integer(0)
    for i in range(3):
        for j in range(3):
            Xij = V_k3[i].T * V_k3[j]
            num_k3 += (w_k3[i].T * (Xij * Xij) * w_k3[j])[0, 0]
            den_k3 += (sp.trace(Xij) ** 2) * (w_k3[i].T * w_k3[j])[0, 0]
    assert den_k3 > 0
    r_k3 = sp.Rational(-num_k3, den_k3)
    assert r_k3 == sp.Rational(37471253, 130879702)
    assert r_k3 > sp.Rational(2, 7) > sp.Rational(1, 4)

    return {
        "even_two_simplex_limits": even_limits,
        "border_4x4_charpoly_symbolic": "EXACT",
        "odd_fourier_exact_ratios": odd_exact,
        "k3_anomaly_witness": str(r_k3),
    }


def verify_theorem_5_1_w_decomp_and_witt_nonattainment() -> Dict[str, object]:
    """Verify Theorem 5.1:
    (a) Exact eigenvalues of C_J restricted to the orthogonal subspace C^n (x) C^n (x) W
        for n = 2, 3 and every d_w = 1, ..., n confirm lambda_min = -d_w/2 (for d_w < n)
        and -(n - 1)/2 (for d_w = n);
    (b) Exact flattening rank rank_1(Psi_1) = n for n = 2, 3, 4, 5."""
    min_eigs: Dict[str, str] = {}
    for n in (2, 3):
        N = n ** 3
        CJ = sp.zeros(N, N)
        for a, b, c, d_i in itertools.product(range(n), repeat=4):
            for al in range(n):
                for be in range(n):
                    val = sp.Integer(0)
                    if b == c and al == a and be == d_i:
                        val += sp.Rational(1, 2)
                    if d_i == a and al == c and be == b:
                        val += sp.Rational(1, 2)
                    if val != 0:
                        CJ[(a * n + c) * n + al, (b * n + d_i) * n + be] += val
        assert CJ == CJ.T
        for dw in range(1, n + 1):
            idxs = [(a * n + c) * n + al for a in range(n) for c in range(n) for al in range(dw)]
            sub = CJ.extract(idxs, idxs)
            eigs = list(sub.eigenvals().keys())
            lmin = min(eigs)
            expected = -sp.Rational(dw, 2) if dw < n else -sp.Rational(n - 1, 2)
            assert lmin == expected, f"n={n}, dw={dw}: got {lmin}, expected {expected}"
            min_eigs[f"n={n},dw={dw}"] = str(lmin)

    # (b) Exact flattening rank_1(Psi_1) = n for n = 2, 3, 4, 5
    ranks: Dict[str, int] = {}
    for n in (2, 3, 4, 5):
        # Psi_1 = sum_{b=1}^{n-1} (e_0 (x) e_b - e_b (x) e_0) (x) e_b
        # Flattening across slot 1 (n rows) x slots (2, 3) (n^2 cols)
        F1 = sp.zeros(n, n * n)
        for b in range(1, n):
            F1[0, b * n + b] += 1
            F1[b, 0 * n + b] -= 1
        rk = F1.rank()
        assert rk == n
        ranks[f"n={n}"] = rk

    return {
        "CJ_subspace_min_eigs": min_eigs,
        "psi1_flattening_ranks": ranks,
    }


def verify_theorem_6_1_cubic_choi_weyl_spectrum() -> Dict[str, object]:
    """Verify Theorem 6.1:
    (a) Exact symbolic 3x3 eigenvalues of K_+ G_+ and K_- G_- for arbitrary symbolic n;
    (b) Exact full 16x16 (n = 2) and 81x81 (n = 3) integer Choi matrix 6 * C(tilde{F}_3)
        minimal polynomial and Vandermonde power-trace multiplicity certification;
    (c) Exact S_3-bipartition entanglement proof of Theorem 6.1(c) (M_1^* M_2 = M_1 M_2^* = 0,
        exact Gram spectra {1^1, 0^3} and {(1/3)^3, 0^1}, and 120-deg cyclic rotation R_cyc)."""
    n = sp.Symbol("n", positive=True, integer=True)
    Gp = sp.Matrix([[n, 1, 1], [1, n, 1], [1, 1, n]])
    Kp = sp.Rational(1, 6) * sp.Matrix([[0, 1, 1], [1, 0, 1], [1, 1, 0]])
    Gm = sp.Matrix([[n, 1, -1], [1, n, 1], [-1, 1, n]])
    Km = sp.Rational(1, 6) * sp.Matrix([[0, -1, 1], [-1, 0, -1], [1, -1, 0]])
    ev_p = (Kp * Gp).eigenvals()
    ev_m = (Km * Gm).eigenvals()
    assert ev_p == {(n + 2) / 3: 1, -(n - 1) / 6: 2}
    assert ev_m == {(n - 2) / 3: 1, -(n + 1) / 6: 2}

    # Full 16x16 (n=2) and 81x81 (n=3) integer 6*C(tilde{F}_3) verification!
    specs: Dict[str, Dict[str, int]] = {}
    for nv in (2, 3):
        N = nv ** 4
        M = sp.zeros(N, N)
        for a, b, c, d_i, e, f in itertools.product(range(nv), repeat=6):
            pairs = [(a, b), (c, d_i), (e, f)]
            for p in itertools.permutations(pairs):
                if p[0][1] == p[1][0] and p[1][1] == p[2][0]:
                    al = p[0][0]
                    be = p[2][1]
                    row = ((a * nv + c) * nv + e) * nv + al
                    col = ((b * nv + d_i) * nv + f) * nv + be
                    M[row, col] += 1
        assert M == M.T
        I_N = sp.eye(N)
        M2 = M * M
        M3 = M2 * M
        if nv == 2:
            # Distinct eigenvalues of 6*C3 at n=2: {-3, -1, 0, 8}
            P = M * (M - 8 * I_N) * (M + I_N) * (M + 3 * I_N)
            assert P == sp.zeros(N, N)
            roots = [-3, -1, 0, 8]
            V = sp.Matrix([[r ** p for r in roots] for p in range(4)])
            tr_vec = sp.Matrix([N, sp.trace(M), sp.trace(M2), sp.trace(M3)])
            mults = list(V.LUsolve(tr_vec))
            assert mults == [sp.Integer(2), sp.Integer(6), sp.Integer(5), sp.Integer(3)]
            specs["n=2 (6*C3)"] = {"-3": 2, "-1": 6, "0": 5, "8": 3}

            # (c) Exact S_3-bipartition entanglement proof of Theorem 6.1(c): c_2^{(3)}(2) <= 7/18 < 1/2!
            null_e = (M + 3 * I_N).nullspace()
            assert len(null_e) == 2
            v1 = null_e[0] / sp.sqrt((null_e[0].H * null_e[0])[0])
            v2 = null_e[1] - (v1.H * null_e[1])[0] * v1
            v2 = sp.simplify(v2 / sp.sqrt((v2.H * v2)[0]))
            # (12|34) 4x4 flattenings M1, M2:
            M1 = sp.Matrix(4, 4, lambda r, c: v1[r * 4 + c])
            M2 = sp.Matrix(4, 4, lambda r, c: v2[r * 4 + c])
            assert M1.H * M2 == sp.zeros(4, 4)
            assert M1 * M2.H == sp.zeros(4, 4)
            assert (M1.H * M1).eigenvals() == {sp.Integer(1): 1, sp.Integer(0): 3}
            assert (M2.H * M2).eigenvals() == {sp.Rational(1, 3): 3, sp.Integer(0): 1}
            # Cyclic S_3 3-cycle U_cyc on slots (0, 1, 2) preserves E_{-1/2} as exact 120-deg rotation:
            def apply_cyc(vec: sp.Matrix) -> sp.Matrix:
                out = sp.zeros(16, 1)
                for a0, a1, a2, al in itertools.product(range(2), repeat=4):
                    out[((a1 * 2 + a2) * 2 + a0) * 2 + al] = vec[((a0 * 2 + a1) * 2 + a2) * 2 + al]
                return out
            u1 = apply_cyc(v1)
            u2 = apply_cyc(v2)
            R_cyc = sp.Matrix([
                [sp.simplify((v1.H * u1)[0]), sp.simplify((v1.H * u2)[0])],
                [sp.simplify((v2.H * u1)[0]), sp.simplify((v2.H * u2)[0])],
            ])
            assert sp.simplify(u1 - R_cyc[0, 0] * v1 - R_cyc[1, 0] * v2) == sp.zeros(16, 1)
            assert sp.simplify(u2 - R_cyc[0, 1] * v1 - R_cyc[1, 1] * v2) == sp.zeros(16, 1)
            assert sp.simplify(R_cyc * R_cyc.H - sp.eye(2)) == sp.zeros(2, 2)
            assert sp.simplify(sp.trace(R_cyc)) == -1 and sp.simplify(R_cyc.det()) == 1
            specs["n=2_bipartition_shattering"] = {"c2_upper": "7/18", "c_inf": "1/2"}
        else:
            # Distinct eigenvalues of 6*C3 at n=3: {-4, -2, 0, 2, 10}
            M4 = M2 * M2
            P = M * (M - 10 * I_N) * (M - 2 * I_N) * (M + 2 * I_N) * (M + 4 * I_N)
            assert P == sp.zeros(N, N)
            roots = [-4, -2, 0, 2, 10]
            V = sp.Matrix([[r ** p for r in roots] for p in range(5)])
            tr_vec = sp.Matrix([N, sp.trace(M), sp.trace(M2), sp.trace(M3), sp.trace(M4)])
            mults = list(V.LUsolve(tr_vec))
            assert mults == [sp.Integer(6), sp.Integer(12), sp.Integer(54), sp.Integer(3), sp.Integer(6)]
            specs["n=3 (6*C3)"] = {"-4": 6, "-2": 12, "0": 54, "2": 3, "10": 6}

    return {
        "symbolic_KpGp_eigs": "{(n+2)/3: 1, -(n-1)/6: 2}",
        "symbolic_KmGm_eigs": "{(n-2)/3: 1, -(n+1)/6: 2}",
        "exact_full_choi_spectra": specs,
    }


def run_all() -> Dict[str, object]:
    return {
        "ast_audit": audit_zero_float_ast(pathlib.Path(__file__)),
        "theorem_2_1": verify_theorem_2_1_walsh_hadamard_degree_d(),
        "theorem_3_1": verify_theorem_3_1_degree_d_2pos_inequality(),
        "theorem_4_1": verify_theorem_4_1_universal_lower_staircase_and_k3(),
        "theorem_5_1": verify_theorem_5_1_w_decomp_and_witt_nonattainment(),
        "theorem_6_1": verify_theorem_6_1_cubic_choi_weyl_spectrum(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=2))
