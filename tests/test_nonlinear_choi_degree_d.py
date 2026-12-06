"""Pytest suite for Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence,
Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds."""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import verify_nonlinear_choi_degree_d as v


def test_zero_float_ast_audit():
    res = v.audit_zero_float_ast(pathlib.Path(v.__file__))
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["violations"] == 0


def test_theorem_2_1_walsh_hadamard_degree_d():
    res = v.verify_theorem_2_1_walsh_hadamard_degree_d()
    assert res["walsh_hadamard_perm_counts"] == {"d=2": 2, "d=3": 6, "d=4": 24}
    assert res["noncovariant_schur_quadratic_symbolic"] == "EXACT"
    assert res["noncovariant_cubic_walsh_hadamard"] == "EXACT_FACTOR_96"


def test_theorem_3_1_degree_d_2pos_inequality():
    res = v.verify_theorem_3_1_degree_d_2pos_inequality()
    assert res["kappa_2"] == "1/8"
    assert res["kappa_3"] == "1/8"
    assert res["extremizer_P_1_8_eigs"] == "{0: 1, 6: 1, 8: 1, 14: 1}"
    assert res["trace_bounded_trB_nonzero_psd"] == "STRICT_POSITIVE_MINORS"


def test_theorem_4_1_universal_lower_staircase_and_k3():
    res = v.verify_theorem_4_1_universal_lower_staircase_and_k3()
    assert res["even_two_simplex_limits"] == {
        "k=4,n=2": "1/2",
        "k=6,n=3": "1",
        "k=8,n=4": "3/2",
        "k=10,n=5": "2",
    }
    assert res["odd_fourier_exact_ratios"] == {
        "k=5,n=3": "3/4",
        "k=7,n=4": "5/4",
        "k=9,n=5": "7/4",
        "k=5_direct_trig_S": "diag(3/2, 3/2)",
    }
    assert res["k3_anomaly_witness"] == "37471253/130879702"


def test_theorem_5_1_w_decomp_and_witt_nonattainment():
    res = v.verify_theorem_5_1_w_decomp_and_witt_nonattainment()
    assert res["CJ_subspace_min_eigs"]["n=3,dw=1"] == "-1/2"
    assert res["CJ_subspace_min_eigs"]["n=3,dw=2"] == "-1"
    assert res["CJ_subspace_min_eigs"]["n=3,dw=3"] == "-1"
    assert res["psi1_flattening_ranks"] == {"n=2": 2, "n=3": 3, "n=4": 4, "n=5": 5}


def test_theorem_6_1_cubic_choi_weyl_spectrum():
    res = v.verify_theorem_6_1_cubic_choi_weyl_spectrum()
    assert res["exact_full_choi_spectra"]["n=2 (6*C3)"] == {"-3": 2, "-1": 6, "0": 5, "8": 3}
    assert res["exact_full_choi_spectra"]["n=3 (6*C3)"] == {"-4": 6, "-2": 12, "0": 54, "2": 3, "10": 6}
    assert res["exact_full_choi_spectra"]["n=2_bipartition_shattering"] == {"c2_upper": "7/18", "c_inf": "1/2"}
