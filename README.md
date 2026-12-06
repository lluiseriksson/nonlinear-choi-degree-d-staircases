# Universal Degree-$d$ Nonlinear Choi–Jamiołkowski Equivalence, Sharp $k$-Positivity Staircases, and Cubic Schur–Weyl Thresholds

Standalone Lean 4.36.0 kernel verification suite, AST-audited zero-float SymPy tests, and manuscript for:

> **Lluis Eriksson**, *Universal Degree-$d$ Nonlinear Choi–Jamiołkowski Equivalence, Sharp $k$-Positivity Staircases, and Cubic Schur–Weyl Thresholds* (December 2026).

## Main Results

1. **Universal Non-Covariant Degree-$d$ Nonlinear Choi–Jamiołkowski Equivalence (Theorem 2.1):** For *every* $n, m, d \ge 1$ and *every* homogeneous degree-$d$ polynomial map $F : \mathcal{M}_n(\mathbb{C}) \to \mathcal{M}_m(\mathbb{C})$ (**no $\mathrm{U}(n)$-covariance assumed**), $\mathbb{Z}_2^{d-1}$ Walsh–Hadamard parity annihilation proves
   $$F \text{ is NL-CP} \iff F \text{ is } k\text{-positive for } k = 2^{d-1}\tau_{\max}(n, d, m) \le 2^{d-1}n^{d-1}\min(n, m) \iff C(\widetilde{F}) \succeq 0,$$
   where $\widetilde{F}$ is the unique $S_d$-symmetric multilinearization of $F$. In particular, no non-symmetric tensor lift can enlarge the CP cone, and there is zero NL-CP vs. linear-CP separation for any homogeneous polynomial map (including arbitrary non-covariant Schur-multiplied maps $S \circ X^2$).
2. **Universal Degree-$d$ $2$-Positivity Operator Inequality (Theorem 3.1):** For every $d \ge 2$, every $n \ge 1$, and every $2 \times 2$ block PSD matrix $\begin{pmatrix} A & B \\ B^* & C \end{pmatrix} \succeq 0$,
   $$\begin{pmatrix} \kappa_d(\operatorname{tr} A)^d I_n + A^d & B^d \\ (B^*)^d & \kappa_d(\operatorname{tr} C)^d I_n + C^d \end{pmatrix} \succeq 0, \qquad \kappa_d := \max_{x \in [0, 1/2]} x\big((1-x)^{d-1} - x^{d-1}\big) \le \frac{(d-1)^{d-1}}{d^d},$$
   with exact values $\kappa_2 = \kappa_3 = \frac{1}{8}$ (saturated at $d = 2$ by $A = C = \operatorname{diag}(1, 3)$, $B = \begin{pmatrix} 0 & \sqrt{3} \\ -\sqrt{3} & 0 \end{pmatrix}$). This immediately proves $\frac{1}{8} \le c_2^+(n) \le \frac{1}{4}$ and $c_2^{(3)}(n) \le \frac{1}{4}$ for all $n \ge 2$.
3. **Exact Universal Lower Staircase $c_k^+(n) \ge \frac{k-2}{4}$ and the $k = 3$ Anomaly (Theorem 4.1):** For $p_c(X) = c(\operatorname{tr} X)^2 I_n + X^2$, every $n \ge 2$, and every $k \in \{4, 5, \dots, 2n\}$, $c_k^+(n) \ge \frac{k-2}{4}$—proved via a pure-integer Two-Simplex Witness for even $k = 2m+2$ and an exact Regular $(2m+1)$-gon Fourier Witness for odd $k = 2m+1 \ge 5$, and shown to be exactly optimal over all rank-$2$ zero-sum $O(\varepsilon)$ border configurations. At $k = 3$, an explicit small-integer $3$-block witness certifies the strict anomaly $c_3^+(n) \ge \frac{37{,}471{,}253}{130{,}879{,}702} > \frac{2}{7} > \rho_* > \frac{1}{4}$ for all $n \ge 2$ (where $\rho_* \approx 0.282599$ is the unique positive root of $16x^3 + 8x^2 - 1 = 0$).
4. **Dimension-Independent Upper Bound and Witt Isotropic Non-Attainment (Theorem 5.1):** For all $k, n \ge 1$, $c_k^+(n) \le \min(k/2, (n-1)/2)$ (giving $c_k^+(n) < c_\infty^+(n)$ unconditionally for all $n \ge 3$ and $k \le n - 2$, and $c_k^{\text{coll}}(n) \le 1/2$ for collinear output vectors), and Witt's isotropic dimension bound proves that no finite $k$-block PSD configuration with $k \le 2n - 1$ can attain $\ker(C(\widetilde{p}_{(n-1)/2})) \setminus \{0\}$.
5. **Exact All-$n$ Cubic $\mathbb{C}[S_3]$ Choi–Weyl Spectrum of $X \mapsto X^3$ (Theorem 6.1):** For every $n \ge 2$, $C(\widetilde{F}_3) \in \mathcal{M}_{n^4}(\mathbb{C})$ has exact spectrum $\{(-\frac{n+1}{6})^{n(n-1)}, (-\frac{n-1}{6})^{n(n+1)}, 0^{n^4-3n^2}, (\frac{n-2}{3})^{\frac{n(n-1)}{2}}, (\frac{n+2}{3})^{\frac{n(n+1)}{2}}\}$, proving $c(\operatorname{tr} X)^3 I_n + X^3$ is NL-CP $\iff c \ge \frac{n+1}{6}$ and shattering Choi's $k = n$ barrier in cubic degree at $n = 2$ ($\frac{1}{4} < \frac{1}{2}$).

## Verification

- **Lean 4.36.0 (`lean/NonlinearChoiDegreeD.lean`, `lean/AuditAxioms.lean`):** 20 standalone zero-Mathlib exported theorems (all 20 axiom-audited, `-DwarningAsError=true`, `0 sorry`, core axioms `[propext, Classical.choice, Quot.sound]` only): 19 unconditional inductive combinatorial, polynomial AM–GM, exact $3$-block integer witness, exact $3\times 3$ symbolic cubic characteristic polynomial, and $16\times 16$ $n=2$ cubic Choi kernel certificates, plus 1 conditional Witt isotropic rank bridge.
- **Zero-Float SymPy (`scripts/verify_nonlinear_choi_degree_d.py`, `tests/test_nonlinear_choi_degree_d.py`):** AST-audited (`ZERO_FLOAT_AST_CLEAN`), `6/6` pytest passing.

## License

- Code and Lean 4 formalization: [MIT License](LICENSE)
- Manuscript: CC-BY-4.0
