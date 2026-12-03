# Exact Weil Criterion and Finite \(W_N\) (Cycle 1)

**AuthorityEffect:** None  
**Status:** PARTIAL (definitions + bridge skeleton; no RH claim)  
**Review sources:** Burnol, *The explicit formula in simple terms* (1998), and
Suzuki (2023), with exact sections linked below. Historical generic references
to Weil/Bombieri are not substitutes for the actual test-class check.

## 1. Fourier convention (fixed for this playpen)

For \(F:\mathbb{R}\to\mathbb{R}\) even, compactly supported, piecewise \(C^2\):

\[
\widehat{F}(s)
:=
\int_{-\infty}^{\infty} F(x)\,e^{(s-1/2)x}\,dx
=
\int_{-\infty}^{\infty} F(x)\,e^{i t x}\,dx
\quad\text{when }s=\tfrac12+it.
\]

(This is the additive explicit-formula normalization with critical-line centering.)

## 2. Explicit formula (Guinand–Weil form used here)

For admissible even \(F\),

\[
\sum_{\rho}\widehat{F}(\rho)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{n=2}^{\infty}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F),
\]

where \(\Lambda\) is the von Mangoldt function and \(W_\infty(F)\) is the archimedean
term arising from \(\frac{\Gamma'}{\Gamma}\) of the completed zeta; the
primary-source and sufficient \(C_c^2\) hypothesis check is in
`archimedean_w_infty.md` §2.1.

## 3. Weil positivity criterion: corrected class and import (CP-05)

**WITHDRAWN:** the previous definition used only real-even generator squares,
then silently equated that subclass with the full positive-type class. The
cited compact-support statement was not verified against that restriction.
Here the controlling class is instead the already declared support-slice
class in `a_n_controlling_definition.md`:
\[
 \mathcal A_{\rm comp}=\{F\in C_c^2(\mathbb R):F\text{ real and even},
     \ \varphi_F(t)\ge0\text{ for all real }t\},
 \qquad \mathcal A_N^{\rm slice}
 =\{F\in\mathcal A_{\rm comp}:\operatorname{supp}F\subset[-\log N,\log N]\}.
\]
The real-even-square class \(\mathcal A_N^\square\) remains a proper
subclass, not a renamed full slice.

Define \(T\) by the arithmetic-plus-archimedean expression in §2.
A primary compact-support import is Burnol's proved lemma in
[The explicit formula in simple terms, “Weil’s positivity criterion and stochastic processes”](https://arxiv.org/html/math/9810169).
Its test functions are arbitrary complex smooth compactly supported
functions on \((0,\infty)\), with multiplicative convolution and Mellin
transform. Under \(q(u)=u^{-1/2}f(\log u)\), it gives
\[
 \mathrm{RH}\quad\Longleftrightarrow\quad
 T(f*\widetilde f)\ge0\quad\text{for every }f\in C_c^\infty(\mathbb R;\mathbb C),
 \qquad \widetilde f(x)=\overline{f(-x)}.
\]
The additive formulation is also stated explicitly in
[Suzuki, §3.2, equations (3.3)–(3.5)](https://arxiv.org/html/2206.03682v4#S3.SS2).
Neither import asserts a real-even factor for each positive-type function.

### 3.1 Reduction to the actual full real-even slice (BDG-02)

**Proposition (classical import plus explicit reduction).**
\[
 \mathrm{RH}\quad\Longleftrightarrow\quad
 T(F)\ge0\quad\forall F\in\mathcal A_{\rm comp}
 \quad\Longleftrightarrow\quad
 W_N(F)\ge0\quad\forall N\ge2,\ \forall F\in\mathcal A_N^{\rm slice}.
\]

*Proof.* Under RH, the absolutely convergent full zero sum for \(C_c^2\)
functions (hypotheses checked in `archimedean_w_infty.md` §2.1) consists
of nonnegative real-axis Fourier values, so \(T(F)\ge0\).
Conversely, let \(f\in C_c^\infty(\mathbb R;\mathbb C)\), put
\(H=f*\widetilde f\), and set \(E(x)=[H(x)+H(-x)]/2\).
Since \(H(-x)=\overline{H(x)}\), \(E\) is real and even. Moreover
\[
 \varphi_E(t)=\tfrac12\bigl(|\widehat f(t)|^2+|\widehat f(-t)|^2\bigr)\ge0.
\]
Thus \(E\in\mathcal A_{\rm comp}\). Reflection leaves \(T\) unchanged:
its poles occur in a pair, its prime evaluations are symmetric, and its
spectral density is even. Therefore \(T(H)=T(E)\ge0\), which supplies
all tests in the imported criterion and proves RH. Finally each compact
support is covered by some integer \(N\), and the prime tail is identically
zero there. \(\square\)

This compact-support form is imported and reduced at the analytic level,
not Lean-formalized. It does not require a square-to-slice density claim,
which is false for the fixed-support real-even-square family. Positivity
on that smaller family alone is not promoted by this argument.

## 4. Finite functional \(W_N\)

For integer \(N\ge 2\) and \(F\) with \(\operatorname{supp} F\subset[-\log N,\log N]\),

\[
W_N(F)
:=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt{n}}\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F).
\]

**Proposition 4.1 (Restriction).** RH \(\Rightarrow\) \(W_N(F)\ge 0\) for all \(N\) and all
\(F\in\mathcal A_N^{\rm slice}\). Positive type is essential; arbitrary
admissible signed test functions do not satisfy this conclusion.

**Scope warning 4.2.** A check at one support cutoff is not the universal
premise of §3.1. This is not a proof of logical independence between that
single-cutoff statement and RH.

**Historical small-support reference 4.3.** The old Yoshida/Bombieri sentence
did not pin its test class or support convention to this full slice. It is
not used here as a discharged proposition or as a numerical threshold.
An application needs the source theorem and its class/normalization checked.

## 5. Discrete model: corrected linear/quadratic distinction

**WITHDRAWN:** the original §5 set \(F_c=\sum_k c_k\phi_k\), but then
wrote \(T(F_c)\) and its arithmetic part as quadratic forms in \(c\).
These functionals are linear in \(F\); that display was inconsistent.
It also did not ensure positive type or \(C_c^2\) admissibility for an
arbitrary linear combination of tents.

The actual convolution-model construction is: choose real even compact
half-support generators \(\psi_k\), set \(g_c=\sum_k c_k\psi_k\), and
set \(F_c=g_c*g_c\). With the required regularity checked separately,
\[
 (G_N)_{jk}=W_N(\psi_j*\psi_k),\qquad W_N(F_c)=c^\top G_Nc.
\]
The arithmetic matrix uses
\(2\sum_{2\le n\le N}\Lambda(n)n^{-1/2}(\psi_j*\psi_k)(\log n)\),
not the product of point values of the generators. Pole and archimedean
matrices are obtained by the same linear functional applied to these
cross-convolutions. This correction does not rewrite or retrospectively
certify the historical Cycle 1 computation.

A finite falsification candidate requires a validated negative enclosure
of the **full** form on a nonzero admissible positive-type \(F_c\).
A finite test function is itself sufficient if those facts are proved;
no continuum limit is necessary for a negative witness. Formal logarithm
symbols alone do not certify their real-number signs. Omitting
\(W_\infty\) produces only a signed arithmetic residual, not an RH
falsifier. Floating evaluation of a closed formula is not exact arithmetic.

For an \(L^2\)-normalized generator extremum, also assemble the mass
matrix \(B_{jk}=\langle\psi_j,\psi_k\rangle\). The quantity is the
generalized Rayleigh quotient \(c^\top G_Nc/(c^\top Bc)\), not the
ordinary smallest eigenvalue of \(G_N\) in an arbitrary scaled basis.

## 6. Bridge: current obligations

On \(\mathcal A_{\rm comp}\), support exhaustion and \(W_N=T\) are
exact once \(N\) covers the support. Thus full slice positivity for every
\(N\) implies RH by §3.1. No approximation of noncompact tests is needed
for this particular imported criterion.

What remains unproved is all-dimension positivity and a valid transfer
from the implemented finite models to the full slice. The advertised
fixed-support real-even-square density transfer is refuted by
`a_n_controlling_definition.md` §§9–10. Generator density in a different
specified family would be a separate theorem, not a consequence of a
finite Gram check. If expanding-support approximations are used instead,
their topology and errors require a new explicit argument.

## 7. Historical Cycle 1 residual experiment (spec, not a certificate)

**Goal:** For smallest \(N\) with at least two prime powers in range, build \(G_N^{\mathrm{arith}}\) and
\(G_N^{0}+G_N^{1}\) on a 2- or 3-dimensional even hat basis; compute eigenvalues of
\(H_N := G_N^{0}+G_N^{1}-G_N^{\mathrm{arith}}\) using float64 **and** rational structure of
coefficients of \(\Lambda(n)/\sqrt{n}\) where possible; report min eigenvalue sign as
`EXPERIMENTAL` residual, not RH verdict.

**Parameters (Cycle 1):** \(N=5\) (primes 2,3,5; powers \(4=2^2\)), \(M=2\) (3 coefficients).

**Falsification bar (not met by cycle 1 design):** validated \(c^\top G_N c < 0\) including \(W_\infty\),
with \(F_c\in\mathcal{A}\).

## 8. Relation to Li coefficients

Li: \(\lambda_n = \sum_\rho\bigl(1-(1-1/\rho)^n\bigr)\). RH ⇔ \(\lambda_n\ge 0\) ∀n.
Bombieri–Lagarias: arithmetic formula for \(\lambda_n\) via Guinand–Weil.
**Secondary** for this programme; link to \(W_N\) deferred until primary finite positivity stack is solid.

## 9. What Cycle 1 claims

| Claim | Status |
|-------|--------|
| Weil criterion as iff positivity of \(T\) | CLASSICAL (external) |
| Definition of \(W_N\) and \(G_N\) | DEFINED |
| Bridge B1–B3 skeleton | OPEN |
| Prop. 4.1 / warning 4.2 | Conditional restriction to positive type / quantifier scope warning |
| Discrete experiment | EXPERIMENTAL (see `experiments/exp_c001_finite_wn.py`) |
| RH | **not claimed** |
