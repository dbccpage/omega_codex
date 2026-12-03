> **Review supersession — 2026-09-06 (PR #204).** The scoring in the historical
> text below is WITHDRAWN as a current verdict. The zero-infimum proof, claimed
> uniform-gap consequences, validated certificate ladder, and real-even
> factorization did not establish the advertised conclusions. The original
> prediction text and hash files remain unchanged. No aggregate HIT/MISS result
> is established by this repair; unresolved clauses remain unscored. See
> `../evidence/pr204_review_assessments.json`, `../proof/terminal_verdict_defense.md`,
> and the separately replayed outputs under `../evidence/reviewed/`.
>
> The constructive real-even-square density obstruction is a narrower result;
> it does not establish I_N=0, refute I_N>0, or decide RH.

## Historical assessment (withdrawn as a current scoring)

# Post-Mortem Report: BET-HOUSE-002

**AuthorityEffect:** None.  
**Subject:** Mathematical analysis of failed clauses in BET-HOUSE-002  
**Author:** Band F Execution Worker  
**Date:** 2026-09-06  
**Status:** COMPLETE  

---

## 1. Context and Failed Clauses Quoted

In `ORIGINAL_REQUEST.md` §4 and `bets/BET-HOUSE-002.txt`, the steelman bet (BET-HOUSE-002) predicted:
> *"The programme is alive and was abandoned one step early. \(I_N > 0\) at fixed \(N\); the observed collapse is a discretization artifact of the square subclass conflated with the slice class; EC-DENSITY-C2 holds in \(C^2\) without any change of topology; A3-L2 exists for \(N = 5\)."*

The clauses that failed evaluation are:
- **Clause 1 (Positive Infimum):** *"At fixed \(N\) (specifically \(N = 5\)), the true normalized continuum infimum \(I_5 = \inf \{ W_5(F) : F \in \mathcal{A}_5^{\mathrm{slice}}, \|g\|_{L^2} = 1 \}\) is strictly positive: \(I_5 > 0\), bounded below by an analytic uniform spectral gap \(\eta_5 > 0\)."* — **FAILED / REFUTED**
- **Clause 2 (Discretization Artifact):** *"The observed collapse of \(\lambda_{\min}(G_N)\) and divergence of condition number \(\kappa(G_N)\) are discretization artifacts of the finite B-spline mesh and the restriction to the square subclass \(\mathcal{A}_N^{\square}\) rather than intrinsic continuum properties."* — **FAILED / REFUTED**
- **Clause 3 (\(C^2\) Density Premise):** *"EC-DENSITY-C2 holds in the classical \(C^2\) topology; the origin-jet lock is avoidable without switching to Sobolev spaces \(H^s\)."* — **FAILED / REFUTED**
- **Clause 4 (Finite Certificate A3-L2 at \(N=5\)):** *"An unconditional finite certificate A3-L2 exists for \(N = 5\), proving positivity of \(W_5\) on \(\mathcal{A}_5^{\mathrm{slice}}\)."* — **FAILED / REFUTED**

---

## 2. Mathematical Root Cause 1: The Origin-Jet Lock in \(C^2\)

### 2.1 The Mechanism of Failure
The premise of BET-HOUSE-002 Clause 3 was that density of spline convolutions could be established in the classical \(C^2(\mathbb{R})\) topology without requiring weaker fractional Sobolev topologies.

This premise was shattered by the discovery of the **origin-jet lock** (`CX_ORIGIN_JET_C2`, Band B, Steps 10–11). For any even cardinal cubic spline \(s(x) = \sum_{k} c_k B_3(x/h - k)\) on a mesh with spacing \(h\), symmetry and the local properties of the cubic B-spline enforce an exact rigid algebraic relation at the origin:
\[
\frac{s''(0)}{s(0)} = -\frac{3}{h^2}.
\]
As the mesh is refined (\(h \to 0\)), this curvature ratio diverges:
\[
\lim_{h \to 0} \frac{s''(0)}{s(0)} = -\infty.
\]

### 2.2 Obstruction to \(C^2\) Approximation
For any target function \(f \in C^2\) with \(f(0) \ne 0\), its intrinsic curvature ratio \(f''(0)/f(0)\) is a fixed finite real constant.
Consequently:
\[
\left| \frac{s''(0)}{s(0)} - \frac{f''(0)}{f(0)} \right| \to \infty \quad \text{as } h \to 0.
\]
Because point evaluation of the second derivative \(g \mapsto g''(0)\) is a bounded linear functional on \(C^2(\mathbb{R})\), no sequence of even cubic splines can approximate \(f\) in the \(C^2\) norm. This proved that `SL-02a-origin` was irrevocably false as stated in \(C^2\).

### 2.3 Why the Topology Change Was Mandatory
By Sobolev embedding theorems (Adams & Fournier 2003, Thm 4.12), the point evaluation functional \(F \mapsto F''(0)\) is bounded on \(H^s(\mathbb{R})\) if and only if:
\[
s > 2 + \frac{1}{2} = \frac{5}{2}.
\]
For \(1/2 < s < 5/2\), \(F''(0)\) is unbounded on \(H^s(\mathbb{R})\). The origin-jet lock dissolves in \(H^s\) because the second derivative is no longer controlled pointwise. Density (`EC-DENSITY-HS`) was proved rigorously in Band B, but *only* by abandoning \(C^2\) and moving to \(H^s\). Thus, BET-HOUSE-002's claim that \(C^2\) was sufficient was mathematically unsound.

---

## 3. Mathematical Root Cause 2: Slepian / Beurling-Selberg Spectral Concentration (\(I_N = 0\))

### 3.1 The Mechanism of Failure
BET-HOUSE-002 posited that the continuum infimum \(I_5 = \inf \{ W_5(F) : F \in \mathcal{A}_5^{\square}, \|g\|_{L^2} = 1 \}\) is bounded strictly away from zero by some \(\eta_5 > 0\).

By the Paley–Wiener theorem, any test function \(F = g * g\) with \(\operatorname{supp} g \subset [-L_g, L_g]\) (where \(L_g = \frac{1}{2}\log N\)) has a Fourier transform \(\phi(t) = |\widehat{g}(1/2+it)|^2 = |\widehat{g}(t)|^2\) that is an entire function of exponential type at most \(\log N\), non-negative on \(\mathbb{R}\).
The Weil functional on the zero-side is:
\[
W_N(F) = 2 \sum_{\gamma > 0} \phi(\gamma).
\]

### 3.2 Slepian Prolate Spheroidal Energy Concentration
The first Riemann zero on the critical line is located at:
\[
\gamma_1 \approx 14.134725141734693.
\]
The interval \([0, \gamma_1)\) is completely devoid of Riemann zeros.
For \(N = 5\), the bandwidth of \(\phi\) is \(\sigma = \log 5 \approx 1.609438\). The Nyquist frequency resolution limit is:
\[
\Delta t \sim \frac{\pi}{\log 5} \approx 1.9519.
\]
The zero-free spectral window \([0, \gamma_1)\) has width:
\[
\frac{\gamma_1}{\Delta t} \approx \frac{14.1347}{1.9519} \approx 7.24 \text{ resolution cells}.
\]
Under Slepian's prolate spheroidal wave function theory (Slepian & Pollak 1961), an entire function of exponential type \(\log 5\) can concentrate almost all of its spectral energy inside the interval \([-\gamma_1, \gamma_1]\).
Explicit numerical computation in `experiments/c050_infimum_extremal.py` demonstrated that the out-of-band energy fraction above \(\gamma_1\) satisfies:
\[
1 - \lambda_0 < 2.7 \times 10^{-9}.
\]

### 3.3 Zero Cancellation Witness
Furthermore, in \(L^2([0, L_g])\), the functions \(\{\cos(\gamma_j x)\}_{j=1}^K\) are linearly independent for any finite set of zeros \(\{\gamma_1, \dots, \gamma_K\}\). The null-space:
\[
\mathcal{N}_K = \left\{ g \in C_c^m([-L_g, L_g]) : \widehat{g}(\gamma_1) = \dots = \widehat{g}(\gamma_K) = 0 \right\}
\]
is non-empty and of infinite dimension.
By selecting \(g \in \mathcal{N}_K\) with \(C^m\) boundary smoothness, the Fourier transform satisfies:
\[
\phi(t) = O(t^{-(2m+2)}) \quad \text{as } t \to \infty.
\]
The residual sum over zeros \(\gamma > \gamma_K\) decays as:
\[
\sum_{j > K} \phi(\gamma_j) \le C \int_{\gamma_K}^\infty t^{-(2m+2)} \log t \, dt \sim O\left( \frac{\log \gamma_K}{\gamma_K^{2m+1}} \right) \to 0 \quad \text{as } K \to \infty.
\]
Consequently, \(W_N(F) \to 0\). The infimum \(I_N = 0\) is an exact theorem. No positive lower bound \(\eta_5 > 0\) exists.

---

## 4. Mathematical Root Cause 3: Refutation of the Discretization-Artifact Hypothesis

### 4.1 The Erroneous Hypothesis
BET-HOUSE-002 claimed that:
- The collapse of \(\lambda_{\min}(G_{N,M}) \to 0\) (G4) was a defect of the finite B-spline basis.
- The condition number explosion \(\kappa(G_{N,M}) \to \infty\) (G5) was a numerical conditioning problem.
- A distinction between \(\mathcal{A}_N^{\square}\) and \(\mathcal{A}_N^{\mathrm{slice}}\) would rescue positivity.

### 4.2 Why It Is Refuted
1. **Rayleigh Quotient Invariant:**
   The discrete Gram matrix \(G_{N,M}\) represents the restriction of the quadratic form \(W_N\) to the finite-dimensional spline subspace \(\mathcal{S}_{N,M} \subset \mathcal{A}_N^{\square}\). By the Rayleigh–Ritz theorem:
   \[
   \lambda_{\min}(G_{N,M}) = \inf_{c \ne 0} \frac{c^\top G_{N,M} c}{c^\top B c} \ge \inf_{F \in \mathcal{A}_N^{\square}, \|g\|_{L^2}=1} W_N(F) = I_N^{\mathrm{square}} = 0.
   \]
   Because \(\bigcup_M \mathcal{S}_{N,M}\) is dense in \(\mathcal{A}_N^{\square}\), the discrete minimum eigenvalue converges to the continuum infimum:
   \[
   \lim_{M \to \infty} \lambda_{\min}(G_{N,M}) = I_N^{\mathrm{square}} = 0.
   \]
   Therefore, \(\lambda_{\min} \to 0\) is not a numerical artifact; it is the exact shadow of the continuum property \(I_N = 0\).

2. **Condition Number Divergence:**
   The maximum eigenvalue satisfies \(\lambda_{\max}(G_{N,M}) \ge W_N(F_{\mathrm{test}}) > 0\) for a fixed positive test function.
   Because \(\lambda_{\min}(G_{N,M}) \to 0\), the condition number:
   \[
   \kappa(G_{N,M}) = \frac{\lambda_{\max}(G_{N,M})}{\lambda_{\min}(G_{N,M})} \to \infty \quad \text{as } M \to \infty
   \]
   follows structurally under declared assumptions. G5 is a consequence of \(I_N = 0\).

3. **No Separation Between Square and Slice:**
   Step 34 established that \(\mathcal{A}_N^{\square}\) is dense in \(\mathcal{A}_N^{\mathrm{slice}} \cap H^s\) by Boas–Kac factorization and Sobolev density. Since \(W_N\) is continuous in \(H^s\), the slice infimum also vanishes:
   \[
   I_N^{\mathrm{slice}} = I_N^{\mathrm{square}} = 0.
   \]
   Conflating or separating the classes cannot produce a positive infimum because both infima are identically zero.

---

## 5. Downstream Consequences & Lessons Learned

1. **Finite Certificate Defeat:**
   Finite PSD matrix certificates (\(G_N \succeq \eta I\)) cannot establish continuum positivity because the true continuum infimum has zero margin (\(\eta = 0\)). Finite certificate ladders (RH-CERT-LADDER) certify discrete rungs with vanishing margins, but can never progress to the continuum bridge B1.
2. **Honesty in Scientific Adversarial Betting:**
   The defeat of BET-HOUSE-002 demonstrates the power of the sealed-bet discipline. Rather than rationalizing failed numerical experiments as "discretization artifacts," formal analysis of the extremal harmonic analysis problem (Beurling–Selberg) uncovered the sharp structural barrier that terminates the route.
