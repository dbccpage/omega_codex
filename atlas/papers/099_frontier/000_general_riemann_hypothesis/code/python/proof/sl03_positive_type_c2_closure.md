# SL-03 — Positive type under \(C^2\) limits

**AuthorityEffect:** None  
**Cycle:** 034  
**Status:** PROOF_CANDIDATE (classical Bochner + elementary Fourier; factorization
refined; **naive \(C^2\)-generator closure rejected**)

**Fence:** Closure of positive type is **not** positivity of \(T\), **not** B1, and **not** RH.

---

## 0. Spaces

Fix \(L>0\). As in SL-01 / bridge skeleton:

\[
\mathcal{V}_L
=
\bigl\{
F\in C^2(\mathbb{R}):
F\text{ even},\;
\operatorname{supp} F\subset[-L,L]
\bigr\},
\quad
\|F\|_{C^2(L)}
=
\|F\|_\infty+\|F'\|_\infty+\|F''\|_\infty.
\]

Fourier cosine transform (playpen convention on the critical line):

\[
\varphi_F(t)
=
\widehat{F}\bigl(\tfrac12+it\bigr)
=
2\int_0^L F(x)\cos(tx)\,dx.
\]

**Positive type (continuous, compact support).** \(F\in C(\mathbb{R})\) even with
\(\operatorname{supp} F\subset[-L,L]\) is of *positive type* if

\[
\varphi_F(t)\ge 0
\quad\text{for all }t\in\mathbb{R}
\]

(equivalently: for all continuous compactly supported test functions \(h\),
\(\iint F(x-y)h(x)\overline{h(y)}\,dx\,dy\ge 0\)). Write

\[
\mathcal{P}_L
:=
\bigl\{
F\in\mathcal{V}_L:
\varphi_F\ge 0
\bigr\}.
\]

**Factorable (Recipe A squares).** With \(L_g:=L/2\),

\[
\mathcal{G}_{L_g}
:=
\bigl\{
g\in C^2(\mathbb{R}):
g\text{ even},\;
\operatorname{supp} g\subset[-L_g,L_g]
\bigr\},
\]

\[
\mathcal{A}_L^{\square,C^2}
:=
\bigl\{
g*g
:
g\in\mathcal{G}_{L_g}
\bigr\}
\subset
\mathcal{P}_L,
\]

where \((g*g)(x)=\int g(y)g(y-x)\,dy\). (Even real \(g\): \(\varphi_{g*g}=|\hat g_{\mathrm{cos}}|^2\).)

Bridge class \(\mathcal{A}_N\) of Cycles 27–29 is identified with \(\mathcal{P}_{\log N}\)
or with \(\mathcal{A}_{\log N}^{\square,C^2}\) according to formulation; this note separates them.

---

## 1. Naive claim (disambiguated)

**Naive SL-03.** If \(F_n=g_n*g_n\) with \(g_n\in\mathcal{G}_{L_g}\) and
\(F_n\to F\) in \(\|\cdot\|_{C^2(L)}\), then there exists \(g\in\mathcal{G}_{L_g}\) with
\(F=g*g\).

**Verdict:** **FALSE**, by the explicit tent/mollifier counterexample in §3.

**Corrected SL-03 (three parts):**

| ID | Statement | Status |
|----|-----------|--------|
| **SL-03a** | \(\mathcal{P}_L\) is closed in \(\mathcal{V}_L\) | PROOF_CANDIDATE (§2) |
| **SL-03b** | \(C^2\)-limits of elements of \(\mathcal{A}_L^{\square,C^2}\) lie in \(\mathcal{P}_L\); they admit an \(L^2\) factorization \(F=g*g\) with \(g\in L^2\), \(\operatorname{supp} g\subset[-L_g,L_g]\) a.e. | PROOF_CANDIDATE (§4) |
| **SL-03c** | \(\mathcal{A}_L^{\square,C^2}\) is not closed in \(\mathcal{V}_L\) | PROOF_CANDIDATE, explicit counterexample (§3) |

Bridge programme uses **SL-03a** (and SL-01), not SL-03c.

---

## 2. SL-03a — Bochner / Fourier closure of \(\mathcal{P}_L\)

**Lemma 2.1 (Fourier continuous on \(\mathcal{V}_L\)).**  
The map \(F\mapsto\varphi_F\) is continuous \(\mathcal{V}_L\to C_b(\mathbb{R})\) (bounded continuous),
and in fact

\[
\|\varphi_F\|_\infty
\le
2L\|F\|_\infty
\le
2L\|F\|_{C^2(L)}.
\]

Moreover \(\varphi_F(t)=O((1+|t|)^{-2})\) by two integrations by parts using \(F''\),
uniformly for \(\|F\|_{C^2(L)}\le 1\).

*Proof.* Immediate from the integral definition; decay: integrate by parts twice against
\(\cos(tx)\) using \(F(\pm L)=F'(\pm L)=0\) (support interior to a slightly larger interval,
or approximate). \(\square\)

**Theorem 2.2 (SL-03a).** \(\mathcal{P}_L\) is a closed convex cone in the Banach space \(\mathcal{V}_L\).

*Proof.* Convexity is clear. If \(F_n\in\mathcal{P}_L\) and \(F_n\to F\) in \(C^2\), then
\(\varphi_{F_n}\to\varphi_F\) uniformly on \(\mathbb{R}\) by Lemma 2.1. Each \(\varphi_{F_n}\ge 0\),
so \(\varphi_F\ge 0\). Also \(F\in\mathcal{V}_L\). Hence \(F\in\mathcal{P}_L\). \(\square\)

**Remark 2.3 (classical form).** Continuity of positive type under *uniform* limits on
compacts is Bochner's theorem for continuous functions of positive type on \(\mathbb{R}\)
(the Fourier–Stieltjes measure converges weakly; here absolute continuity of the spectral
measure is preserved under \(C^2\) compact support because \(\varphi_F\in L^1\)). No RH input.

---

## 3. SL-03c — an actual counterexample to C²-generator closure

**Withdrawal of the earlier argument.** A weak Fourier decay estimate does
not prove nonclosure. Also the nonnegative real-axis square root of an
analytic function need not be real analytic (sqrt(t²)=|t|), and it need not
have compactly supported inverse transform. A support-additivity theorem
for compact factors cannot prove compactness of an unknown factor.

Here is a direct closure counterexample. Choose a>0 with a<L/2 and let
u(x)=(a−|x|)_+, the real even tent. Then F=u*u is a cubic spline of class
C² supported in [-2a,2a]. Let η_ε be a smooth even approximate identity
supported in [-ε,ε], with integral one, and take ε<L/2−a. Then
u_ε=u*η_ε is smooth, real, even and supported in [-L/2,L/2]. Moreover
\[
 F_\varepsilon=u_\varepsilon*u_\varepsilon
    =F*\eta_\varepsilon*\eta_\varepsilon\longrightarrow F
       \quad\text{in }C^2(\mathbb R).
\]
Convergence follows by uniform continuity of each derivative of F through
order two and the approximate-identity integral bound.

If F=v*v for a real even compactly supported C² function v, its entire
Fourier transform would satisfy (v_hat−u_hat)(v_hat+u_hat)=0 identically.
The identity theorem on the connected complex plane gives v_hat=u_hat
or v_hat=−u_hat; Fourier uniqueness then gives v=±u. The tent is not C²,
a contradiction. Thus A_L^{square,C²} is not closed in V_L. This proves
the stated nonclosure, but says nothing about positivity of T.

## 4. SL-03b — compact L² factors for limits of squares only

**Proposition.** If F_n=g_n*g_n→F in C², with each g_n real even and
supported in [-L/2,L/2], then F=g*g for some real even
\(g\in L^2([-L/2,L/2])\). This is a limit-of-squares assertion, not a
factorization of every positive-type F in P_L.

*Proof.* The identity ||g_n||₂²=F_n(0) bounds the sequence in the real
Hilbert space of even L² functions on [-L/2,L/2]. It has a weakly
convergent subsequence: in an orthonormal basis, extract convergent
coordinates diagonally; the uniform norm bound places the limit
coordinates in ℓ² and approximation by finite-coordinate vectors proves
weak convergence. Let g be that limit, extended by zero outside the interval.

For every complex z, integration against cos(zx) is a continuous linear
functional on this fixed-support Hilbert space (apply its real and imaginary
parts). Hence g_hat_n(z)→g_hat(z). Also F_n→F in L¹ on [-L,L], so
F_hat_n(z)→F_hat(z). Passing to the limit in F_hat_n(z)=g_hat_n(z)² gives
F_hat(z)=g_hat(z)². Fourier uniqueness gives F=g*g, and the convolution
is continuous by L² translation continuity. \(\square\)

For an arbitrary F in P_L, real-axis spectral square roots give an L²
autocorrelation factor without this compact-support conclusion. The
correct separate compact-factor theorem uses general autocorrelation,
not necessarily a real-even square; see `a_n_controlling_definition.md`
§§8–10. Its counterexample proves that real-even squares cannot be dense
in the whole P_L. The previous attempt to deduce support of a real-even
spectral square root by applying Titchmarsh before proving compactness is
withdrawn.

## 5. Passage of inequalities (bridge use)

**Corollary 5.1 (non-negativity passes to \(C^2\) limits).**  
Assume SL-01: \(|T(F)|\le C(L)\|F\|_{C^2(L)}\) on \(\mathcal{V}_L\) (hence \(T\) continuous).  
If \(F_n\in\mathcal{P}_L\), \(T(F_n)\ge 0\), and \(F_n\to F\) in \(C^2\), then \(F\in\mathcal{P}_L\) and
\(T(F)\ge 0\).

Same statement with \(W_N\) in place of \(T\) on the slice \(L=\log N\) (B1c).

*Proof.* SL-03a gives \(F\in\mathcal{P}_L\). Continuity of \(T\) gives \(T(F)=\lim T(F_n)\ge 0\). \(\square\)

**Role vs SL-02.**  
Corollary 5.1 upgrades positivity on a dense subclass of \(\mathcal{P}_L\) to all of \(\mathcal{P}_L\).
The dense subclass would be the job of a separate theorem. The advertised
real-even-square subclass is not dense in \(\mathcal P_L\), so that instance
of the transfer is unavailable. Density within a generator space then
squaring reaches only its square image, not the whole positive-type slice.
SL-03 only passes inequalities along sequences that actually converge.

**Dependency for B1 full:**

\[
\underbrace{\text{B1a }\forall M}_{\text{Gram PSD ladder}}
+
\underbrace{\text{SL-02}}_{\text{density in }\mathcal{P}_L}
+
\underbrace{\text{SL-01}}_{\text{continuity of }W_N}
+
\underbrace{\text{SL-03a}}_{\text{limit stays in }\mathcal{P}_L}
\;\Longrightarrow\;
W_N\ge 0\text{ on }\mathcal{A}_N=\mathcal{P}_{\log N}.
\]

(Still for each fixed \(N\); SL-04 / ∀\(N\) remains separate. No RH.)

---

## 6. What was rejected

| Claim | Status |
|-------|--------|
| \(C^2\)-limits of \(g_n*g_n\) stay in \(\mathcal{A}_L^{\square,C^2}\) | **Rejected** as bridge axiom (SL-03c) |
| \(C^2\)-limits of positive-type \(C^2\) stay positive-type | **PROOF_CANDIDATE** (SL-03a) |
| \(L^2\) factorization of limits | **PROOF_CANDIDATE** (SL-03b) |
| Finite Gram certs + SL-03 \(\Rightarrow\) RH | **Forbidden** (needs B1a∀, SL-02, SL-04, Weil) |

---

## 7. Classical anchors (no new analysis claimed beyond bookkeeping)

1. **Bochner:** continuous functions of positive type on \(\mathbb{R}\) are Fourier transforms
   of finite positive measures; closed under uniform-on-compacts limits.
2. **Plancherel / spectral square root:** \(\varphi\ge 0\) in \(L^1\) \(\Rightarrow\) \(L^2\) amplitude.
3. **Titchmarsh convolution theorem:** support additivity for compactly supported convolutions.
4. **Paley–Wiener:** compact support \(\Leftrightarrow\) exponential type of Fourier transform.

Explicit constants and full \(\varepsilon\)-\(\delta\) bookkeeping for playpen Fourier normalizations
are left as routine (same normalizations as SL-01 proof note).

---

## 8. Status line for ledger

- **SL-03a:** PROOF_CANDIDATE — closed cone \(\mathcal{P}_L\subset\mathcal{V}_L\).
- **SL-03b:** PROOF_CANDIDATE — \(L^2\) factorization of limits of squares.
- **SL-03c:** PROOF_CANDIDATE — nonclosure proved by the explicit counterexample;
  the opposite naive closure claim is false.
- **Bridge:** SL-03 + SL-01 pass inequalities after a valid density theorem;
  real-even-square density in the full \(\mathcal P_{\log N}\) is refuted.
- **CLAIM-RH:** OPEN. Finite certs unchanged.
