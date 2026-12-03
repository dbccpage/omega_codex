# A3 — Analytic \(W_N\) skeleton (post-mesh pivot)

**AuthorityEffect:** None  
**Cycle:** 039  
**Status:** DEFINED / PROOF_CANDIDATE (identities); method-kill and density
upgrades withdrawn in PR #204. No RH claim or proved campaign terminal.

---

## 0. Motive (from C36–C38)

Nested true even cubics \(S_h^{\mathrm{even}}\) exist. Finite scans report
decreasing raw Gram eigenvalues, not a proved normalized limiting infimum
or impossibility of a uniform certificate. A3 asks for analytic control of

\[
W_N\big|_{\mathcal{A}_N^{\square}}\ge 0
\]

for fixed \(N\) (probe: \(N=5\)).

---

## 1. Exact identities

### 1.1 Playpen conventions

Even real \(F\in C^2_c(\mathbb{R})\),

\[
\widehat{F}(s)
=
\int_{\mathbb{R}} F(x)\,e^{(s-1/2)x}\,dx,
\quad
\varphi(t)
=
\widehat{F}\bigl(\tfrac12+it\bigr)
=
2\int_0^\infty F(x)\cos(tx)\,dx.
\]

Weil / Guinand–Weil arithmetic+arch side (master sheet):

\[
T(F)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{n\ge 2}
\frac{\Lambda(n)}{\sqrt{n}}
\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F),
\]

\[
W_\infty(F)
=
\frac1\pi\int_0^\infty \varphi(t)\,\Psi(t)\,dt,
\quad
\Psi(t)
=
\operatorname{Re}\psi\bigl(\tfrac14+\tfrac{it}{2}\bigr)-\log\pi.
\]

Finite truncation:

\[
W_N(F)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{2\le n\le N}
\frac{\Lambda(n)}{\sqrt{n}}
\bigl(F(\log n)+F(-\log n)\bigr)
+
W_\infty(F).
\]

### 1.2 Support truncation identity (PROOF_CANDIDATE — elementary)

**Lemma A3-1.**  
If \(\operatorname{supp} F\subset[-\log N,\log N]\), then for every integer \(n>N\),
\(F(\log n)=F(-\log n)=0\), hence

\[
\boxed{
T(F)=W_N(F).
}
\]

*Proof.* \(|\log n|>\log N\) for \(n>N\), so both point evaluations vanish. All other terms
in \(T\) and \(W_N\) coincide. \(\square\)

**Lemma / Corollary A3-2 (support-slice identity only).**
For the full support-slice class,
\[
 W_N|_{\mathcal A_N^{\rm slice}}=T|_{\mathcal A_N^{\rm slice}}.
\]
This follows from A3-1, without any density argument. **WITHDRAWN:** the
former statement that Boas–Kac factorization and an H^s density theorem
close the real-even-square-to-slice bridge. The constructive simple-complex-
zero example in `a_n_controlling_definition.md` §§9–10 refutes that
fixed-support density claim, including the stated 1/2<s<5/2 window.
Continuity of T passes inequalities along existing approximating sequences;
it does not construct the impossible sequences claimed there. Thus
positivity only on A_N^square has not been promoted to full-slice positivity.

### 1.3 Zero-side form (CLASSICAL external)

Under the sufficient C_c² hypotheses and primary-source normalization check
in `archimedean_w_infty.md` §2.1,

\[
T(F)
=
\sum_{\rho}
\widehat{F}(\rho)
\quad\text{(nontrivial zeros \(\rho\); convention-matched)}.
\]

Combined with A3-1: for \(F\in\mathcal{A}_N\),

\[
W_N(F)
=
\sum_{\rho}
\widehat{F}(\rho).
\]

**RH \(\Rightarrow\) B1:** if every \(\rho=\tfrac12+i\gamma\) and \(F=g*g\) so
\(\varphi(t)=\widehat{F}(\tfrac12+it)\ge 0\), then
\(\widehat{F}(\rho)=\varphi(\gamma)\ge 0\) and \(W_N(F)=\sum_\gamma\varphi(\gamma)\ge 0\).  
(CLASSICAL Weil; no night-loop input.)

**Converse fragment:** \(W_N\ge 0\) on all of \(\mathcal{A}_N\) is the support-\(\log N\) case of
the full-slice criterion. It does not supply that criterion's all-support
premise; no logical-independence theorem is claimed here.

---

## 2. Term-by-term sign ledger on \(\mathcal{A}_N^{\square}\)

Let \(F=g*g\) with \(g\) even, real, \(\operatorname{supp} g\subset[-\tfrac12\log N,\tfrac12\log N]\)
(Recipe A), so \(F\in\mathcal{A}_N^{\square}\subset\mathcal{A}_N\). Playpen:
\(\widehat{F}(s)=\hat g(s)\hat g(1-s)\), \(\varphi=|\hat g(\tfrac12+it)|^2\ge 0\).

| Term | Expression | Sign on \(\mathcal{A}_N^{\square}\)? | Status |
|------|------------|--------------------------------------|--------|
| **Poles** | \(\widehat{F}(0)+\widehat{F}(1)\) | For even \(g\): \(\hat g(1)=\hat g(0)\), so \(=2\hat g(0)^2\ge 0\) | PROOF_CANDIDATE (elementary) |
| **Arithmetic** | \(-\sum_{n\le N}\frac{\Lambda(n)}{\sqrt n}(F(\log n)+F(-\log n))\) | **No sign.** \(F=g*g\) need not be pointwise \(\ge 0\); even pairs can make \(F(\log n)<0\) | UNKNOWN / indefinite |
| **Archimedean** | \(W_\infty=\frac1\pi\int_0^\infty\varphi\Psi\) | \(\varphi\ge 0\), but \(\Psi\) **changes sign** (negative near \(0\), \(\sim\log(|t|/2)-\log\pi>0\) for large \(t\)) | indefinite without weight estimates |
| **Zero side** | \(\sum_\rho\widehat{F}(\rho)\) | \(\ge 0\) under RH; **unknown** unconditionally | OPEN (= Weil fragment) |
| **Full \(W_N=T\)** | sum of above | OPEN for \(L=\log N\not\ll 1\) | OPEN |

**Historical cancellation observations:** experimental residual floors showed cancellations of order
\(10^{-6}\)–\(10^{-12}\) against combined arithmetic+arch (C36–C38), so the positive pole
term alone did not give a lower-bound certificate in those finite replays.
This is not a theorem excluding every pole-based estimate.

---

## 3. Small-support imports and method claims: corrected boundary

**WITHDRAWN:** the asserted numeric Yoshida threshold L0=log3 and the
claim that N=5 is outside every relevant unconditional positivity range.
The cited titles did not establish that exact class and normalization.
Any small-support application must name and check its theorem, test class,
and support parameter. A placeholder numeric comparison is not such a proof.

**WITHDRAWN:** KR-A3 as a proved method-kill statement. The support identity
is exact, but it does not prove that analytic identities, finite-dimensional
arguments with an all-level theorem, or other methods are impossible.
The false square-to-slice equivalence cannot supply that conclusion.

## 4. What the mesh eigenvalues actually measure

For the exact generator matrix G and coefficient vector b,
\(\min_{\|b\|_2=1}b^\top Gb=\lambda_{\min}(G)\). This is a
coefficient-normalized quantity. If the intended norm is ||g_b||₂, define
the mass matrix B_jk=〈ψ_j,ψ_k〉 and use
\[
 \inf_{b\ne0}\frac{b^\top Gb}{b^\top Bb}.
\]
Only with a proved compatible form core and refinement/continuity argument
can finite normalized minima be related to an infinite-dimensional
infimum. The earlier assertion that ordinary Gram eigenvalues converge to
an unspecified ||F||_* infimum is withdrawn. Basis rescaling alone can
make raw eigenvalues tend to zero without changing a positive normalized
gap; see `b1a_forall_m_obstruction.md` §13.

Finite zero-cancellation computations also do not establish an arbitrarily
small **full** zero sum: RH, tail constants, and their dependence on the
chosen test must be accounted for. The normalized infimum remains OPEN.

## 5. Analytic obligations, not an exhaustive list of routes

| ID | Candidate statement | Current boundary |
|----|---------------------|------------------|
| A3-L0 / A3-1 | T=W_N at fixed support | Analytic identity from definitions |
| A3-L1 | Positive operator/form representation on a declared generator space | OPEN; would concern its square class unless another transfer is proved |
| A3-L2 | Explicit Q−U decomposition plus a bound Q≥U on a declared normalized class | OPEN; constants and normalization must be proved |
| A3-L3 | Control full off-line-zero contributions by other terms | OPEN; no implicit assumption that all zeros are on the line |
| A3-L4 | A matching local-positivity theorem at a declared support | OPEN until the theorem and class are checked |

These are possible targets, not a proof that other targets are impossible.
Support-local positivity for a subclass is not automatically full-slice
positivity. The all-support full-slice criterion is stated with its verified
primary import in `weil_criterion_finite_wn.md` §3.1.

## 6. Q−U decomposition retained as an unproved attack template

For real even g of the declared half-support, set F=g*g and
\(\Psi_+=\max(\Psi,0)\), \(\Psi_-=\max(-\Psi,0)\). Let
\[
 Q(F)=2\widehat g(0)^2+\frac1\pi\int_0^\infty\varphi(t)\Psi_+(t)dt\ge0,
\]
\[
 U(F)=2\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt n}F(\log n)
       +\frac1\pi\int_0^\infty\varphi(t)\Psi_-(t)dt.
\]
Here g_hat uses the same centered Laplace convention as F_hat; its value
at s=0 is not the unweighted Fourier value at frequency zero. Absolute
convergence follows from the compact C² bounds. Algebra gives W_N=Q−U.
The needed inequality Q≥U is **not** proved by this decomposition.
Neither a tiny sampled residual nor a negative lower estimate for Q−U
is a negative value of the actual functional.

## 7. Status of the advertised conclusions

| ID | Status after PR #204 review |
|----|----------------------------|
| A3-1 | PROOF_CANDIDATE, written support identity |
| A3-2 | Support-slice restriction identity only; former H^s square-to-slice closure WITHDRAWN / REFUTED |
| A3-poles | Analytic identity for real even convolution generators; Lean covers assumed natural-number equalities only |
| A3-Yoshida | Exact threshold application unverified; old log3 claim withdrawn |
| KR-A3 | No proved exclusion of all finite-dimensional or elementary analytic methods |
| A3-L2 | OPEN, Q−U template is not positivity |
| I_N | OPEN; raw Gram minima do not identify it |
| CLAIM-RH / global terminal verdict | OPEN |

A validated negative value of full W_N on a single admissible positive-type
test would already be an RH falsification candidate by the explicit formula;
no continuum limit is needed for that witness. A failed sufficient estimate,
an incomplete arithmetic residual, or a floating eigenvalue is not such a
witness. The programme is not proved exhausted by the finite scans.
