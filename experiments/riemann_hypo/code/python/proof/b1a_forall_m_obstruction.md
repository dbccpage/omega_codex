# B1a-∀M — fixed-\(N\) obstruction packet

**AuthorityEffect:** None  
**Cycle:** 036 / 050 / PR #204 mathematical repair
**Status:** B1a-∀M and normalized I_N remain OPEN. The Cycle 50 claims I_N=0, structural G4/G5, and confirmation/refutation of the opposing bets are WITHDRAWN for the defects below. Finite experiments remain finite evidence; this note proves no RH statement.

---

## 0. Target statement

Fix \(N\ge 2\) (canonical probe: \(N=5\), origin mode). Write
\(d=M+2\), \(h=L_g/(M+4)\), \(L_g=\tfrac12\log N\), and let \(G_{N,M}\) be the Gram matrix of
\(W_N\) on coefficient space of \(\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) (playpen assembly:
exact poles+\(F\), Simpson \(W_\infty\)).

**B1a-∀M (fixed \(N\)).**  
For every integer \(M\ge 0\), \(G_{N,M}\succeq 0\) (equivalently
\(W_N\ge 0\) on \(\mathcal{S}^{\mathrm{ori}}_{N,M}\)).

**What the night loop has:** conditional numerical Simpson replays at **sparse**
\((N,M)\) (origin: \((5,2)\), \((16,3)\), \((32,3)\), \((64,3)\); margin ladder similar),
each under a **declared** \(M_4\) and \(c_\star=(3d-1)/2\).  
**What B1a-∀M needs:** the same for **all** \(M\), with a proof or a uniform certificate
scheme — not a finite checklist.

---

## 1. Formal gap list (sparse cert \(\to\) ∀\(M\))

| ID | Gap | Why finite-\(M\) certs do not close it |
|----|-----|----------------------------------------|
| **G1 Nesting** | Recipe A spaces are **not nested** | \(h=L_g/(M+4)\) couples mesh to \(M\). In general \(\mathcal{S}^{\mathrm{g,ori}}_{N,M}\not\subset\mathcal{S}^{\mathrm{g,ori}}_{N,M'}\) for \(M<M'\). PSD at \(M'\) does **not** restrict to PSD at \(M\), and there is no “check the finest \(M\) only” reduction. |
| **G2 \(c_\star(d)\)** | Weyl factor grows in dimension | \(c_\star=(3d-1)/2\) with \(d=M+2\) is linear in \(M\). Entrywise/Simpson residual \(E_W\) is amplified by \(c_\star\) (TW-01). Larger \(M\) ⇒ larger \(\varepsilon\) for the same quadrature. |
| **G3 \(M_4(M)\)** | Declared fourth-derivative majorant is \(M\)-dependent | \(M_4\) is measured on pol directions in \(\mathbb{R}^d\); as \(h\downarrow\), \(\varphi(t)=|\hat g|^2\) oscillates out to \(t\sim 1/h\), so \(\max|f^{(4)}|\) on \([0,T_0]\) typically **grows**. No proved \(M_4\le C\,M^\alpha\) uniform envelope (QA-13b still OPEN). |
| **G4 \(\lambda_{\min}(M)\)** | Residual floor collapses in \(M\) | Float scan (C36, \(N=5\) origin): \(\lambda_{\min}\) drops from \(\sim 10^{-4}\) at \(M=0\) to \(\sim 5\cdot 10^{-10}\) at \(M=12\). Cert needs \(\varepsilon(M)<\lambda_{\min}(M)\); both sides move adversely. |
| **G5 \(\kappa(G)\)** | Condition number blows up | Same scan: \(\kappa\sim\lambda_{\max}/\lambda_{\min}\) from \(\sim 10^{2}\) to \(\sim 10^{8}\) by \(M=12\). Interval / float PSD becomes numerically and rigorously harder. |
| **G6 No algebraic identity** | \(G_{N,M}\) is transcendental | Entries mix exact poles/\(F\) with digamma integrals. No closed-form factorization or diagonalization giving PSD for free. |
| **G7 Density ≠ PSD** | SL-02-origin is orthogonal | Density of \(\bigcup_M\mathcal{S}^{\mathrm{ori}}_{N,M}\) in \(\mathcal{A}_N^{\square}\) (C35) transfers positivity **only after** B1a-∀M + SL-01. Density does not create spectral gaps. |

**Meta-obstruction (B1a-scale):**  
A proof of B1a-∀M by “certify each \(M\) with the C30–33 stack” requires, for every \(M\),

\[
c_\star(M)\,E_W\bigl(n_t,M_4(M),T_0\bigr)
<
\tfrac12\lambda_{\min}(G_{N,M}).
\]

Without analytic control of \(\lambda_{\min}(M)\) from below and \(M_4(M)\) from above, this is an
**infinite family of independent numerical obligations**, not a theorem.

---

## 2. Nested multiresolution is not what Recipe A provides

Standard cubic B-spline multiresolution on a **fixed** dyadic grid satisfies

\[
V_{h}\subset V_{h/2}\subset\cdots
\]

(Curry–Schoenberg / de Boor). On nested spaces, PSD of the Gram of a continuous
quadratic form on \(V_{h/2}\) **does** restrict to PSD on \(V_h\).

Recipe A **breaks** nesting by re-spacing centers as \(M\) changes:

\[
h(M)=\frac{L_g}{M+4},\qquad
\text{centers }=\{0\}\cup\{(k+2)h(M)\}_{k=0}^{M}.
\]

Each \(M\) is a **different** geometric partition of \([-L_g,L_g]\), not a refinement of a
common knot sequence. Therefore:

- B1a-∀M cannot be reduced to a single large-\(M\) certificate by restriction;
- the experimental ladder (fixed small \(M\), scale \(N\)) never touches the \(M\to\infty\)
  direction required by SL-02 density.

**Repair option (structural, not done):** redefine the model family as nested dyadic
even cubic splines \(V_j\) with \(h_j=L_g/2^j\), prove B1a on \(\{V_j\}\), then invoke
density of \(\bigcup_j V_j\) in \(\mathcal{G}_N\). That is a **grammar change** of the
finite model (declare allopoiesis if adopted).

---

## 3. Experimental witness — \(\lambda_{\min}\) vs \(M\) at \(N=5\) origin

**EXP-C036** (float only; \(T_0=200\), \(n_t=10^5\), exact poles+\(F\), Simpson \(W_\infty\);
**not** certified; **not** RH):

| \(M\) | \(d\) | \(h\) | \(\lambda_{\min}\) (float) | \(\lambda_{\max}\) | \(\kappa\) | \(c_\star\) |
|------:|------:|------:|---------------------------:|-------------------:|-----------:|----------:|
| 0 | 2 | 0.201 | \(1.24\times 10^{-4}\) | \(1.66\times 10^{-2}\) | \(1.3\times 10^{2}\) | 2.5 |
| 1 | 3 | 0.161 | \(6.74\times 10^{-6}\) | \(3.57\times 10^{-2}\) | \(5.3\times 10^{3}\) | 4.0 |
| 2 | 4 | 0.134 | \(2.70\times 10^{-6}\) | \(7.39\times 10^{-2}\) | \(2.7\times 10^{4}\) | 5.5 |
| 3 | 5 | 0.115 | \(6.63\times 10^{-7}\) | \(1.06\times 10^{-1}\) | \(1.6\times 10^{5}\) | 7.0 |
| 4 | 6 | 0.101 | \(1.57\times 10^{-7}\) | \(1.30\times 10^{-1}\) | \(8.3\times 10^{5}\) | 8.5 |
| 5 | 7 | 0.089 | \(9.05\times 10^{-8}\) | \(1.44\times 10^{-1}\) | \(1.6\times 10^{6}\) | 10.0 |
| 6 | 8 | 0.080 | \(3.40\times 10^{-8}\) | \(1.50\times 10^{-1}\) | \(4.4\times 10^{6}\) | 11.5 |
| 8 | 10 | 0.067 | \(7.10\times 10^{-9}\) | \(1.50\times 10^{-1}\) | \(2.1\times 10^{7}\) | 14.5 |
| 10 | 12 | 0.057 | \(1.46\times 10^{-9}\) | \(1.44\times 10^{-1}\) | \(9.8\times 10^{7}\) | 17.5 |
| 12 | 14 | 0.050 | \(5.20\times 10^{-10}\) | \(1.36\times 10^{-1}\) | \(2.6\times 10^{8}\) | 20.5 |

**Observations (EXPERIMENTAL):**

1. \(\lambda_{\min}(M)\) decays **super-algebraically / roughly exponentially** in \(M\)
   on this range (\(\sim 10^{-4}\to 10^{-9.3}\) over \(\Delta M=12\)).
2. \(c_\star\) grows only linearly — the dominant adversary for numerical margin (conditional majorants) is
   \(\lambda_{\min}\) collapse, not \(c_\star\) alone.
3. All scanned \(\lambda_{\min}>0\) at this float budget; **no** finite obstruction
   candidate. Residual-floor risk rises: at \(M=12\), \(\lambda_{\min}\sim 5\cdot 10^{-10}\)
   is near double-precision assembly noise for \(n_t=10^5\).
4. Matches earlier residual-floor dramas at higher \(N\) denser \(M\) (C12–C15): sign
   flips under grid refinement when \(|\lambda_{\min}|\lesssim\) residual.

**Prior ladder (sparse \(M\approx 2\text{–}3\))** sits in the still-comfortable regime
(\(\lambda_{\min}\gtrsim 10^{-8}\)–\(10^{-6}\)) and does **not** sample G4–G5 at large \(M\).

---

## 4. Kill route vs proof strategies

### 4.1 Kill route (what finite-\(M\) night certs cannot do alone)

**KR-B1a.**  
Under Recipe A (non-nested, \(M_4\) declared per \(M\), \(c_\star\propto d\), and
empirically \(\lambda_{\min}(M)\to 0\) fast), the implication

\[
\bigl(\text{numerical PSD margin (conditional majorants) at finitely many }M\bigr)
\;\Longrightarrow\;
\text{B1a-∀M}
\]

is **false as a logical schema**: values outside the checked finite family
are unconstrained without another relation or theorem. A new M is a new
obligation; a strictly harder budget is an observation on the sampled ladder,
not a theorem for every M. A sufficient but not necessary ingredient would be
a **uniform-in-M analytic lower bound**

\[
\lambda_{\min}(G_{N,M})
\ge
\eta_N
>
0
\quad\text{for all }M
\]

A proved positive M-dependent lower bound with a compatible error budget, or
an exact symbolic argument valid for all M, could also suffice. Sparse PSD
alone is not an inductive step; there is no largest finite member of an
infinite nested exhaustion to certify once and for all.

**Fence:** KR-B1a kills a *method*, not the *statement*. \(W_N\) may still be \(\ge 0\) on
all spline spaces (e.g. if RH holds and approximation is faithful). The night-loop
Simpson replay stack is the wrong tool for ∀\(M\) without new analysis.

### 4.2 Strategies that could still close B1a-∀M (A)

| ID | Strategy | Cost | Notes |
|----|----------|------|-------|
| **A1 Nested re-model** | Dyadic even cubics \(V_j\subset V_{j+1}\); PSD on each \(V_j\) or a valid limit argument | grammar change | Restores restriction; still needs a proof covering all levels, not necessarily a uniform gap |
| **A2 Uniform gap** | Prove \(\lambda_{\min}(G_{N,M})\ge\eta_N>0\) all \(M\) | near-RH hard | If true with \(\eta_N\) independent of continuum zeros, strong; likely false as \(M\to\infty\) if continuum form has near-null directions |
| **A3 Continuum first** | Prove \(W_N\ge 0\) on all of \(\mathcal{A}_N^{\square}\) by explicit formula / Weil without splines | hardest | Makes B1a automatic; essentially the finite Weil inequality |
| **A4 Soft gap + budget** | Prove \(\lambda_{\min}(M)\ge c\,e^{-\alpha M}\) and \(M_4(M),c_\star(M)\) so that some \(n_t(M)<\infty\) always works | intermediate | Turns ∀\(M\) into a **uniform estimate** problem; still infinite certs unless the estimate is non-constructive PSD |
| **A5 Analytic or validated PSD** | A sign proof for each \(G_{N,M}\), with a uniform rule covering all dimensions | OPEN | Transcendental entries do not by themselves prove such certificates impossible |

**Realistic programme split:**

- **Finite obstruction hunt (Q-bridge A):** keep sparse \((N,M)\) certs / falsifiers —
  already mature through origin \(G_{64}\).
- **B1a-∀M (bridge B1):** requires a proof valid for every M, such as a
  justified approximation transfer or analytic certificate scheme. The
  listed strategies are not exhaustive, and a positive uniform gap is not
  logically necessary for nonnegativity.

---

## 5. Concrete next attack (single packet)

**QA-24 / nested dyadic origin model (design + one cert):**

1. Define even cubic B-spline spaces \(V_j\) on \([-L_g,L_g]\) with **fixed** dyadic knots
   \(h_j=L_g/2^{j+2}\) (margin \(\ge 2h_j\)), including origin lobe; verify
   \(V_j\subset V_{j+1}\) by construction.
2. Assemble \(G^{(j)}\) for \(N=5\), \(j=0,1,2\) with the C30 Simpson stack; report
   \(\lambda_{\min}\), nesting of spans (numerical inclusion), and whether restriction
   PSD consistency holds.
3. Deliverable: `proof/nested_dyadic_model.md` + experiment JSON
   `NESTED_DYADIC_G5_J*` verdicts.

**Success:** either a viable nested replacement for Recipe A (path A1 opened), or a
documented failure (knot margin / even subspace not nested as hoped) → pivot to A3
obstruction or residual-floor theory.

**Out of scope:** claiming B1a-∀M from nested design alone; RH.

---

## 8. Normalized infimum: definition retained, asserted answer withdrawn

Let L=log N, L_g=L/2 and let G_N be the real-even C^2 generators supported
in [-L_g,L_g], as defined in a_n_controlling_definition.md. For F=g*g,
\[
F(0)=\int g(x)^2\,dx=\|g\|_2^2.
\]
The nontrivial variational target is
\[
I_N^{\rm square}=\inf_{g\in\mathcal G_N,\ \|g\|_2=1}W_N(g*g),
\qquad
I_N^{\rm slice}=\inf_{F\in\mathcal A_N^{\rm slice},\ F(0)=1}W_N(F).
\]
With the fixed Fourier convention, \(\varphi(t)=|\mathcal Fg(t)|^2\) and
integral phi(t) dt=2pi for a normalized generator. These definitions and
normalization identities are valid. Neither infimum's value is established
by the finite records. In particular, nonnegativity of either infimum is an
additional mathematical assertion, not part of taking an infimum.

## 9. Explicit-formula hypothesis audit

**WITHDRAWN:** the unconditional replacement of every nontrivial zero by
rho=1/2+i gamma in the former Section 9.2. In the estate's convention,
\[
\widehat F(s)=\int F(x)e^{(s-1/2)x}\,dx.
\]
An off-line zero rho=beta+i gamma is evaluated at beta+i gamma, not at
1/2+i gamma. Real-axis positivity of phi does not imply positivity at that
complex argument. Under the explicit-formula admissibility and summation
hypotheses, the full sum is sum_rho widehat F(rho), with multiplicities.
Only after adding RH can one rewrite it as
\[
W_N(g*g)=2\sum_{\gamma>0}m_\gamma|\mathcal Fg(\gamma)|^2\ge0.
\]
This identity is useful conditionally, but using it as unconditional input
to an RH positivity programme is circular. The old derivation also assumed
0<=I_N^{slice} in its squeeze argument without proving it.

## 10. Finite cancellation does not control an infinite tail

Finite cancellation itself is available. Given K distinct positive
frequencies, their cosine evaluation functionals impose finitely many
linear conditions on the infinite-dimensional real-even smooth functions
with support strictly inside [-L_g,L_g]. A nonzero function in their common
kernel can be normalized in L^2. This establishes existence for EACH K,
not an estimate uniform in K and not an explicit certified infinite sequence.

**WITHDRAWN:** the former Section 12.1 bound used one C_m after choosing a
different g_K for every K, then let K tend to infinity. Smoothness alone
provides constants depending on g_K. Also C^m alone does not justify m+1
integrations by parts. A valid version for integer r>=2 and smooth g_K is
\[
|\mathcal Fg_K(t)|\le D_{K,r}|t|^{-r},\qquad
D_{K,r}=\|g_K^{(r)}\|_{L^1}.
\]
With the named zero-counting estimate N(T)=O(T log T), the conditional
RH zero sum obeys a bound of the form
\[
2\sum_{\gamma>\gamma_K}m_\gamma|\mathcal Fg_K(\gamma)|^2
\le C_r D_{K,r}^2\frac{\log\gamma_K}{\gamma_K^{2r-1}}
\]
for sufficiently large cutoff, where C_r is independent of K. To conclude
vanishing one must prove
\[
D_{K,r}^2\log\gamma_K/\gamma_K^{2r-1}\longrightarrow0.
\]
No such growth estimate is supplied. C^2 normalization does not bound those
derivative norms. Canceling the first K values can push spectral mass into
the uncontrolled tail.

The EXP-C050 partial sum over finitely many zeros is therefore a finite
nonnegative partial sum under the critical-line model, not an upper bound
on the full sum. Its cited decimal residuals cannot establish I_N=0 or settle
either opposing bet. The numerical record must state its cutoff, generator
regularity, normalization and uncaptured tail separately.

## 11. Fixed concentration parameters do not yield a vanishing sequence

The former resolution-cell discussion and the quoted prolate concentration
figure were not a proof. Fixing L_g and the interval [-gamma_1,gamma_1]
fixes the time-frequency concentration operator. Its largest concentration
ratio is strictly less than one: this compact operator attains its maximum,
and equality would give a nonzero function both compactly supported in
space and frequency, contradicting uniqueness of its entire transform.
A small positive leakage at one fixed parameter is not leakage tending to
zero as K increases. An L^2 leakage estimate also does not directly bound
point samples at all zero ordinates. No exact prolate value or uniform
sampling inequality is certified by this note.

## 12. The square-to-slice step does not repair the missing tail proof

Only I_N^{slice}<=I_N^{square} follows from inclusion of the normalized
classes. The opposite inequality, or nonnegativity of the slice infimum,
needs additional evidence. The asserted real-even square-to-slice density
is REFUTED by the fixed-support simple-complex-zero example in
 a_n_controlling_definition.md, Sections 9–10. That example is admissible
in the stated H^s window and uses no hypothesis about zeta zeros.

Consequently the old equalities I_N^{square}=I_N^{slice}=0 and the assertion
that the two infima cannot separate are WITHDRAWN. This does not assert
that they do separate for the particular Weil functional; both values
remain unresolved here.

## 13. Gram coordinates, mass normalization and the valid Ritz implication

For a basis psi_1,...,psi_d of a declared generator space let
\[
A_{ij}=Q(\psi_i,\psi_j),\qquad
B_{ij}=\langle\psi_i,\psi_j\rangle_{L^2},\qquad
q(g)=W_N(g*g),
\]
where Q is the associated bilinear form. Then q(sum c_i psi_i)=c^T A c,
whereas ||sum c_i psi_i||_2^2=c^T B c. The normalized discrete infimum is
\[
\alpha_M=\inf_{c\ne0}\frac{c^T A_Mc}{c^T B_Mc},
\]
not the ordinary smallest eigenvalue of A_M unless B_M=I.

**Counterexample to the old identification:** take q(g)=||g||_2^2 and
rescale every basis vector at level M by a_M>0. In an originally orthonormal
basis A_M=B_M=a_M^2 I. Ordinary eigenvalues tend to zero if a_M tends to zero,
although every normalized quotient equals 1 and the condition number is 1.
Thus raw eigenvalue collapse proves neither I_N=0 nor condition-number blowup.

**Valid conditional statement:** if V_M are nested, their union approximates
every normalized admissible generator in a topology in which q and the
L^2 norm are continuous, and B_M is positive definite, then alpha_M decreases
to the continuum infimum over THAT generator class. To prove this, approximate
an arbitrary nearly minimizing normalized generator, normalize its
approximants, and use nesting for all subsequent indices. Dense union without
nesting or eventual approximation does not prove a limit: alternating
span(e_1) with growing initial-coordinate spaces for q(x)=sum |x_j|^2/j
has dense union and infimum zero, but its minima alternate between 1 and
values tending to zero.

A conclusion about condition numbers additionally requires positive minima
and a separately justified positive lower bound for the largest eigenvalue
in a controlled normalization. Those assumptions were not supplied for
Recipe A. G4 and G5 remain finite observations, not proved consequences.

## 14. What a zero infimum would and would not obstruct

If, under separately proved hypotheses, alpha_M tends to zero, no fixed
positive absolute error tolerance can remain below every alpha_M. This is a
valid obstruction to that PARTICULAR uniform-tolerance certification rule.
It does not obstruct a decreasing tolerance, an exact proof for every M,
or nonnegativity obtained from a dense family.

**Counterexample to the broader barrier:** on l^2 put
q(x)=sum_{j>=1}|x_j|^2/j and V_M=span(e_1,...,e_M). Every finite restriction
is positive definite, with minimum 1/M, the global infimum is zero, and q>=0
on all l^2 by its displayed sum of nonnegative terms. Zero infimum therefore
does not kill all finite-dimensional positivity routes.

A finite collection of certificates alone never establishes an unrestricted
universal assertion: outside its finitely many checked coordinates one can
replace a positive diagonal entry by -1 without changing any certificate.
This finite-information statement needs no unproved assertion I_N=0.

## 15. Revised obligations and terminal boundary

| Item | Current status |
|---|---|
| B1a-∀M at fixed N | OPEN; finite checks are not universal evidence |
| I_N^{square}, I_N^{slice} | OPEN; Cycle 50 zero verdict WITHDRAWN |
| critical-line nonnegative zero sum | Conditional on RH plus explicit-formula admissibility |
| cancellation tail | OPEN: control D_{K,r} and the infinite zero tail |
| real-even square-to-slice density | REFUTED in the declared fixed-support H^s window; see constructive counterexample |
| raw Gram eigenvalues as normalized infima | REFUTED by basis rescaling; use the mass matrix |
| G4/G5 | Finite numerical observations; universal limits not proved |
| fixed positive tolerance when minima vanish | Valid conditional obstruction only |
| every finite-dimensional positivity route blocked | WITHDRAWN; diagonal counterexample above |
| CLAIM-RH | OPEN |

The previous PROVED/CONDITIONAL labels for EXP-C050, I_N=0 and the asserted
terminal barrier are withdrawn explicitly; calling a statement conditional
without naming the missing uniform estimate did not supply a proof.
The Lean elementary tier contains arithmetic sublemmas, not the analytic
hypotheses, infinite tail bound, variational convergence or RH bridge used
by those former labels.
