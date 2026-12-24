<!-- PR #1512 repair Slice C: ANA-008 manuscript integration snippet.
     Insert as a new subsection (suggested: inside Appendix LPC, after
     LPC.2, or as LPC.2a). Do NOT overwrite projection_obstruction.md;
     do not renumber existing sections; Zenodo identity/version untouched
     by this snippet. AuthorityEffect: None.
     Genuinely-new check: the Gram identity PHQHP = (QHP)*(QHP), the
     sharp constant 1/2, and the repeated-projection rate l^2 t^2/(2n)
     are not in the staged manuscript section's theorem list as a
     standalone Gram/sharp/repeated unit (they are distributed across
     LPC.2/LPC.3); this snippet is the consolidated insertable form.
     If LPC.2/LPC.3 are inserted whole, insert only the Gram paragraph
     and the repeated-projection proposition to avoid duplication. -->

### LPC.2a The leakage Gram operator, sharpness, and repeated projection

**Setup (restated for insertion independence).** $\mathcal H$
finite-dimensional, $P^* = P = P^2$, $Q = I - P$, $H^* = H$,
$A = PHP$, $B = PHQ$, leakage $\ell = \|QHP\|$,
$\ell_{\mathrm{HS}} = \|QHP\|_{\mathrm{HS}}$, $h = \|H\|$,
defect $D(t) = P e^{-itH} P - e^{-itPHP} P$.
Evidence: **[Lean]** `lean4/LinearProjectionCore.lean` (Init-only,
Lean 4.33.0; named theorems axiom-free, see
`docs/external_harvest/AXIOM_AUDIT.tsv`); **[Exact]**
`code/linear_projection_core.py` (710 exact Gaussian-rational checks,
no floats); **[Written]** analytic proof, not mechanized.

**Gram identity [Lean].** The second-order defect coefficient is a
Gram operator:
$$PHQHP \;=\; BB^* \;=\; (QHP)^*(QHP) \;\succeq\; 0,
\qquad PH^2P = (PHP)^2 + PHQHP,$$
with $\|PHQHP\| = \ell^2$ and
$\operatorname{tr}(PHQHP) = \ell_{\mathrm{HS}}^2$ **[Written]** for the
norm/trace readings. In particular
$\ell = 0 \iff PHQHP = 0 \iff QHP = 0 \iff [P,H] = 0$: vanishing
leakage, invariance of $\operatorname{ran} P$, and commutation are one
condition, and the Gram form is what makes the defect sign-definite at
second order, $D(t) = -\tfrac{t^2}{2}PHQHP + R(t)$,
$\|R(t)\| \le \ell^2 h |t|^3/2$ **[Written; coefficient identity
Lean `ph_sq_p`, `phqhp_star_form`]**. The $t^3$ coefficient is
$\tfrac{i}{6}(ABB^* + BB^*A + BCB^*)$ **[Exact]**; its remainder
constant is not sharp in general (ledger LPC-3).

**Sharpness of $\tfrac12$ [Exact + Written].** For $H = X$,
$P = \operatorname{diag}(1,0)$: $A = C = 0$, $B = E_{12}$,
$\ell = \ell_{\mathrm{HS}} = h = 1$, $D(t) = (\cos t - 1)P$,
$\|D(t)\| = 1 - \cos t$, so $\|D(t)\|/(\ell^2t^2/2) \to 1$ as
$t \to 0$: the constant $\tfrac12$ is sharp simultaneously in
operator, trace, and Hilbert–Schmidt norm, and leakage probability
$\sin^2 t$ saturates $p(t) \le \ell^2t^2$ to leading order. Lean
checks only the block entries of this example
(`Mat2.sharp_example`, axiom-free); cosine/sine identities are
analytic, verified by exact alternating-series rational bounds
**[Exact]**, not formalized. Lower bounds are short-time only:
$D(2\pi) = 0$ with $\ell = 1$, so no positive lower bound in
$(\ell, t)$ alone exists at large $t$.

**Repeated projection [Written + Exact].** With $\tau = t/n$,
$$\bigl\|(Pe^{-i\tau H}P)^n - e^{-itPHP}P\bigr\|
\;\le\; \frac{\ell^2 t^2}{2n},$$
by telescoping $X^n - Y^n$ for the contractions
$X = Pe^{-i\tau H}P$, $Y = e^{-i\tau A}P$ with
$\|X - Y\| \le \ell^2\tau^2/2$. Rate and constant are sharp: the
example above gives $1 - \cos(t/n)^n \sim t^2/(2n)$ as $n \to \infty$
(exact alternating-series bounds at $n = 2,3,5,10,40$, $t = 1$
**[Exact]**). No lower bound in $(\ell, t, n)$ alone exists:
$t = n\pi$ with $n$ even gives defect exactly $0$ at $\ell = 1$.

**Scope fence.** Finite-dimensional, fixed $P$, self-adjoint $H$
except stated counterexamples. Does not establish: moving-projector
$P_e(t)$ defect bounds or any transfer of the constants
$\tfrac12$, $\ell^2t^2/(2n)$ to the first-order nonlinear defect
$D_e(t)$ of the main text (ledger LPC-8); unbounded/infinite-dimensional
versions; optimality of the $t^3$ remainder constant; analytic bounds
in Lean (mechanization owed).
