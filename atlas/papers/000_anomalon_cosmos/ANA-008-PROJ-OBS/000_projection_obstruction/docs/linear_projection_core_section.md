<!-- Slice A addendum section for PO-000. Coordinator integration: insert as a
     new section (suggested: after §2 or as Appendix LPC). Do NOT overwrite
     projection_obstruction.md. Companion files:
     lean4/LinearProjectionCore.lean (algebra + descent, Init-only),
     code/linear_projection_core.py (exact Gaussian-rational checker),
     docs/linear_projection_core_section.tex (TeX snippet),
     projection_obstruction_claim_ledger_linear_core_addendum.md (ledger). -->

## LPC. The linear projection core: fixed subspace, leakage, and descent

The body of this paper studies a *nonlinear* product retraction $\Pi$ with a
state-dependent tangent/normal splitting $P_e, Q_e = I - P_e$ and a
first-order normal leakage rate $\nu_e = \|Q_e \dot\rho_e(0)\|_1$. This
section isolates the *linear, fixed-projector* core underneath that geometry:
a fixed orthogonal projection $P$ on a finite-dimensional Hilbert space and a
self-adjoint Hamiltonian $H$. Two warnings govern everything below.

1. **Different defect, different order.** Here the projected-propagator defect
   $D(t) = P e^{-itH} P - e^{-itPHP} P$ is *second order* in $t$, because the
   first-order term $-it\,PHP$ is retained exactly. The paper's correlation
   defect $D_e(t)$ is *first order* ($\nu_e t - 24g^2t^2$), because the
   normal component of the initial velocity is not retained. Constants do
   not transfer between the two defects.
2. **Fixed versus moving projector.** Here $P$ is constant. For $P_e$ moving
   with the state, differentiation of the projector produces additional terms
   (the $D\Pi$ geometry of §3); none of the identities below may be quoted
   for $P_e(t)$ without those terms. What does transfer is the algebra:
   applied to the Liouvillian $L = -i[H,\cdot]$, which is skew-adjoint for
   the Hilbert–Schmidt inner product (so $iL$ is self-adjoint), the block
   decomposition of Theorem LPC-1 is the tangent/normal block decomposition
   of the generator at a fixed product state.

**Setup.** $\mathcal H$ finite-dimensional, $P^* = P = P^2$, $Q = I - P$,
$H^* = H$. Blocks
$$A = PHP,\qquad B = PHQ,\qquad B^* = QHP,\qquad C = QHQ,$$
leakage $\ell = \|QHP\| = \|PHQ\|$ (operator norm),
$\ell_{\mathrm{HS}} = \|QHP\|_{\mathrm{HS}}$, $h = \|H\|$.
**Operator vs HS (do not conflate):** if $B = PHQ$ has singular values
$s_1 \ge s_2 \ge \cdots$, then $\ell^2 = s_1^2$ (largest) while
$\ell_{\mathrm{HS}}^2 = \sum_i s_i^2 = \operatorname{tr}(BB^*)$ (sum);
$\ell_{\mathrm{HS}} \ge \ell$ with equality iff leakage rank $\le 1$.
The Gram operator $BB^* = PHQHP \succeq 0$ has operator norm $\ell^2$ and
trace $\ell_{\mathrm{HS}}^2$. Lean proves only the star-form identity
$PHQHP = (QHP)^*(QHP)$ **[Lean: `phqhp_star_form`]**; positivity and both
norm identities are analytic **[Written]**, with exact diagonal witnesses
**[Exact: `test_norm_distinction`, singular values $1, \tfrac12$]**.
Evidence classes: **[Lean]** = proved in `lean4/LinearProjectionCore.lean`
(Init-only, no `sorry`, no declared axioms; `#print axioms` reports no axioms
for the block/descent theorems and `propext` only for partial dynamics);
**[Exact]** = verified by `code/linear_projection_core.py` in exact Gaussian
rationals (710 checks, no floats, no vacuous checks, no slack constants); **[Written]** = analytic proof below, not
mechanized.

### LPC.1 Blocks, invariance, commutation

**Theorem LPC-1 [Lean + Written].** *With the setup above:*
*(i)* $H = A + B + B^* + C$; *(ii)* $(PHQ)^* = QHP$;
*(iii)* $[P,H] = PHQ - QHP$;
*(iv)* the following are equivalent: $QHP = 0$ ($\operatorname{ran} P$
$H$-invariant); $PHQ = 0$ ($\operatorname{ran} Q$ $H$-invariant);
$[P,H] = 0$.

*Proof.* (i)–(iii) are pure algebra from $P + Q = I$; (iii) in fact needs
neither idempotence nor self-adjointness, only $Q := I - P$ **[Exact]**.
For (iv): $QHP = 0 \iff PHQ = 0$ by taking adjoints (ii), using
$P^* = P$, $H^* = H$. If $[P,H] = 0$ then $PHQ = HPQ = 0$ since $PQ = 0$.
Conversely if $PHQ = 0$ then also $QHP = 0$, so $[P,H] = 0$ by (iii).
Note the subtlety in (iii) $\Rightarrow$ (iv): $PHQ$ and $QHP$ live on
opposite off-diagonal blocks, so $PHQ = QHP$ already forces both to vanish
($PHQ = P(PHQ)Q = P(QHP)Q = 0$); self-adjointness is what identifies the two
invariance conditions with each other. $\square$

**Boundary checks [Lean + Exact].** Both self-adjointness hypotheses are
load-bearing. Without $H^* = H$: $P = \operatorname{diag}(1,0)$,
$H = E_{12}$ has $QHP = 0$ but $PHQ = E_{12} \ne 0$ and $[P,H] = E_{12}$:
$\operatorname{ran} P$ is invariant, $\operatorname{ran} Q$ is not.
Without $P^* = P$: the oblique idempotent $P = \bigl(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\bigr)$
with the same $H = E_{12}$ has $QHP = 0$, $PHQ \ne 0$. Without idempotence
the block reading itself fails ($P = 2\operatorname{diag}(1,0)$, $H = X$:
$PHQ \ne 0$ although $\operatorname{ran} P$ is spanned by an eigenvector of
the compressed problem in no useful sense). *Does not establish:* anything
about unbounded $H$, infinite-dimensional $\mathcal H$, or moving $P_e$.

### LPC.2 The projected-propagator defect: exact second order

**Theorem LPC-2 [Lean for the coefficient identity; Written for analysis].**
*Let $D(t) = P e^{-itH} P - e^{-itPHP} P$. Then*
$$D(t) = -\frac{t^2}{2}\,PHQHP + R(t),\qquad
\|R(t)\| \le \frac{\ell^2(\|A\|+\|C\|+h)\,|t|^3}{6}
\le \frac{\ell^2 h\,|t|^3}{2},$$
*and $PHQHP = BB^* = (QHP)^*(QHP) \succeq 0$ with
$\|PHQHP\| = \ell^2$, $\operatorname{tr}(PHQHP) = \ell_{\mathrm{HS}}^2$.
Consequently*
$$\frac{\ell^2 t^2}{2}\bigl(1 - h|t|\bigr) \;\le\; \|D(t)\|
\;\le\; \min\Bigl(2,\ \frac{\ell^2 t^2}{2}\Bigr),$$
$$\frac{\ell_{\mathrm{HS}}^2 t^2}{2}\bigl(1 - h|t|\bigr) \;\le\; \|D(t)\|_1
\;\le\; \frac{\ell_{\mathrm{HS}}^2 t^2}{2},
\qquad \|D(t)\|_{\mathrm{HS}} \le \frac{\ell\,\ell_{\mathrm{HS}}\, t^2}{2}.$$

*Proof.* The coefficient identity is the algebra
$PH^2P = (PHP)^2 + PHQHP$ **[Lean: `ph_sq_p`]**, i.e. inserting
$I = P + Q$ between the two factors of $H$; the $t^3$ coefficient is
$\frac{i}{6}(ABB^* + BB^*A + BCB^*)$ **[Exact]**, and similarly $t^4$ is
$\frac1{24}$ times the sum of block paths $1\to\cdots\to1$ visiting block 2
**[Exact]**. For the bounds use the exact double-integral representation,
for $\psi \in \operatorname{ran} P$,
$$D(t)\psi = -\int_0^t\!\!\int_0^s
e^{-i(t-s)A}\, B\, e^{-i(s-r)C}\, B^* P e^{-irH}\psi\; dr\, ds,$$
from $e(t) = Pe^{-itH}\psi - e^{-itA}\psi$,
$e' = -iAe - iB\,Qe^{-itH}\psi$, and
$Qe^{-isH}\psi = -i\int_0^s e^{-i(s-r)C}B^*Pe^{-irH}\psi\,dr$.
The upper bound is immediate:
$\|Qe^{-isH}\psi\| \le \ell|s|\,\|\psi\|$ and
$\|D(t)\psi\| \le \int_0^{|t|}\ell\cdot\ell s\,ds\,\|\psi\|$.
For the remainder, telescope the integrand against $BB^*\psi$: the three
errors are bounded by $(t-s)\|A\|\ell^2$, $(s-r)\|C\|\ell^2$, $r h\ell^2$,
summing to $\ell^2 h t$ on the triangle of area $t^2/2$. The same telescoping in trace and HS norm (using
$\|BX\|_1 \le \|B\|_{\mathrm{HS}}\|X\|_{\mathrm{HS}}$,
$\|BX\|_{\mathrm{HS}} \le \|B\|\,\|X\|_{\mathrm{HS}}$, unitary invariance on
each block, and $\|(e^{-i\theta A}-I)B\|_{\mathrm{HS}} \le |\theta|\,\|A\|\ell_{\mathrm{HS}}$
etc.) gives
$\|R(t)\|_1 \le \ell_{\mathrm{HS}}^2(\|A\|+\|C\|+h)|t|^3/6$ and
$\|R(t)\|_{\mathrm{HS}} \le \ell\ell_{\mathrm{HS}}(\|A\|+\|C\|+h)|t|^3/6$,
hence the trace lower bound via
$\|{-\frac{t^2}{2}BB^*}\|_1 = \frac{t^2}{2}\operatorname{tr}(BB^*)$
($BB^* \succeq 0$). No $\ell\ell_{\mathrm{HS}}$ lower bound is claimed:
the HS leading term is $\frac{t^2}{2}\|BB^*\|_{\mathrm{HS}}$, strictly
smaller in general. The cap $\min(2, \cdot)$ is operator-norm-specific
(difference of two contractions); it does not transfer to trace/HS norm.
All bounds in this theorem are **[Written]** analytic; Lean proves the
$t^2$ coefficient identity only, Python checks coefficients through $t^4$
and exact examples. $\square$

**Lower versus upper.** The upper bounds are universal in $t$. The lower
bounds are genuinely short-time: they are vacuous for $h|t| \ge 1$, and no
positive lower bound in terms of $(\ell, t)$ alone exists at large $t$
(periodic return: §LPC.3, $D(2\pi) = 0$ with $\ell = 1$). Vanishing leakage
is equivalent in all readings: $\ell = 0 \iff \ell_{\mathrm{HS}} = 0 \iff
PHQHP = 0 \iff D(t) = 0\ \forall t \iff [P,H] = 0$ (the middle step by
Theorem LPC-2's upper bound and $D(t)/t^2 \to -\frac12 PHQHP$).
$\ell_{\mathrm{HS}}^2 \ge \ell^2$ with equality iff the leakage has rank
$\le 1$; the HS-norm upper bound $\ell\ell_{\mathrm{HS}}t^2/2$ is not
attained by the leading term in general
($\|BB^*\|_{\mathrm{HS}} < \ell\ell_{\mathrm{HS}}$ when $B$ has two distinct
nonzero singular values, e.g. $\operatorname{diag}(1,\tfrac12)$) **[Exact]**.

### LPC.3 Sharpness, leakage probability, repeated projection

**Example LPC-3 [Exact].** $H = X$, $P = \operatorname{diag}(1,0)$:
$A = C = 0$, $B = E_{12}$, $\ell = \ell_{\mathrm{HS}} = h = 1$,
$D(t) = (\cos t - 1)P$, $\|D(t)\| = 1 - \cos t$. Hence
$\|D(t)\|/(\ell^2t^2/2) \to 1$ as $t \to 0$: the constant $\tfrac12$ in
Theorem LPC-2 is sharp, in operator, trace, and HS norm simultaneously.
Leakage probability for $\psi = e_0$ is $\sin^2 t$, saturating
$p(t) \le \ell^2t^2$ to leading order. (Operator, trace, and HS norms of
$D(t)$ coincide here only because $P$ has rank one.) The $t^3$ remainder
bound is *not attained* on $H = \bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$,
$P = \operatorname{diag}(1,0)$: the $t^3$ coefficient is exactly
$\frac{i}{3}E_{11}$ **[Exact]**, while $\ell^2h/2 = h/2 > \tfrac45$
($h = (1+\sqrt5)/2$); the loss is in bounding $\|A\|, \|C\| \le h$
simultaneously (sharper form: $(\|A\|+\|C\|+h)/6$). This example does
**not** prove the global optimal remainder constant is smaller than
$\ell^2h/2$; optimality is **open**.

**Proposition LPC-4 [Written + Exact].** *For unit $\psi \in
\operatorname{ran} P$, leakage probability
$p(t) = \|Qe^{-itH}\psi\|^2$ satisfies*
$$p(t) \le \min(1, \ell^2t^2),\qquad
\bigl|p(t) - t^2\|QHP\psi\|^2\bigr| \le 2\ell^2h|t|^3 + \ell^2h^2t^4,$$
$$\|Qe^{-itH}\psi\| \ge |t|\,\|QHP\psi\| - \min(\ell h, \tfrac12 h^2)\,t^2.$$
*Repeated projection (Zeno): with $n \ge 1$ integer, $\tau = t/n$,*
$$\bigl\|(Pe^{-i\tau H}P)^n - e^{-itPHP}P\bigr\| \le \frac{\ell^2t^2}{2n},$$
*and the rate and constant are sharp (Example LPC-3:
$1 - \cos(t/n)^n \sim t^2/(2n)$ as $n\to\infty$, verified by exact
alternating-series bounds for $n = 2,3,5,10,40$ at $t=1$ **[Exact]**).
No lower bound for repeated projection exists in terms of $(\ell,t,n)$
alone: Example LPC-3 with $t = n\pi$, $n$ even, has defect exactly $0$
with $\ell = 1$.*

*Proof sketch.* $p(t)$ from $\|Qe^{-itH}\psi\| \le \ell|t|$ and the integral
representation with remainder $\le \ell h t^2$ (resp. Taylor remainder
$h^2t^2/2$). Repeated projection: telescope
$X^n - Y^n$, $X = Pe^{-i\tau H}P$, $Y = e^{-i\tau A}P$, both contractions,
$\|X - Y\| \le \ell^2\tau^2/2$ by Theorem LPC-2, so
$\|X^n - Y^n\| \le n\|X-Y\|$. Note $Y^n = e^{-itA}P$ because $P$ commutes
with $A = PHP$. Sharpness is the $n \to \infty$ ratio limit in Example
LPC-3 **[Written]**; Python checks exact finite-$n$ series bounds for
$n = 1,2,3,5,10,40$ at $t=1$, no slack. $\square$

### LPC.4 Tensor products

**Proposition LPC-5 [Written + Exact; not Lean].** *Let $P = P_1 \otimes P_2$
with $P_1, P_2$ both nonzero (needed for the operator-norm formula; see
edge below), $H = H_1\otimes I + I\otimes H_2$ with factor leakages
$\ell_1, \ell_2$. Then*
$$QHP = Q_1H_1P_1\otimes P_2 + P_1\otimes Q_2H_2P_2,\qquad
BB^* = B_1B_1^*\otimes P_2 + P_1\otimes B_2B_2^*,$$
$$\ell^2 = \ell_1^2 + \ell_2^2,\qquad
\ell_{\mathrm{HS}}^2 = \ell_{1,\mathrm{HS}}^2\operatorname{rank}P_2
+ \operatorname{rank}P_1\,\ell_{2,\mathrm{HS}}^2,$$
*and for product $\psi = \psi_1\otimes\psi_2$ with unit
$\psi_i \in \operatorname{ran}P_i$,
$\|QHP\psi\|^2 = \|Q_1H_1\psi_1\|^2 + \|Q_2H_2\psi_2\|^2$
(for general $\psi_i$ the terms carry weights $\|P_{3-i}\psi_{3-i}\|^2$).
Operator leakage adds in quadrature ($\ell^2 = \ell_1^2 + \ell_2^2$,
largest Gram eigenvalue) while HS leakage adds with rank weights
(sum of squared singular values) — the two formulae are not interchangeable.
Edge: if $P_1 = 0$ then $P = 0$ and $\ell = 0$ even if $\ell_2 > 0$, so
quadrature fails without the nonzero hypothesis **[Exact:
`test_tensor_operator_and_edge`]**; the $BB^*$ and HS formulae remain valid.*
For $P = P_1\otimes I$, $H = H_1\otimes H_2$:
$QHP = (Q_1H_1P_1)\otimes H_2$, $\ell = \ell_1\|H_2\|$,
$\ell_{\mathrm{HS}} = \ell_{1,\mathrm{HS}}\|H_2\|_{\mathrm{HS}}$.*

*Proof.* $Q = Q_1\otimes P_2 + P_1\otimes Q_2 + Q_1\otimes Q_2$ and the
$Q_1\otimes Q_2$ block of $H$ against $P$ vanishes for a sum Hamiltonian;
the two summands of $BB^*$ are commuting positive operators on
$\operatorname{ran}P_1\otimes\operatorname{ran}P_2$, so (both factors
nonzero) the top eigenvalue adds: $\ell^2 = \ell_1^2 + \ell_2^2$.
**[Exact]** for the $QHP$/$BB^*$/HS identities and a rank-one quadrature
witness; the general operator-norm formula is **[Written]**, not Lean. *Does not establish:* interacting
$H$ across the cut — then $\ell$ is a property of the full $QHP$ and no
factor formula applies; this is precisely the regime of the main text's
incident-norm bounds. $\square$

### LPC.5 Descent through a quotient map

The projection $P$ is one instance of a quotient/report map
$q : X \to Y$. When does structure on $X$ descend to $Y$? The answer is
always a kernel condition, but *which* kernel condition depends on the
structure — conflating them is the standard error.

**Theorem LPC-6 [Lean + Written].**
*(Sets)* $f : X \to Z$ descends through $q$ (i.e. $f = g\circ q$ for some
$g$) iff $f$ respects the fibres of $q$:
$q(x) = q(x') \Rightarrow f(x) = f(x')$. The descended $g$ is unique on
$\operatorname{im} q$; off $\operatorname{im} q$ it is arbitrary (and if
$Z = \varnothing \ne Y\setminus\operatorname{im}q$ no extension exists).
Constructively, $g$ exists on the quotient $X/{\sim_q}$ with no choice;
passing to $Y$ needs a section of $q$ (data in the Lean statement, choice
in general, explicit in finite cases).
*(Linear)* $q : V \to W$, $f : V \to U$ linear: $f$ descends to a linear
$g$ iff $\ker q \subseteq \ker f$. If $q$ is not surjective, $g$ is unique
on $\operatorname{im} q$ and extensions to $W$ exist (complement/choice)
but are non-unique when $\operatorname{im}q \ne W$, $U \ne 0$.
*(Algebras)* $q, f$ algebra maps, $q$ surjective: $f$ descends to an
algebra map iff $\ker q \subseteq \ker f$ — multiplicativity of $g$ is then
forced. Both hypotheses matter: if $f$ is merely linear, the descended map
need not be multiplicative ($q = \mathrm{id}$ on $\mathbb Q^2$ pointwise,
$f(a,b) = (a+b, 0)$) **[Exact]**.
*(Graded)* $q$ degree-preserving, $f$ homogeneous of degree $d$ respecting
fibres: the descended $g$ is homogeneous of degree $d$ provided every
homogeneous $y$ has a homogeneous preimage of the same degree — automatic
for direct-sum gradings with graded $q$, false for degree-mixing $q$
($X = \{a\}$, $\deg a = 0$; $q(a) = y$, $\deg y = 1$; $f(a) = z$,
$\deg z = 0$: $f$ is homogeneous of degree $0$ and respects fibres, but
$g(y) = z$ has degree $0 \ne 1$) **[Exact]**.
*(Partial dynamics)* $\alpha : X \rightharpoonup X$ descends to
$\beta : Y \rightharpoonup Y$ with $q\circ\alpha = \beta\circ q$ (as partial
maps) iff **both** (i) $\operatorname{dom}\alpha$ is saturated over fibres
of $q$, and (ii) $q\circ\alpha$ respects fibres where defined. The
conditions are independent: $q$ constant on $\{0,1\}$, $\alpha(0) = 0$,
$\alpha(1)$ undefined violates (i) with (ii) vacuous; $q : 0,1\mapsto a$,
$2\mapsto b$, $3\mapsto c$, $\alpha(0) = 2$, $\alpha(1) = 3$ satisfies (i)
and violates (ii) **[Exact]**.
*(Dynamics vs observables)* Total $T : X \to X$ descends to quotient
dynamics $\beta$ with $q\circ T = \beta\circ q$ iff $q\circ T$ respects
fibres — strictly weaker than $T$ respecting fibres ($T$ swapping a fibre:
$q\circ T$ descends, $T$ does not) **[Lean: `dynamics_weaker`]**. Linearly:
$T$ descends iff $T(\ker q) \subseteq \ker q$ (kernel *invariance*), not
$\ker q \subseteq \ker T$ **[Lean: `operator_descends_iff`]**.

**Corollary (the two invariances are the two descents).** For
$q = P : \mathcal H \to \operatorname{ran} P$, $\ker q = \operatorname{ran} Q$:
$H$ descends to the quotient iff $PHQ = 0$; $H$ restricts to
$\operatorname{ran} P$ iff $QHP = 0$. Theorem LPC-1(iv) says self-adjointness
identifies quotient dynamics with restriction — which is why the leakage
$\ell$ is a single number and $D(t)$ is second order. Without
self-adjointness the two descents are independent (boundary checks, §LPC.1).

### LPC.6 Joint reports and shortest separating families (Aleph IR interface)

For a family of reports $q_1,\dots,q_k$, $f$ descends through the joint
report $q = (q_1,\dots,q_k)$ iff $f$ respects the intersection of the fibre
relations; linearly, iff $\bigcap_i \ker q_i \subseteq \ker f$
**[Lean: `joint_descends_iff` for $k=2$]**. Descending through the joint
report is strictly weaker than through any single factor
($\mathrm{snd}$ descends through $(\mathrm{fst},\mathrm{snd})$, not through
$\mathrm{fst}$) **[Lean: `joint_strictly_weaker`]**. This is the set/linear
form of the Aleph IR joint law: the joint report
$\mathrm{Joint}\,\pi\,\mathrm{need} = (\pi, \mathrm{need})$ is the least
report through which both $\pi$ and $\mathrm{need}$ descend
(ANA-666 `joint_eq_iff`, `joint_least`; cited, not reproved here — see
ledger fence). A *separating family* for a set of pairs that must be
distinguished is a subfamily whose joint fibres separate every required
pair; a shortest such family is a set-cover optimum and greedy-by-coverage
does not find it: reports $A = \{1,2,3,4\}$, $B = \{1,2,5\}$,
$C = \{3,4,6\}$ covering $\{1,\dots,6\}$ — greedy takes $A$ then needs both
$B, C$ (3 reports), while $\{B, C\}$ covers (2) **[Exact]**. Exact shortest
families are finite search (subsets/BFS); no polynomial greedy guarantee is
claimed. In projection language: refining $P$ to a joint report
$(P_1, P_2)$ can only decrease leakage fibres, and the minimal refinement
that kills a given obstruction is a combinatorial, not analytic, question.

**Scope fence.** Everything in §LPC is finite-dimensional, fixed-$P$,
self-adjoint (except stated counterexamples). It does not establish:
infinite-dimensional or unbounded-generator versions; moving-projector
($P_e(t)$) defect bounds; optimality of the $t^3$ remainder constant;
polynomial-time shortest separating families; or any transfer of constants
to the nonlinear product-retraction defect $D_e(t)$ of the main text.
