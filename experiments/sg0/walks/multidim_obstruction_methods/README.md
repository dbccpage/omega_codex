# Multidimensional Obstruction Methods — Research Walk 001

**Status:** methods record, not a paper. **Date:** 2027-01-01.
**Source material:** Gemini Research Walk 001 (multidimensional quadratic
rigidity for ANA-301), audited by Arlo the same day.
**Landed results:** ANA-301 §3.3 with claims CAW-17–CAW-23
(`atlas/ANA-301-QM-FROM-CLASSICAL-ACTION/`), registered in TFQM as
TFQM-91/TFQM-92 (`atlas/ANA-300-TFQM/`, §6.2).
**ANA-200 applicability:** reviewed — ANA-200 (SR/GR) contains no
classical-action-wave, transported-amplitude or Fisher content; its
obstruction material is Regge/Lorentzian and belongs to a different
invariant family. No ANA-200 change was made, and none should be forced:
the shared content is methodological (obstruction hierarchies have
class-relative closure depth), which is recorded here rather than in
that paper.

## What the walk found (one paragraph)

The one-dimensional classification of ANA-301 closes at obstruction
depth 2: $\mathcal O_2\propto V^{(4)}$, then $\mathcal O_4\propto (V''')^2\ge0$.
In dimension $d\ge2$ the first obstruction is $\Delta^2V/(40m)$, whose
kernel is infinite-dimensional, and the reduced second obstruction
$24\langle D^2V,D^2\Delta V\rangle+6|D^3V|^2+17|\nabla\Delta V|^2$
is indefinite. Closure depth is therefore a property of
(dimension, domain, admissible class, obstruction family) — see the
corrected invariant $\nu(d,U,\mathcal V;\mathcal O)$ below — not of the
hierarchy alone: depth 2 for harmonic potentials in dimension $d\ge2$
and for polynomial potentials in every dimension, depth 1 for harmonic
potentials in dimension 1, depth 2 globally but **not** locally in 2D
(explicit counterexample $V_{G1}$), reported depth 3 locally in 2D,
unknown in general for $d\ge3$.

## Operads (reusable methods)

### OP-1 · Elliptic-Isotropy-Mode Cascade (EIMC)

Four composable stages for obstruction hierarchies whose second
invariant is indefinite:

1. **Leading elliptic filter.** Vanishing of the leading obstruction
   identically on an open set gives a constant-coefficient elliptic
   equation ($LV=0$). This stage has four separate steps, each with its
   own justification status, and the cascade does **not** silently
   discharge them: (i) *potential analyticity* — elliptic regularity
   upgrades $V$ to real-analytic under the stated hypotheses;
   (ii) *observable analyticity* — analyticity of the normalized
   obstruction observable $F(t)$ at the short-time origin $t=0$ is a
   separate claim: the transported amplitude has singular short-time
   normalization, and it does not follow from (i) alone;
   (iii) *all-order coefficient vanishing* — the hierarchy supplies
   $F^{(n)}(0)=0$ only for the orders actually computed;
   (iv) *actual exactness* — $F(t)\equiv0$ follows from (ii) and (iii)
   together, for all orders. Vanishing of finitely many coefficients
   does not imply exact vanishing.
2. **Bilinear polarization and signature bound.** Write the next
   invariant as $\mathbf u^\dagger M\mathbf u=0$ for a finite jet vector
   $\mathbf u$ and a Hermitian form $M$ of signature $(p,q)$.
   Polarization gives $\mathbf u(w)^\dagger M\mathbf u(z)=0$ — and
   hence a totally isotropic span of dimension $\le\min(p,q)$ — **only
   under explicitly stated sufficient hypotheses**: in Walk 001 the
   holomorphic (Goursat) setting, where $\mathbf u$ is a holomorphic
   jet vector and the identity theorem applies. For arbitrary
   algebraic or real-analytic maps the conclusion is false (antibody
   A6 below). Under those hypotheses an infinite-dimensional kernel
   collapses to finite-parameter ODE families.
3. **Character-independence splitting.** Evaluate the next invariant
   on the surviving families and decompose into distinct
   radial/angular characters ($r^{\alpha_j}e^{in_j\theta}$); each
   character must vanish separately, closing the families by exact
   resultant/rational checks.
4. **Global singularity filter (optional).** If every nontrivial member
   of a surviving family is singular somewhere in the global domain,
   the family dies at stage 2 without stage 3.

*Verified components (2027-01-01):* stage 2's matrix $M_5$ has exact
congruence $PDP^\top=M_5$, signature $(3,2)$; the identity
$504\,m^2\mathcal O_4=\mathbf u^\dagger M_5\mathbf u$ was checked at
one fixed rational evaluation point, $(3/2,-5/3)$, for a random
rational biharmonic polynomial (an exact check at that point, not a
proof of the identity). The 2D family enumeration was independently
re-derived in the PR #2022 review (Derivation II) with all parameter
identifications cross-checked exactly, and the counterexample
$V_{G1}$ was verified to lie in Family B ($A=6$, $B=-\sqrt6$).
*Unverified:* all of stage 3 (the $\mathcal O_6$ computation). See
CAW-22A/CAW-22B.

### OP-2 · Ball-integration positivity

When a reduced obstruction is pointwise indefinite, integrate it over
a ball for a homogeneous top-degree part: divergence identities turn
the indefinite contraction into a boundary term, and Euler homogeneity
prices it against a positive bulk term. In Walk 001 this gives
$\int_{B_1}P_{ij}Q_{ij}=\frac{(N-3)(N-2)(2N+d-4)}2\int_{B_1}Q^2\ge0$
and proves polynomial rigidity in every dimension despite pointwise
indefiniteness. *Checked* on quartic instances in $d=2$
(`verify_multidim_obstruction.py`, check 8). **Preconditions
(load-bearing):** the potential's top-degree part is homogeneous of
degree $N\ge3$ and biharmonic, $Q=\Delta P$, and the divergence /
boundary identities hold on the ball. This is a restricted-class
certificate (indefinite local obstruction → restricted class →
positive integrated certificate → rigidity), not a generic assertion
that integrating indefinite obstructions produces positivity.

### OP-4 · DIFFERENTIAL_EXHAUSTION (PR #2022 review, Derivation I)

Iterate a differential recurrence on an obstruction combination until
the mixed indefinite terms are priced out by degree. With
$T_r=\langle D^rV,D^r\Delta V\rangle$, $U_r=|D^rV|^2$,
$W_r=|D^r\Delta V|^2$ and $R=4032\,m^2\mathcal O_4$ on
$\Delta^2V=0$: $\Delta T_r=W_r+2T_{r+1}$,
$\Delta U_r=2T_r+2U_{r+1}$, $\Delta W_r=2W_{r+1}$, hence
$\Delta^kR/2^k=(24+6k)T_{k+2}+6U_{k+3}+(17+12k+3\binom{k}{2})W_{k+1}$.
At the terminal index ($k=N-3$ for polynomial $V$ of degree $N$; any
$k+1>\deg\Delta V$ in general) the $T$- and $W$-terms die by degree
and a sum of squares remains. This replaces the ball-integration
machinery of OP-2 with pure algebra, and it is the form mechanized in
`lean4/MultidimRigidity.lean`: the coefficient-level product rule for
$\Phi=\Delta$ on convolutions is proved once, and the recurrence and
three rigidity theorems follow. *Verified:* symbolically in
$d=1$–$4$ (checker group 10) and in Lean under formal coefficient
hypotheses (CAW-20/21/23).

### OP-5 · FINITE_PARAMETER_DESCENT (PR #2022 review, Derivation II)

When an obstruction kernel is infinite-dimensional, do not enumerate
its members: find a finite jet presentation whose isotropy condition
forces every remaining jet coordinate to be a linear combination of a
few free ones, collapsing the search space to a finite-parameter
differential equation. In Walk 001 this is the $M_5$ span bound
($\dim_{\mathbb C}\operatorname{span}\{\mathbf u(z)\}\le2$)
forcing $f''=(az+b)f'''$ and its two-branch algebraic reduction.
This is stage 2 of EIMC (OP-1) stated as a standalone reusable move.

### OP-6 · SIGNATURE_CAPACITY (PR #2022 review)

Bound the admissible degrees of freedom of a solution space by the
signature of the obstruction form: a Hermitian form of signature
$(p,q)$ admits totally isotropic subspaces of dimension at most
$\min(p,q)$, and holomorphic polarization promotes a pointwise
vanishing $\mathbf u^\dagger M\mathbf u\equiv0$ to the bilinear
identity $\mathbf u(w)^\dagger M\mathbf u(z)\equiv0$. The capacity
bound is what makes OP-5 finite. (The polarization step carries the
holomorphic-hypotheses fence of OP-1 stage 2; see antibody A6.)

### OP-7 · CLOSURE_DEPTH (PR #2022 review)

Measure an obstruction hierarchy by the number of stages that suffice
for a specified admissible class — the invariant
$\nu(d,U,\mathcal V;\mathcal O)$ proposed below. The content of Walk
001 in these terms: depth is a property of (dimension, domain, class,
obstruction family), and a repair chosen at a fixed depth is
class-relative. Pairs with OP-4: exhaustion is the mechanism, closure
depth is the measure.

### OP-3 · Two-route coefficient discipline

Derive every obstruction coefficient by two structurally different
routes (here: Hamilton–Jacobi/Van Vleck vs. variational flow) and
require exact rational agreement, including recovery of all previously
known lower-dimensional coefficients ($23/4032$ at $d=1$) as a hard
gate. A route disagreement invalidates the computation, not the gate.
**Scope of the check:** the checker evaluates *supplied* contraction
expressions and verifies their rational arithmetic and mutual
agreement ($c_{\mathrm{HJ}}=c_{\mathrm{Newton}}$). It does not
independently establish that either supplied expression contains
every term of the original analytic expansion — completeness of the
tensor-contraction basis is a separate derivation obligation, and the
analytic remainder estimates are a written-proof obligation. Both
routes could share an omitted contraction or an incorrect
normalization.

## Antibodies (failure modes, with instances)

- **A1 · Kernel-dimension trap.** In $d=1$, $\ker(d^4/dx^4)$ is
  finite-dimensional, so killing $\mathcal O_2$ leaves one scalar
  $V'''$. In $d\ge2$, $\ker(\Delta^2)$ is infinite-dimensional;
  $\mathcal O_2=0$ never reduces the problem to polynomials.
- **A2 · False positivity transfer.** In $d=1$, $V^{(4)}=0$ kills the
  mixed term and leaves a square. In $d\ge2$, $\Delta^2V=0$ does not
  kill $\langle D^2V,D^2\Delta V\rangle$; the reduced $\mathcal O_4$ is
  indefinite (witness G2: sign changes across $x^2+y^2=1$).
- **A3 · Fixed-endpoint neglect.** Evaluating $\Delta_xa/a$ at $x=y$
  instead of the moving central ray $x=X(t,y,0)$ drops the shift
  $-\frac1{120}\nabla V\cdot\nabla(\Delta^2V)$ and gives $+1/420$
  instead of $-1/168$ for that contraction.
- **A4 · Symmetry-ray blindness.** Testing only at $y=0$ or along one
  ray produces false positives: odd derivatives vanish at symmetric
  sources, and the reported Family 2 has
  $\mathcal O_2=\mathcal O_4=\mathcal O_6=0$ along an entire axis while
  failing off it. Open-set (at least open-arc) quantification is
  load-bearing.
- **A5 · Polynomial-to-entire leakage.** Positivity of the integrated
  obstruction on homogeneous polynomials proves *polynomial* rigidity,
  not entire rigidity in $d\ge3$: the cross-degree block $Q_N$ of the
  Almansi coupling has $\det Q_N<0$, so infinite series can in
  principle couple degrees. Do not promote CAW-20 past polynomials.
- **A6 · False polarization.** From $u(t)^\dagger Mu(t)=0$ for all $t$
  it does **not** follow that $u(s)^\dagger Mu(t)=0$ for $s\ne t$, for
  arbitrary algebraic or real-analytic $u$. Exact counterexample
  (verified in `verify_multidim_obstruction.py`, check 9):
  $M=\operatorname{diag}(1,1,-1)$,
  $u(t)=(1-t^2,\,2t,\,1+t^2)$ gives $u(t)^TMu(t)\equiv0$ identically
  but $u(s)^TMu(t)=-2(s-t)^2$, generally nonzero; likewise
  $u(t)=(\cos t,\sin t,1)$ gives $u(s)^TMu(t)=\cos(s-t)-1$.
  Polarization to a totally isotropic span is valid only under
  explicitly stated sufficient hypotheses (in Walk 001: the
  holomorphic Goursat setting, via the identity theorem). Do not
  infer cross-witness vanishing from diagonal vanishing without them.

- **A7 · SPATIAL_TIME_ORDER_DISTINCTION** (PR #2022 review).
  Differentiating $\mathcal O_4$ spatially does not produce
  $\mathcal O_6$: the sixth-order obstruction is the $t^6$ coefficient
  of the time expansion, not a spatial derivative of the $t^4$
  coefficient. Any $\mathcal O_6$ derivation must come from the flow
  or Hamilton–Jacobi expansion at order six, independently.
- **A8 · DOMAIN_DEPENDENT_CLOSURE** (PR #2022 review). Local solutions
  of an obstruction system may be excluded globally by singularities:
  both non-quadratic 2D families are singular at the centre of their
  local coordinate, which is exactly what promotes the local
  classification to global $C^4(\mathbb R^2)$ rigidity. Conversely, a
  local counterexample (G1 on the punctured plane) says nothing about
  the entire class. Track the domain as part of the claim.
- **A9 · FINITE_INSTANCE_NOT_GENERAL_PROOF** (PR #2022 review).
  Verified polynomial examples and finite checks do not establish an
  arbitrary-dimensional or arbitrary-degree theorem: the ball identity
  on two quartics (checker group 8) is evidence for, not a proof of,
  CAW-20 — the proof is the written argument (now also the Lean
  recurrence under formal hypotheses). Keep written proofs, executable
  checks, and Lean proofs as three distinct evidence kinds. (These
  three antibodies were numbered A6/A7/A8 in the review pass's own
  record; they are A7/A8/A9 here because the corrective pass had
  already assigned A6 to false polarization.)

## Candidate invariant (proposal, not a result)

Closure depth is relative to dimension, domain, admissible class and
obstruction family — the domain dependence is the central discovery
of Walk 001, so the domain is an explicit argument. For a connected
open domain $U\subseteq\mathbb R^d$, an admissible class
$\mathcal V$ of potentials on $U$ sharing common regularity
requirements (here $C^4$, resp. $C^5$ where the two-term expansion is
used off the biharmonic class), and an obstruction family
$\mathcal O=(\mathcal O_{2j}^{(d)})_{j\ge1}$, define the **minimal
closure depth**

$$
\nu(d,U,\mathcal V;\mathcal O)
=\inf\Big\{\,n\ge1:\;
\mathcal V\cap\bigcap_{j=1}^{n}\ker\mathcal O_{2j}
=\mathcal V\cap\mathcal Q_d(U)\Big\},
$$

where $\ker\mathcal O_{2j}=\{V:\mathcal O_{2j}[V]\equiv0\text{ on }U\}$
— identically vanishing as a function on the open domain, not
vanishing at a point or along a ray (antibody A4) — and
$\mathcal Q_d(U)$ is the space of polynomials of degree $\le2$ on $U$.
Indexing begins at $n=1$; $\nu=\infty$ if no finite stage suffices.
Distinguish the **minimal** closure depth from a **sufficient**
closure depth (any $n$ at which the equality is known to hold, not
necessarily the least). Finite closure depth is not finite
computational cost: a single obstruction equation can have an
infinite-dimensional kernel. The case $\nu=\infty$ also conflates
two different situations, worth distinguishing in any use of the
proposal (GREEN review of PR #2022, §3): (a) closure requiring
infinitely many stages, $\bigcap_{n\ge1}K_n=\mathcal Q$, where the
full obstruction family does characterize the target but no finite
stage suffices; and (b) failure of the family itself,
$\bigcap_{n\ge1}K_n\supsetneq\mathcal Q$, where no number of stages
— finite or infinite — characterizes the target. This is the
obstruction-Zeno distinction: an unending hierarchy does not by
itself establish that the obstruction family is sufficient.

Walk 001 values (minimal depths under this definition, family
$\mathcal O$ = the ANA-301 hierarchy): $\nu(1,U,C^4)=2$;
$\nu(1,U,\text{harmonic})=1$ — in dimension 1, $\Delta V=V''=0$
already forces $V$ affine, hence in $\mathcal Q_1$ before any
obstruction is imposed (an earlier draft of this document reported
$\nu(d,\text{harmonic})=2$ for every $d$; that is false at $d=1$);
$\nu(d,U,\text{harmonic})=2$ for $d\ge2$;
$\nu(d,\mathbb R^d,\text{polynomial})=2$;
$\nu(2,\mathbb R^2,C^4)=2$; $\nu(2,U\subsetneq\mathbb R^2,C^4)=3$
(reported, via CAW-22B); $\nu(d\ge3,U,C^4_{\mathrm{loc}})$ unknown.
This is a bookkeeping proposal for obstruction-exhaustion questions
in the Omega Engine / Projection Obstruction programme; it is not a
theorem and appears in no claim ledger.

## Audit record (2027-01-01, Arlo)

| Item | Result |
| --- | --- |
| Gemini's supplied SymPy script | Run verbatim: all assertions pass |
| $\mathcal O_4$ values, test potentials B–F | Independently recomputed from the invariant formula: match |
| G1 counterexample ($\mathcal O_2=\mathcal O_4=0$, $D^3V\ne0$) | Symbolically verified |
| G2 indefiniteness formula | Symbolically verified; Lean-proved with sign witnesses |
| Harmonic reduction $4032m^2\mathcal O_4=6|D^3V|^2$ | Verified on 4 potentials, $d=2,3$ |
| $M_5$ congruence + Goursat identity | Congruence exact; identity checked at one fixed rational evaluation point $(3/2,-5/3)$, random biharmonic polynomial |
| Ball-integration identity | Verified on two biharmonic quartics ($N=4$, $d=2$) |
| Lean mechanization | `MultidimObstruction.lean` builds (Lean 4.35.0 core, `lake build`, 3 jobs at this record); axioms $\subseteq\{propext, Classical.choice, Quot.sound\}$; no `sorryAx` |
| 2D classification completeness | At this record **not verified** — registered as Reported; upgraded after the evening review pass below (two independent written derivations, CAW-22A) |
| $\mathcal O_6$ elimination; Family-1 $\mathcal O_4=0$ at order six | **Not verified** — registered as Reported (CAW-22B / TFQM-92) |
| $d\ge3$ local rigidity; entire non-polynomial rigidity $d\ge3$ | **Open** |

## Corrective pass (2027-01-01, AMBER review of PR #2022)

The review sustained the mathematics and required evidence
corrections, applied the same day: the closure-depth invariant now
carries (dimension, domain, class, obstruction family) explicitly,
with minimal vs sufficient depth distinguished and the false
$\nu(d,\text{harmonic})=2$ at $d=1$ corrected to $1$; EIMC stage 1's
analyticity chain is split into its four separately-justified steps;
EIMC stage 2's polarization is fenced to its holomorphic hypotheses
and antibody A6 (false polarization, exact counterexample) is
registered; the coefficient checker's scope (supplied expressions,
agreement only — not completeness of the contraction basis) is
stated in OP-3 and in both claim ledgers; $K_n$ is defined by
identically-vanishing-on-$U$; CAW-22 is split into CAW-22A/22B/22C.
The polarization counterexample and the $d=1$ harmonic correction
were verified in exact arithmetic during the pass
(`verify_multidim_obstruction.py`, check 9).

## Audit record (2027-01-01 evening, PR #2022 review pass)

| Item | Result |
| --- | --- |
| Derivation I recurrence $\Delta^kR/2^k$ closed form | Symbolically verified in $d=1,2,3,4$, $k=0..3$, random biharmonic polynomials of degree $\le6$; rigidity step at $k=N-3$ verified (checker group 10) |
| Derivation I mechanization | `MultidimRigidity.lean`: coefficient product rule ($\Phi$ of a convolution), recurrence step, and `polynomial_rigidity`, `harmonic_rigidity`, `laplacian_polynomial_rigidity` under formal coefficient hypotheses; builds in the same package (4 jobs total), axioms $\subseteq\{propext, Classical.choice, Quot.sound\}$, no `sorryAx`. The analytic-to-formal bridge (polynomial identity theorem) is **not** mechanized — recorded in CAW-20 |
| Derivation II classification | Independently reconstructed by the reviewer; both families and all parameter maps agree with Walk 001 exactly (checker group 11) |
| $V_{G1}\in$ Family B | Verified symbolically: numerator $3z^4+3\bar z^4-\frac{\sqrt6}{2}(z^3\bar z+z\bar z^3)$, $A=6$, $B=-\sqrt6$, $|B|^2=|A|^2/6$ |
| Global 2D rigidity | Argument supplied explicitly in ANA-301 §3.3 (singularity filter, OP-1 stage 4); inherits CAW-22A's evidence level |
| $\mathcal O_6$ elimination (Derivation III) | **Not done** — the reduced question $\ker\mathcal O_6\cap(\text{Family A}\cup\text{Family B})\stackrel?={}\mathcal Q_2$ is open; if settled, $\nu(2,U,C^\infty_{\mathrm{loc}};\mathcal O)=3$ |
| 3D lift (Derivation IV) | **Not started** — genuinely three-dimensional (non-cylindrical) solutions are the open case; see the next research question |
| Canonical-owner check | `fm/lean/Math/Analysis/ClassicalActionWave.lean` covers branch-sum residual additivity (TFQM provenance), disjoint from the obstruction material; the ANA-301 `lean4/` package remains the owner, cross-referenced. No duplicate definitions created |
| Regularity correction | §3.3 standing hypothesis corrected $C^4\to C^5$ for the unrestricted $\mathcal O_4$ formula (fifth derivatives enter through $\nabla\Delta^2V$); $C^4$ retained where $\Delta^2V\equiv0$ or only $\mathcal O_2$ is used |
| CI note | The PR #2022 CI failure (missing Rust workspace manifest, two missing OpenRouter TypeScript imports) is in code this work does not touch; kept separate per the review |

## Next research question

For $d=3$: derive the complete $O(3)$-invariant tensor formula for
$\mathcal O_6$ on $\ker(\Delta^2)$ and determine whether any genuinely
three-dimensional (non-cylindrical) local biharmonic potential
satisfies $\mathcal O_2=\mathcal O_4=0$ — and if so, whether
$\mathcal O_6$ eliminates it or a non-quadratic 3D counterexample
survives to all orders. (From Walk 001, §11; unanswered.)
