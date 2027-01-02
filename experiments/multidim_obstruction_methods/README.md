# Multidimensional Obstruction Methods — Research Walk 001

**Status:** methods record, not a paper. **Date:** 2027-01-01.
**Source material:** Gemini Research Walk 001 (multidimensional quadratic
rigidity for ANA-301), audited by Arlo the same day.
**Landed results:** ANA-301 §3.3 with claims CAW-17–CAW-22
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
(dimension, domain, admissible class), not of the hierarchy alone:
depth 2 for harmonic and for polynomial potentials in every dimension,
depth 2 globally but **not** locally in 2D (explicit counterexample
$V_{G1}$), reported depth 3 locally in 2D, unknown in general for
$d\ge3$.

## Operads (reusable methods)

### OP-1 · Elliptic-Isotropy-Mode Cascade (EIMC)

Four composable stages for obstruction hierarchies whose second
invariant is indefinite:

1. **Leading elliptic filter.** Vanishing of the leading obstruction
   on an open set gives a constant-coefficient elliptic equation
   ($LV=0$), upgrading $C^k$ to real-analytic and turning formal
   power-series vanishing into actual short-time vanishing.
2. **Bilinear polarization and signature bound.** Write the next
   invariant as $\mathbf u^\dagger M\mathbf u=0$ for a finite jet vector
   $\mathbf u$ and a Hermitian form $M$ of signature $(p,q)$.
   Holomorphic (or algebraic) polarization gives
   $\mathbf u(w)^\dagger M\mathbf u(z)=0$, so the span of $\mathbf u$ is
   totally isotropic of dimension $\le\min(p,q)$ — an infinite-dimensional
   kernel collapses to finite-parameter ODE families.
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
$504\,m^2\mathcal O_4=\mathbf u^\dagger M_5\mathbf u$ was checked at a
generic point for a random rational biharmonic polynomial.
*Unverified:* completeness of the 2D family enumeration and all of
stage 3 (the $\mathcal O_6$ computation). See CAW-22.

### OP-2 · Ball-integration positivity

When a reduced obstruction is pointwise indefinite, integrate it over
a ball for a homogeneous top-degree part: divergence identities turn
the indefinite contraction into a boundary term, and Euler homogeneity
prices it against a positive bulk term. In Walk 001 this gives
$\int_{B_1}P_{ij}Q_{ij}=\frac{(N-3)(N-2)(2N+d-4)}2\int_{B_1}Q^2\ge0$
and proves polynomial rigidity in every dimension despite pointwise
indefiniteness. *Checked* on quartic instances in $d=2$
(`verify_multidim_obstruction.py`, check 8).

### OP-3 · Two-route coefficient discipline

Derive every obstruction coefficient by two structurally different
routes (here: Hamilton–Jacobi/Van Vleck vs. variational flow) and
require exact rational agreement, including recovery of all previously
known lower-dimensional coefficients ($23/4032$ at $d=1$) as a hard
gate. A route disagreement invalidates the computation, not the gate.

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

## Candidate invariant (proposal, not a result)

For an admissible class $\mathcal V$ of potentials, define the
**closure depth**
$\nu(d,\mathcal V)=\inf\{n : K_n^{(d)}\cap\mathcal V=\mathcal Q_d\cap\mathcal V\}$,
$\nu=\infty$ if no finite stage suffices, where
$K_n^{(d)}=\bigcap_{j\le n}\ker\mathcal O_{2j}^{(d)}$.
Walk 001 values: $\nu(1,C^4)=2$; $\nu(d,\text{harmonic})=2$;
$\nu(d,\text{polynomial})=2$; $\nu(2,C^4(\mathbb R^2))=2$;
$\nu(2,C^4_{\mathrm{loc}})=3$ (reported); $\nu(d\ge3,C^4_{\mathrm{loc}})$
unknown. This is a bookkeeping proposal for obstruction-exhaustion
questions in the Omega Engine / Projection Obstruction programme; it
is not a theorem and appears in no claim ledger.

## Audit record (2027-01-01, Arlo)

| Item | Result |
| --- | --- |
| Gemini's supplied SymPy script | Run verbatim: all assertions pass |
| $\mathcal O_4$ values, test potentials B–F | Independently recomputed from the invariant formula: match |
| G1 counterexample ($\mathcal O_2=\mathcal O_4=0$, $D^3V\ne0$) | Symbolically verified |
| G2 indefiniteness formula | Symbolically verified; Lean-proved with sign witnesses |
| Harmonic reduction $4032m^2\mathcal O_4=6|D^3V|^2$ | Verified on 4 potentials, $d=2,3$ |
| $M_5$ congruence + Goursat identity | Congruence exact; identity checked at a generic point, random biharmonic polynomial |
| Ball-integration identity | Verified on two biharmonic quartics ($N=4$, $d=2$) |
| Lean mechanization | `MultidimObstruction.lean` builds (Lean 4.35.0 core, `lake build`, 3 jobs); axioms $\subseteq\{propext, Classical.choice, Quot.sound\}$; no `sorryAx` |
| 2D classification completeness; $\mathcal O_6$ elimination; Family-1 $\mathcal O_4=0$ | **Not verified** — registered as Reported (CAW-22 / TFQM-92) |
| $d\ge3$ local rigidity; entire non-polynomial rigidity $d\ge3$ | **Open** |

## Next research question

For $d=3$: derive the complete $O(3)$-invariant tensor formula for
$\mathcal O_6$ on $\ker(\Delta^2)$ and determine whether any genuinely
three-dimensional (non-cylindrical) local biharmonic potential
satisfies $\mathcal O_2=\mathcal O_4=0$ — and if so, whether
$\mathcal O_6$ eliminates it or a non-quadratic 3D counterexample
survives to all orders. (From Walk 001, §11; unanswered.)
