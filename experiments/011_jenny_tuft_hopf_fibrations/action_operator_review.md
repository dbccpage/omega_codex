# Action, operator and field-equation audit: pages 66–75

All ten pages were read as text and checked against rendered page images. The companion `action_operator_claims.json` contains 62 provisional assessments and maps all 451 substantive extracted fragments in this range; 21 header, footer and printed-line-counter fragments are classified separately. Mapping is not proof of atomic completeness. Later sections cited by these pages still require independent review. Pages 56–65 retain preliminary notes in `action_section_pending_review.md`.

## What survives and what does not

The ordinary component formula for gauge curvature, its naturality under pullback, elementary Fourier orthogonality and the separate spatial Schur lemma survive with stated hypotheses. They do not establish the proposed particle assignments, mass operator or gravitational dynamics. The three advertised routes to a uniquely forced Beltrami action fail at distinct steps: the torsion contraction is not exhaustive on frame-valued tensors; the operator conditions allow a scalar zeroth-order addition; and the norm action has a zeroth-order Hessian.

## A competing positive torsion action

For this argument take the internal frame representation to be the tangent representation, as in ordinary frame-valued torsion. Let (E=TS^3) with its round metric and orientation, and let (T\in\Omega^2(S^3;E)). Applying Hodge star only to the form index gives (K=\star T\in\Omega^1(S^3;E)=\operatorname{End}(TS^3)). This tensor interpretation is a written bridge, not a formal theorem in the new Lean module.

Define, pointwise,

\[
q_0(K)=\operatorname{tr}(K^*K),\qquad
q_1(K)=\operatorname{tr}(K^*K)+(\operatorname{tr}K)^2.
\]

Both are positive definite quadratic expressions. Under an orthonormal frame change, (K\mapsto QKQ^T); cyclicity of trace and (Q^TQ=I) preserve both expressions. The Lean module checks positivity, the degree-two homogeneity and parallelogram identities for (q_1), conjugation invariance, and nonproportionality on actual real (3\times3) matrices. It uses Mathlib's matrix, adjoint, trace and positivity implementations.

Integrating either expression against the round volume form defines an invariant functional on smooth frame-valued torsion fields. The added trace term uses no derivative beyond those already present in (T). It is invariant under orientation-preserving round isometries because the metric, Hodge identification and trace are natural under their tangent action. No preferred vector field appears in either functional.

To distinguish the integrated functionals, use two test sections. First take (K=I), for which (q_0=3) and (q_1=12). Next take (K=P), the orthogonal rank-one projection onto a smooth unit Hopf vector field; then (q_0=1) and (q_1=2). Such a vector field exists globally on round (S^3); it is used only to choose a test section. Both densities are constant, so integration multiplies them by the same positive volume. Proportionality would require the same constant to equal both 4 and 2. The corresponding torsion tensors are obtained by the inverse Hodge identification.

This is a written global counterexample when the theorem ranges over smooth frame-valued torsion fields. For metric-compatible connections with variable connection and fixed metric, realizing a prescribed torsion requires the usual contorsion correspondence; that correspondence has not been formalized here. If the author instead intends one fixed torsion induced by a particular contact datum, the admissible domain and permitted variations must be specified. Comparing functionals on a single fixed tensor does not prove uniqueness as a quadratic functional on all torsion forms.

The proof's first step assumes a product of a spatial operator and a separate internal pairing. That restriction excludes the trace contraction without deriving the exclusion. Independent rotations of the internal and spatial factors would be stronger than simultaneous frame rotation and could support a narrower classification. Importing that stronger symmetry, or another restrictive tensor domain, is the price of this possible repair.

## Operator uniqueness and the Hessian

Even granting the intended self-adjoint coexact realization of (B=\star d), every (B+bI), with real (b), has the same principal symbol and is equivariant under the same isometries. Adding a bounded real scalar preserves self-adjointness on the same domain. It also preserves the intended transverse-symbol ellipticity. A classification of principal symbols therefore cannot exclude this term.

On unit round (S^3), curl has eigenfields with eigenvalues (+2) and (-2). Thus (B+I=cB) would require (3=2c) and (-1=-2c), which are incompatible. The sphere-spectrum input is [Bär, Theorem 5.2](https://arxiv.org/pdf/1702.02044); it is not proved by the new matrix module. A repair must exclude lower-order additions and fix the scale through an additional condition.

With the stated identification (A=\star T) and a fixed metric, the norm action is simply (S(A)=c\langle A,A\rangle_{L^2}). Its second variation is

\[
D^2S(A)[U,V]=2c\langle U,V\rangle_{L^2},
\]

so its Hessian is (2cI). The helicity functional \(\tfrac12\int A\wedge dA\) instead has Hessian curl, with the usual closed-manifold conventions. Substituting that functional changes the action and sacrifices positivity on the full coexact sector. It cannot be presented as the Hessian of the original norm by the derivative-free Hodge identification alone.

The kinematic route fails separately: horizontal vectors satisfy \(\alpha(X)=0\), whereas the Reeb vector satisfies \(\alpha(R)=1\). Its vertical Beltrami eigenflow is therefore not horizontal parallel transport. Earlier loose terminology has not been treated as decisive evidence; page 69 explicitly uses the Reeb identity to make this identification.

## Interaction and chirality typing

Page 72's displayed overlap is a wedge of two one-forms and the Hodge dual of a third one-form on (SU(2)). Its degree is (1+1+2=4), so it is zero as a form on the three-dimensional manifold and cannot yield the claimed nonzero vertex integral. The star is visible in the PDF. Replacing it by a contraction, or introducing a spinor pairing, requires a new typed formula and a derivation of the Clifford action.

Page 73 prints the substitution \(\alpha\mapsto-\alpha\) and claims that \(\alpha\wedge d\alpha\) changes sign. Linearity gives the opposite conclusion:

\[
(-\alpha)\wedge d(-\alpha)=\alpha\wedge d\alpha.
\]

This corrects that substitution only. A separate orientation-reversing diffeomorphism or a definition of physical parity must specify its action on all fields before a chirality conclusion can be assessed.

## Why the Einstein derivation does not follow

The equation \(D\star T_A=\tau_A\) on page 74 involves two-forms in dimension three. The first Bianchi identity instead controls \(DT^A=R^A{}_B\wedge e^B\), a three-form. Replacing one derivative by the other is unjustified, and the displayed equation (36) equates different degrees. This mismatch is present in the source, not introduced by extraction.

Even after discarding that step, \(R^A{}_B\wedge e^B=0\) for a torsion-free connection is a Bianchi identity, not the vacuum Einstein equation. For example, unit round (S^3) has \(\operatorname{Ric}=2g\), scalar curvature 6 and Einstein tensor \(-g\) with zero cosmological constant; its Levi-Civita connection still satisfies the torsion-free Bianchi identity. Vanishing three-dimensional Weyl curvature supplies no missing field equation.

The preceding variations need repair too. The coframe determines the metric, so varying it varies the Hodge star. With the star artificially held fixed, integration by parts of (D(\delta e)\wedge\star T) gives a plus sign for a degree-one \(\delta e\), not the printed minus. Independent variations of (e) and \(\omega\) also require justification if both were previously fixed by a contact datum. Curvature-squared terms contribute connection derivatives that cannot silently become an algebraic torsion source.

The appeal to teleparallel gravity does not repair these steps. The standard TEGR curvature identity uses a particular combination of three torsion contractions and a boundary divergence, not a single torsion norm. See [Maluf, equations (25)–(26)](https://arxiv.org/pdf/1303.3897). A repair must choose and vary the correct action, state the connection restrictions and signature, and prove any four-dimensional extension.

## Analytic and physical obligations retained

The perturbation operator (V_T) is not defined by merely naming a contact three-form. Its tensor action, domain and symmetry need proof. The invoked self-adjointness theorem requires a symmetric perturbation with relative bound less than one; discreteness also needs a compact-resolvent argument. See [Pankrashkin, Theorem 4.13](https://uol.de/f/5/inst/mathe/personen/konstantin.pankrashkin/spec22/spectral-2022-lectures.pdf).

The claimed unperturbed zero modes do not exist in the specified coexact curl domain: (BA=0) implies (dA=0), and a coexact form is orthogonal to closed forms, including itself. A vanishing diagonal perturbation matrix element also does not imply an exactly preserved zero eigenvalue; the ledger gives a two-dimensional exact counterexample to that inference. A genuine invariant-kernel or gauge-identity argument remains a possible separate route and must be evaluated if supplied later.

Shell assignments, mixing matrices, confinement, mass formulas, spin/statistics and the observer projection remain independent obligations. This review does not substitute early defects for an audit of their later arguments.

## Formal and coverage status

`torsion_quadratic_lean_receipt.json` binds the successful Lean run, source and dependency hashes, eight printed declarations and allowed axioms. The global tensor interpretation, integral construction, variational calculations and other counterexamples above remain written mathematics. The adjacent engineering assessment is explicitly incomplete. Structural Rust DAG validation does not validate these mathematical claims or their dependency truth.

Every provisional assessment, premise, repair cost and exact source fragment is recorded in `action_operator_claims.json`. The next unread page is 76. Unreviewed material on earlier pages and the complete mathematical transcription remain open.
