# MUSE-004 — Projection Obstruction: external compression/extension

AuthorityEffect: None. Canonical PO manuscript untouched. External catalog
`openai/math@231fff3d` (376 families, 736 manuscripts; catalog statements are
claims, not proofs). PO anchor: *Projection Obstruction for Factorized
States* v6.9.26 (3,774 lines, recovered verbatim).

## Integration status (verified 2026-12-11)

| PR | State | Head | Content |
|---|---|---|---|
| #1264 | **merged** 2026-12-11T23:03Z | `54b1b9e8` | MUSE-003 integrated into canonical Aleph owners (supersedes `537ec41a` unmerged) |
| #1265 | open, dirty | `1239e1ef` | Criterion-indexed retention bridge (`SameAt`/`CriterionRefines`/`CriterionO`); Anthropic ISP provenance supplied, not verified in PR text |
| #1266 | open | `c0b42e72` | New `Aleph/Woland/` (AdditiveRepair, DirectedSystem, GradedFactorization, ProjectionCertificate, +1 uninspected) |

This table records the campaign's source snapshot. Lean fragments here copy
CriterionLE/InfCriterion/Factors definitions with provenance (standalone,
Init-only, checked on Lean 4.35.0 and the repository pin 4.33.0).

## PO estate fences

The manuscript uses reports for linear maps and observer readouts. It has
no Aleph-style report/demand formalism, internal claim-ID ledger, or
nonattainment theorem. The finite-dimensional Φ and d_M are attained.
Bridges to Aleph obstruction/criterion mathematics are
built here, not recovered. Siblings: PO-001→060, PO-006→050, PO-007→030,
PO-008→040, PO-009→020, PO-034→070.

## Ranked correspondence (catalog evidence; none exact/specialization/generalization)

| Rank | Entry | Class |
|---|---|---|
| 1 | 373 Coulomb Monge nonattainment | shared-mechanism (→ composition, Campaign A) |
| 2 | 177 coboundary expanders | conditional-bridge (Campaign B) |
| 3 | 278 Kohn–Sham representability | shared-mechanism |
| 4 | 365 boundary-patch recovery | shared-mechanism (gauge fibers) |
| 5 | 265 area law / PEPS | shared-mechanism (capacity) |
| 6 | 119 Courtade–Kumar/Hellinger | shared-mechanism (retention) |
| 7–12 | 089, 094, 289, 325, 293, 281 | analogy at catalog level (289/293 upgraded by finite models, below) |
| 13 | 266 MUBs | unrelated (excluded campaign) |

## Campaign A — Coulomb transport (manuscript recovered, 14 pp.)

Thm 1.1: smooth compactly supported µ on R³, Kantorovich infimum E*(µ)
finite and attained by randomized branch coupling π₀; every
marginal-preserving Borel pair (T₂,T₃) costs > E*(µ). Prop 6.1: Monge
infimum = E*(µ). Mechanism: mass ratio 1/3 vs 1/6 (Lemma 2.1).

Verdict: **composition, not identity**. Monge form = a.s. factorization
N=f∘π iff conditional law given X₁ is Dirac a.e. (disintegration Term).
RED: pointwise O-collision on null atoms with a.s. factorization holding
(O not sufficient); branch selector factorizes pointwise but violates
marginals (O not necessary) — obstruction is Factors + priced marginal Term.

Lean (conditional, verified): Attainable packaging, no-least-attainable in
{Pₙ}∪{infimum} axiom-free; Pₙ schema with hApprox/hLower/hNonattain as
named analytic hypotheses ⇒ ∀n Attainable(Pₙ) ∧ ¬Attainable(∧Pₙ).
Finite controls 104/104 exact: conditional-variance identity replayed
on sampled predictors, grid-exhaustive Dirac⟺zero residual⟺a.s. factorization,
conditional mean violating
marginals, residual 2/(k+1)² → 0 (no uniform bound from pointwise).

## Campaign B — coboundary expansion (manuscript recovered)

External: F₂ only, normalized weighted Hamming, Thm 1.1 bounded-degree
uniform ε, i<d, coset complexes; real-coefficient version supplied analogue.
PO §7.7 Thm 7.9: Φ(ω) ≤ K(‖d₁ω‖+‖ℓω‖) iff ℓ injective on H¹;
direct-sum K=1, dim H¹=N (PO fences it non-geometric); d₁,ₙ=x/n best K=n.

Augmented h_{k,ℓ}: Lean scaling equivalence ∃h>0 ⟺ ∃K finite verified
abstractly; per-complex positivity ⟺ kernel conditional on finite-dim
compactness (not mechanized) — uniformity across family is the content.
Python exact, 79 checks: triangle/square h₁=1 with circulation ℓ, 0
without; torus bounds (not exact) dim H¹=2; direct sums h=K=1 exact
N=1..4; geometric weights h_N=2^{−(N−1)}; RP²: Q h=2, F₂ h=0 (coefficient
change breaks expansion). Geometric realizability: exact linear algebra;
conditional bounded-degree dim-1 with growing external ℓ; analogy only for
coboundary expansion (H¹≠0 ⇒ h_{1,0}=0, normalization costs N).

## Campaigns C/D + secondary (finite models; catalog-claim for external)

C (293): hyperinvariant ⟺ ∀A∈C(T) Factors(p_M, p_M∘A) **only under priced
Terms** (section, subtraction, kernel normalisation, cancellation); bare ⇒
refuted by nonlinear counterexample. ¬hyper ⇒ witnessed O pair proved.
Finite model T=diag(1,1,2), M=span(e₁) invariant not hyperinvariant.
D (265): the least index satisfying the infimum criterion exists
when the index set is nonempty (Lean). At equality e_D = ε, feasibility
requires attainment of e_D. Schmidt tails exact (9/25, 13/49, 4/49),
Eckart–Young supplied; normalized 2/7 vs unnormalized 13/49.
289 directed criteria P(A,B)=0≠10=P(B,A); 365 gauge-modulo RelWitness;
278 nonrepresentability ≠ ¬Factors both directions; 119/089/325 analogy,
281/094 shared-mechanism (limit order; approx vs exact capacity).

## Ownership matrix (headline)

Already in Aleph: Factors/O/RelWitness (Obstruction), Joint/joint_least
(Refinement), CriterionLE/InfCriterion/nonattainment (MUSE-003, now merged
via #1264 into canonical owners), quotient descent, dyadic nonattainment
(DER-14703). Genuinely new here: Attainable packaging + Pₙ schema, augmented
h scaling equivalence, hyperinvariant Factors form under Terms, D_min
attainment, finite conditional-variance/Dirac controls. New analytic
obligations: disintegration, measurable selection, compactness for
per-complex h positivity, Eckart–Young, all external manuscript proofs
(supplied, not verified).

## Compression assessment

No external proof was shortened; restatement ≠ simplification. What
compressed: the *logical skeleton* shared by 373 (nonattainment schema),
177 (uniform-K observability), 293 (descent under Terms), 265 (attainment
split) is now mechanized once, axiom-light, with analytic hypotheses priced
as named Terms. Hypothesis succeeds at mechanism level for A/B/C/D;
fails as identity — marginals, coefficients (F₂ vs R), normalization, and
gauge each break naive identification, with counterexamples retained.

## KWIK
PR statuses; PO v6.9.26 structure and vocabulary fences; A/B manuscript
theorems recovered (supplied); conditional Lean schemas verified exit 0;
controls A 104, B 79, CD exact, all exit 0 (re-run by coordinator).

## KWIO
External proofs unverified; analytic hypotheses (disintegration,
compactness, Eckart–Young, cosystolic input [23]) supplied; torus h exact
values; geometric adapter for direct-sum example; repository Lake build
integration; C/D external PDFs unread (catalog level).
