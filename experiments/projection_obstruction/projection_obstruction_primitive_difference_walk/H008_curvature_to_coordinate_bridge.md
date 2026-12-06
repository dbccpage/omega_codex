# H008 - Bridge ambient curvature to coordinate nonconstancy

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H006](H006_ambient_retracted_vector_field.md), [H007](H007_affine_chart_criterion.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

State and prove the missing bridge or keep the paper claim explicitly conditional.

## Invariant

Named nondegeneracy and chart-variation hypotheses imply that the coordinate derivative is
nonconstant.

## Boundary

The theorem must rule out cancellation by chart derivatives and other generator terms.

## Witness

A concrete finite-dimensional curved retraction with a checked noncancellation condition.

## Falsifier

A chart chosen to cancel the ambient term falsifies an unconditional implication.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H008_curvature_to_coordinate_bridge.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:313-320,1276-1280

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Ambient curvature is not automatically an invariant obstruction to affine coordinates.
