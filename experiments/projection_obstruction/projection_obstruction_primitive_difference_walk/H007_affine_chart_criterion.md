# H007 - Prove the affine-chart criterion

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H006](H006_ambient_retracted_vector_field.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Replace contradiction plumbing with actual derivative objects and evaluation points.

## Invariant

If the derivative of the coordinate vector field takes unequal values at two points, that
field is not affine in the chosen chart.

## Boundary

This is a chart-relative taut criterion, not a theorem that no smooth conjugacy exists.

## Witness

Two points with explicitly unequal coordinate Jacobians.

## Falsifier

A nonlinear coordinate change can make an ambiently curved field affine in new coordinates.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H007_affine_chart_criterion.lean`

- lean4/research_programs/004_projection_obstruction/po000_l002_affine_obstruction.lean:26-42
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:273-322

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The current Lean file does not mechanize Jacobians, charts, or projection curvature.
