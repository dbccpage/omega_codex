# H006 - Compute the ambient retracted vector field

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Formalize the Fréchet derivative expression under exact regularity assumptions.

## Invariant

Along M, the projected ambient velocity is DPi applied to the ambient generator, with the
declared derivative formula for its variation.

## Boundary

The formula is ambient; coordinate charts may contribute additional terms.

## Witness

A linear projection where second derivative vanishes.

## Falsifier

A nonlinear chart can cancel or alter apparent coordinate variation.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H006_ambient_retracted_vector_field.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:303-320,349-355

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

An ambient curvature term alone does not prove coordinate nonaffinity.
