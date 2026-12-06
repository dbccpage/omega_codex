# D010 - Import a weighted ℓ¹ gauge

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D004](D004_finite_coordinatization.md), [D005](D005_coefficient_specialization.md), [D007](D007_gauge_action.md)
- **Authority effect:** `None`

## Target statement

State the exact metric hypotheses and prove invariance only relative to them.

## Invariant

Positive weights and absolute value define an explicit gauge-distance objective on finite
coordinates.

## Boundary

Weights, order, absolute value, and ℓ¹ are imported and are not selected by difference or
cohomology.

## Witness

Uniform and nonuniform positive weights on a small rational complex.

## Falsifier

ℓ², asymmetric cost, and zero-weight fixtures show nonuniqueness and loss of separation.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D010_weighted_l1_gauge.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:266-366

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Calling this Phi does not prove it is the unique or physically correct cost.
