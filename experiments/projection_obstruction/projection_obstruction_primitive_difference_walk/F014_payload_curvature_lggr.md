# F014 - Exhibit payload loss of curvature

- **Evidence status:** `UNROOTED_LEAN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B010](B010_observable_descent_lggr.md), [F013](F013_curvature_cochain.md)
- **Authority effect:** `None`

## Target statement

Root the finite example and state its relation to generic observable descent.

## Invariant

A payload quotient preserves declared payload while losing a curvature discriminator exactly
when curvature is not payload-invariant.

## Boundary

Payload and curvature observables are explicitly supplied.

## Witness

Two points with equal payload and unequal curvature.

## Falsifier

If curvature is a function of payload, it factors and the witness disappears.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F014_payload_curvature_lggr.lean`

- lean4/research_programs/004_projection_obstruction/po001_l001a_03_primitive_difference_lggr.lean:67-180

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The example is not the split-retraction dynamics theorem E012.
