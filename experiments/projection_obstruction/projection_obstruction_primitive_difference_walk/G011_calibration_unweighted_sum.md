# G011 - Derive the calibrated unweighted sum

- **Evidence status:** `PARTIAL_SKELETON`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G010](G010_replica_additivity_decomposition.md)
- **Authority effect:** `None`

## Target statement

Root the algebra and state the calibration boundary exactly.

## Invariant

Singleton calibration together with disjoint additivity yields the unweighted sum of local
gauges.

## Boundary

Calibration is a declared axiom and must cover every active singleton.

## Witness

Each singleton cost equals its gauge.

## Falsifier

The scaled family c times ℓ¹ with c≠1 satisfies additivity but fails calibration.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G011_calibrated_unweighted_sum.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_replica_hierarchy.lean:53-60

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Calibration is not forced by additivity.
