# G012 - Prove the conditional weighted ℓ¹ representation

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md), [G010](G010_replica_additivity_decomposition.md)
- **Authority effect:** `None`

## Target statement

Mechanize the full dependent representation theorem with all nondegeneracy hypotheses.

## Invariant

Under magnitude sufficiency, rescaling covariance, disjoint additivity, and faithful nonzero
local gauges, J is a weighted ℓ¹ sum.

## Boundary

Zero fibers, nonfaithful gauges, and insufficient value range require explicit exclusions.

## Witness

Use a nonzero local vector and scaling to recover each weight.

## Falsifier

A zero fiber makes its weight unidentifiable.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G012_weighted_l1_representation.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:448-463

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The axioms are selected, not derived from primitive difference.
