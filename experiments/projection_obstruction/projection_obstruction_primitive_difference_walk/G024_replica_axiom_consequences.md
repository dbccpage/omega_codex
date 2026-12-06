# G024 - Prove the corrected replica-axiom implication

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md), [G010](G010_replica_additivity_decomposition.md), [G011](G011_calibration_unweighted_sum.md)
- **Authority effect:** `None`

## Target statement

Mechanize the implication and update the withdrawn five-way independence claim.

## Invariant

RE3 and RE5 together with faithful convex local gauges imply the paper's RE1, RE2, and RE4
consequences at the declared boundary.

## Boundary

Convexity, faithfulness, symmetry action, and calibration domains are explicit.

## Witness

The calibrated l1 representation supplies each consequence.

## Falsifier

Dropping faithfulness or convexity supplies a countermodel to at least one consequence.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G024_replica_axiom_consequences.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:417-471

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The result does not prove all five axioms independent.
