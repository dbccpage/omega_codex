# G020 - Fence nonfaithful observed source gauges

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md), [G017](G017_observer_tallies_and_verdicts.md)
- **Authority effect:** `None`

## Target statement

Add an adapter theorem or keep the sum form of J^alpha declared.

## Invariant

The observer diagnostic J^alpha uses declared observed gauges; Theorem 4.2 applies only if
their faithfulness and range hypotheses are independently proved.

## Boundary

A quotient observer may erase nonzero local vectors, violating the local-gauge assumptions
of the l1 representation theorem.

## Witness

An injective observer with a faithful normed gauge.

## Falsifier

A coordinate projection assigns zero to a nonzero kernel vector.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G020_observed_gauge_nonfaithfulness.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1163-1168

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The replica theorem does not automatically derive observer tallies.
