# G026 - Countermodel the RE2 route

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md)
- **Authority effect:** `None`

## Target statement

Build and verify the full truth table.

## Invariant

A full diagnostic family satisfies the retained declared axioms while violating exactly the
selected RE2 condition.

## Boundary

Magnitude, scaling, disjointness, and calibration meanings match the paper rather than short
scalar surrogates.

## Witness

Instantiate the paper's proposed nonlinear family if it passes the complete audit.

## Falsifier

Failure of another retained axiom invalidates the countermodel.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G026_re2_countermodel.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:533-563

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

No independence conclusion is recorded until the model exists.
