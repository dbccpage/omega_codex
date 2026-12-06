# G003 - Prove observer passivity

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G001](G001_observer_family.md)
- **Authority effect:** `None`

## Target statement

Prove the finite termwise inequality under exact norm hypotheses.

## Invariant

If every observation map is contractive, each observer tally is no larger than the raw
tally.

## Boundary

The conclusion is only termwise contractivity; expansive or differently normalized observers
are excluded.

## Witness

Coordinate projections under compatible norms.

## Falsifier

Scale one observer by two to violate passivity.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G003_observer_passivity.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1024-1034

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Smaller observed defect can mean information loss rather than successful repair.
