# G017 - Define observer tallies and scoped verdicts

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G001](G001_observer_family.md), [G002](G002_watcher_sets_joint_kernels.md)
- **Authority effect:** `None`

## Target statement

Formalize the vector ledger and all three scoped predicates.

## Invariant

Each observer alpha has a tally J^alpha; All-Green, Global-Red, and Lambda_max are defined
from the complete indexed vector without erasing coordinates.

## Boundary

Every verdict is scoped to the declared observer family and nonnegative gauge conventions.

## Witness

A two-observer vector with one zero and one positive tally.

## Falsifier

A scalar consensus that loses the red coordinate cannot implement Global-Red faithfully.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G017_tallies_and_verdicts.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:976-1048

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Verdicts do not certify truth or authority.
