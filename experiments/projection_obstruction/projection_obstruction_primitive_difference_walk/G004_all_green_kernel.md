# G004 - Characterize all-green observations by joint kernels

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G001](G001_observer_family.md), [G002](G002_watcher_sets_joint_kernels.md)
- **Authority effect:** `None`

## Target statement

Mechanize the iff and a finite invisible-defect fixture.

## Invariant

All observer tallies vanish exactly when every raw edge defect lies in its joint watcher
kernel.

## Boundary

Use finite nonnegative sums and a definite norm; a seminorm requires quotienting its kernel.

## Witness

A nonzero invisible vector in one joint kernel.

## Falsifier

Negative tallies or a seminorm invalidate the zero-sum argument.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G004_all_green_kernels.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1036-1048

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

All green is observer-relative, not global zero.
