# J012 - Admit optional branches one at a time

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J010](J010_release_receipt.md), [J011](J011_minimal_publication.md)
- **Authority effect:** `None`

## Target statement

Define per-branch release checklists and rollback identities.

## Invariant

Each branch is promoted only after its import ledger, positive witness, falsifier, rooted
theorem set, and claim ceiling independently pass.

## Boundary

A branch failure leaves the trunk unchanged and published claims retractable by exact scope.

## Witness

Admit the finite cochain adapter before the l1 objective, and the analytic host before the
quantum specialization.

## Falsifier

A branch attempting to import a later branch or rewrite trunk receipts is refused.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J012_branch_admission.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:76-80,923-958,1163-1168

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A successful optional branch does not make its structure necessary or universal.
