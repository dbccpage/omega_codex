# G002 - Define watcher sets and joint kernels

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G001](G001_observer_family.md)
- **Authority effect:** `None`

## Target statement

Formalize watcher membership, joint kernels, and finite intersections.

## Invariant

For each edge, the joint kernel is the intersection of kernels of exactly the observers
watching that edge.

## Boundary

Kernel uses the declared additive maps and is relative to coverage.

## Witness

Two complementary coordinate observers have trivial joint kernel.

## Falsifier

One projection alone leaves a nontrivial invisible direction.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G002_watcher_kernels.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:976-1009

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A trivial joint kernel is not automatic from having many observers.
