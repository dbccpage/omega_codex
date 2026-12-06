# G019 - Define and test full edge coverage

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G001](G001_observer_family.md), [G002](G002_watcher_sets_joint_kernels.md)
- **Authority effect:** `None`

## Target statement

Formalize coverage and its missing-edge counterexample.

## Invariant

Every declared edge has at least one watcher, with coverage represented as an exact finite
predicate.

## Boundary

Coverage says an observer is assigned, not that the observer is faithful or adequate.

## Witness

A watcher assignment covering all edges of a triangle.

## Falsifier

An uncovered edge makes All-Green vacuous on that coordinate.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G019_full_edge_coverage.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:976-1009

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Full coverage does not imply trivial joint kernels.
