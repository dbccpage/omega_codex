# G010 - Derive singleton decomposition from disjoint additivity

- **Evidence status:** `PARTIAL_SKELETON`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md)
- **Authority effect:** `None`

## Target statement

Lift the valid finite-sum skeleton to the paper's dependent diagnostic family.

## Invariant

Disjoint replica additivity implies that each finite diagnostic decomposes as the sum of
singleton diagnostics.

## Boundary

Finite induction and exact disjointness are required; the current Lean skeleton omits
x-dependence.

## Witness

Split a three-label set into singletons.

## Falsifier

A nonlinear p-norm with p≠1 violates additivity.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G010_singleton_decomposition.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_replica_hierarchy.lean:23-51

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The theorem does not determine singleton weights.
