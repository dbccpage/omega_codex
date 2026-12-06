# G030 - Prove an actual graph matching lower bound

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F001](F001_finite_poset_cover.md)
- **Authority effect:** `None`

## Target statement

Replace the skeleton with the combinatorial theorem or downgrade the companion claim.

## Invariant

For the declared finite graph and maximum degree, construct a matching with the claimed
cardinal lower bound.

## Boundary

The theorem mentions the graph, matching predicate, degree bound, denominator side
conditions, and selected matching.

## Witness

A greedy matching on a bounded-degree finite graph.

## Falsifier

The current Nat division lemma with an unused degree hypothesis is not sufficient.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G030_graph_matching_lower_bound.lean`

- lean4/research_programs/004_projection_obstruction/po004_matching_skeleton.lean:16-19

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Arithmetic division alone does not produce disjoint edges.
