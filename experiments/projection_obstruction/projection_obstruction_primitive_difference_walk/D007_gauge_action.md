# D007 - Prove the gauge action

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C012](C012_cochain_dualization.md), [D003](D003_cochain_to_primitive_difference.md)
- **Authority effect:** `None`

## Target statement

Define the action, prove identity/composition, and characterize its orbits.

## Invariant

C⁰ acts on C¹ by ω ↦ ω + d0 α, and the action orbits are precisely cosets of B¹.

## Boundary

The additive action laws are proved before using gauge terminology.

## Witness

Two cochains differing by d0 α lie in one orbit.

## Falsifier

Adding an update outside im d0 changes the quotient class.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D007_gauge_action.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:118-201

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Gauge equivalence does not select a preferred representative.
