# B011 - Import and verify a finite execution window

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Root the finite algorithms and distinguish local list coverage from global Fintype coverage.

## Invariant

A declared finite list supports representative-origin, coverage, pairwise class difference,
and nodup checks.

## Boundary

List order, decidable relation, enumeration, and exhaustiveness are explicit finite cuts;
finiteness is not derived.

## Witness

A three-element list containing two points from one class.

## Falsifier

Duplicate transcripts do not become independent evidence, and an infinite carrier has no
global list enumeration by assumption.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B011_finite_window.lean`

- lean4/shared_kernel/primitive_difference_finite.lean:35-248

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A bounded computation is not an unrestricted theorem.
