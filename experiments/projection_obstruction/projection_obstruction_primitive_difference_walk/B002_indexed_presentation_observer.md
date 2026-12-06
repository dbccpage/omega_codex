# B002 - Index every observation by a presentation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B001](B001_raw_distinction.md)
- **Authority effect:** `None`

## Target statement

Define presentation-indexed observation records and preservation/erasure predicates.

## Invariant

An observation is a declared map O : X → Y identified together with its source, target, and
provenance.

## Boundary

There is no observer from nowhere and no assumption that O is injective, faithful, or
canonical.

## Witness

The identity observation Bool → Bool preserves the raw distinction.

## Falsifier

A constant observation erases the same raw witness.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B002_indexed_presentation.lean`

- lean4/genx/fable_primitive_difference_bridge_20260813/Bridge.lean:32-53

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Observation does not create truth, authority, or a preferred observer.
