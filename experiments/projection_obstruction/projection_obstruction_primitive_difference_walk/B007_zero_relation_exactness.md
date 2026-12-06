# B007 - Relate the functional zero relation to the raw relation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B004](B004_functionalization_debt.md), [B005](B005_zero_law_independence.md), [B006](B006_equivalence_closure.md)
- **Authority effect:** `None`

## Target statement

Add exactness fields or theorems connecting the functional and relational strata.

## Invariant

Zero (δ x y) is proved equivalent to either the declared raw relation or its explicitly
named equivalence closure.

## Boundary

The target relation must be named; generated closure may not silently replace raw R.

## Witness

The conservative Prop encoding realizes raw R definitionally.

## Falsifier

Encodings with arbitrary unused residual values show representation details are not
determined by R.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B007_zero_relation_exactness.lean`

- lean4/shared_kernel/primitive_difference.lean:24

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Defining ZeroRel is not itself a proof that it models an independently declared relation.
