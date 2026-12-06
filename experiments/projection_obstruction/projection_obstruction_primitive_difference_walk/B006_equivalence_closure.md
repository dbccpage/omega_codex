# B006 - Construct the least equivalence closure

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B003](B003_raw_zero_relation.md)
- **Authority effect:** `None`

## Target statement

Implement and prove the closure universal property or explicitly scope the roadmap to
supplied equivalences.

## Invariant

EqvClosure R contains R, is an equivalence relation, and is minimal among equivalence
relations containing R.

## Boundary

The raw relation and its closure remain distinct data; quotienting the closure must not
rewrite historical raw edges.

## Witness

A directed three-chain whose closure joins the reachable component.

## Falsifier

Attempting to build a Setoid directly from a law-deficient relation must refuse.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B006_equivalence_closure.lean`

- lean4/shared_kernel/primitive_difference.lean:24-43

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Closure does not prove the raw relation was symmetric or transitive.
