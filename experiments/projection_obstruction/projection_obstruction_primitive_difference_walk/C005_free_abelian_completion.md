# C005 - Construct the free commutative group completion

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C002](C002_oriented_generators.md)
- **Authority effect:** `None`

## Target statement

Build or import a trusted free-abelian construction and prove its universal property.

## Invariant

The chain generator group is freely additive on chosen orientations, or equivalently the
signed-generator quotient imposes [rev e]=-[e] and its mapping universal property.

## Boundary

Addition, negatives, and commutation are imported; fixed reversals and characteristic two
require explicit handling. Groupoid completion is not a prerequisite.

## Witness

One oriented edge maps its formal reverse to the negative basis vector over Z.

## Falsifier

Freely abelianizing e and rev e as independent generators violates the signed reversal
relation.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C005_free_abelian_completion.lean`

- lean4/genx/fable_primitive_difference_bridge_20260813/CochainWindow.lean:19-26

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The completion does not show that the underlying world is additive.
