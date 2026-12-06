# B005 - Prove independence of the zero laws

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B003](B003_raw_zero_relation.md), [B004](B004_functionalization_debt.md)
- **Authority effect:** `None`

## Target statement

Add finite independence countermodels and a constructor that accepts the three laws
explicitly.

## Invariant

Reflexivity, symmetry, and transitivity of Zero ∘ δ are stated and tested separately.

## Boundary

The laws are not bundled as derived facts until their individual hypotheses are visible.

## Witness

Equality on a finite carrier satisfies all three laws.

## Falsifier

Three minimal finite relations each omit exactly one law.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B005_zero_law_independence.lean`

- lean4/shared_kernel/primitive_difference.lean:15-18

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The current record fields are assumptions, not consequences of having δ and Zero.
