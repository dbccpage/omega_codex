# E001 - Instantiate equality as a primitive difference

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B004](B004_functionalization_debt.md), [B005](B005_zero_law_independence.md)
- **Authority effect:** `None`

## Target statement

Add the equalityPD instance and prove ZeroRel x y ↔ x=y.

## Invariant

With δ(x,y)=(x,y) and Zero(u,v) iff u=v, ZeroRel is exactly equality.

## Boundary

No addition, graph, norm, or quotient presentation is imported.

## Witness

Bool with the ordered pair residual.

## Falsifier

Changing Zero to the total predicate collapses equality and invalidates the
characterization.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E001_equality_primitive_difference.lean`

- lean4/shared_kernel/primitive_difference.lean:13-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This convenient instance is not the only possible residual representation of equality.
