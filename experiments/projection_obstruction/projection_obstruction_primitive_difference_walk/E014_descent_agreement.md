# E014 - Relate selected projection to true descent

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E011](E011_fiber_dynamics_congruence.md), [E012](E012_unique_descended_dynamics.md), [E013](E013_selected_projected_map.md)
- **Authority effect:** `None`

## Target statement

Prove both directions and connect S to Tbar uniqueness.

## Invariant

Fiber congruence is equivalent to S∘p=p∘T, and under it S is the unique descended dynamics.

## Boundary

Equality is exact; target-setoid variants require a separately declared target congruence.

## Witness

Algebra using p∘i=id and the congruence hypothesis.

## Falsifier

A map agreeing on i(M) but differing on another point of the same p-fiber.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E014_descent_agreement.lean`

- lean4/shared_kernel/primitive_difference.lean:297-361

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Agreement on the selected section alone does not imply descent.
