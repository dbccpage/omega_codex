# E017 - Countermodel: escape with exact descent

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E008](E008_projection_escape_residual.md), [E012](E012_unique_descended_dynamics.md)
- **Authority effect:** `None`

## Target statement

Formalize and replay the finite truth table.

## Invariant

Projection escape can be nonzero while p∘T descends exactly.

## Boundary

Use X=Bool×Bool, M=Bool, p(a,b)=a, i(a)=(a,false), and equality residual.

## Witness

T(a,b)=(a,not b) leaves the presented coordinate fixed but toggles the hidden coordinate.

## Falsifier

Any unconditional implication from escape to descent failure is falsified by this model.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E017_escape_with_exact_descent.lean`

- finite Bool × Bool witness specified by the projection endpoint audit

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The model does not claim escape is irrelevant; it separates two predicates.
