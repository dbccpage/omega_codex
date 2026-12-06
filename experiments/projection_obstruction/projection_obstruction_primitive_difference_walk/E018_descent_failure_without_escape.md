# E018 - Countermodel: descent failure without section escape

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E009](E009_literal_invariance.md), [E011](E011_fiber_dynamics_congruence.md)
- **Authority effect:** `None`

## Target statement

Formalize section fixation and the obstructing same-fiber pair.

## Invariant

T can fix every selected point i(m) while failing to preserve p-fibers elsewhere.

## Boundary

Use the standard Bool split and define T(a,false)=(a,false), T(a,true)=(not a,true).

## Witness

Every selected point is fixed, so escape and selected projected motion are zero.

## Falsifier

The off-section same-fiber pair has different p∘T values, so no descended Tbar exists.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E018_descent_failure_without_escape.lean`

- finite Bool × Bool witness specified by the projection endpoint audit

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Testing only selected representatives cannot certify descent.
