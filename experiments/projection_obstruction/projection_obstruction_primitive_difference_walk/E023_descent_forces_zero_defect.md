# E023 - Prove exact action descent forces zero composition defect

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E016](E016_semigroup_defect.md), [E022](E022_descend_ambient_action.md)
- **Authority effect:** `None`

## Target statement

Prove the implication and formalize the accidental-composition countermodel.

## Invariant

Under E022, S_uv=S_u∘S_v for all u,v, so every projected composition defect is zero.

## Boundary

The converse requires global fiber congruence and is false from zero selected-section
defects alone.

## Witness

Reuse the descended action laws.

## Falsifier

A noncongruent action whose selected maps accidentally compose refutes the converse.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E023_descent_forces_zero_defect.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:343-347

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Zero defect on a selected family is not a descent certificate.
