# E016 - Define the projected composition defect

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E013](E013_selected_projected_map.md), [E015](E015_ambient_monoid_action.md)
- **Authority effect:** `None`

## Target statement

Define the defect predicate and prove only the one-way implication plus converse
countermodel.

## Invariant

A witness S_uv≠S_u∘S_v refutes exact descended action behavior.

## Boundary

The converse is false: S may compose accidentally on the selected section while T fails
descent elsewhere.

## Witness

The hidden-state rotation fixture in E020.

## Falsifier

A T that fails fiber congruence but yields S=id shows zero defect is not sufficient for
descent.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E016_semigroup_defect.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:343-347

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A zero composition defect is not a global quotient-factorization certificate.
