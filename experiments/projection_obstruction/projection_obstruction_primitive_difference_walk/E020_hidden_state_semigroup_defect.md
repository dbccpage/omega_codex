# E020 - Countermodel: hidden state creates a composition defect

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E013](E013_selected_projected_map.md), [E016](E016_semigroup_defect.md)
- **Authority effect:** `None`

## Target statement

Formalize T powers and the explicit function inequality.

## Invariant

Projected powers may fail to compose because hidden state discarded after each projection
affects later evolution.

## Boundary

Use the standard Bool split, T(a,b)=(b,not a), and T_n=T^n.

## Witness

S₁(a)=false while S₂(a)=not a, hence S₂≠S₁∘S₁.

## Falsifier

This falsifies automatic semigroup descent from an ambient action plus a selected section.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E020_hidden_state_semigroup_defect.lean`

- finite Bool × Bool witness specified by the projection endpoint audit

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The fixture does not establish continuous-time memory or quantum behavior.
