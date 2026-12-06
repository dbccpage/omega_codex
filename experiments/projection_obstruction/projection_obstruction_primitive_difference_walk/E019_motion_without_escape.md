# E019 - Countermodel: projected motion without escape

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E009](E009_literal_invariance.md), [E013](E013_selected_projected_map.md)
- **Authority effect:** `None`

## Target statement

Formalize zero escape and nonidentity S.

## Invariant

The projected state can move while T preserves the section image and has zero escape
residual.

## Boundary

Use the standard Bool split and T(a,b)=(not a,b).

## Witness

T(i(a))=i(not a), so S toggles and the escape endpoint equality holds.

## Falsifier

This falsifies any equation of projected motion with projection obstruction.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E019_motion_without_escape.lean`

- finite Bool × Bool witness specified by the projection endpoint audit

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Motion is not obstruction.
