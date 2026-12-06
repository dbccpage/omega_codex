# E025 - Split any idempotent through its fixed-point subtype

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E006](E006_induced_idempotent.md)
- **Authority effect:** `None`

## Target statement

Formalize the equivalence between idempotents and splits through Fix(P), with the external-M
nonclaim.

## Invariant

For idempotent P:X→X, p(x)=P(x) with codomain Fix(P) and inclusion i form a canonical split,
and i∘p=P.

## Boundary

This recovers the fixed-point presentation only; it does not recover an independently chosen
external carrier M or its semantics.

## Witness

The Bool hidden-coordinate projection.

## Falsifier

A nonidempotent endomap cannot land every x in Fix(P).

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E025_idempotent_fixed_point_split.lean`

- standard fixed-point subtype construction; endpoint audit correction

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Idempotence does supply one canonical split, contrary to the old unqualified nonclaim.
