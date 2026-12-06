# E003 - Build the projection-fiber primitive difference

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Define fiberPD p and prove its ZeroRel characterization.

## Invariant

For p:X→M, δ(x,y)=(x,y) and Zero(x,y) iff p x=p y give ZeroRel exactly equality in the
p-fiber.

## Boundary

Only the function p and equality on M are used; no section is needed yet.

## Witness

p(a,b)=a on Bool×Bool.

## Falsifier

A different p changes the equivalence classes even on the same carrier.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E003_projection_fiber_primitive_difference.lean`

- lean4/shared_kernel/primitive_difference.lean:13-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A presentation map is supplied, not derived from raw difference.
