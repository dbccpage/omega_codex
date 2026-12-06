# E006 - Derive the idempotent endomap

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E004](E004_split_retraction.md)
- **Authority effect:** `None`

## Target statement

Define P and prove idempotence, image-fixing, and the scoped fixed-point characterization.

## Invariant

P=i∘p satisfies P(Px)=Px and fixes every point in the image of i.

## Boundary

Image equals fixed points only under the named split equations; M is not silently treated as
a literal subset of X.

## Witness

The Bool×Bool projection P(a,b)=(a,false).

## Falsifier

Dropping p∘i=id permits P²≠P.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E006_induced_idempotent.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-265

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Idempotence alone does not supply p and i or their interpretation.
