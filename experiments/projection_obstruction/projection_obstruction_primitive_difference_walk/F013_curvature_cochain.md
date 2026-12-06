# F013 - Relate curvature to d1d0 in the completed diagram

- **Evidence status:** `UNROOTED_LEAN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F012](F012_strict_completion.md)
- **Authority effect:** `None`

## Target statement

Root and type-check the curvature identity and its flatness iff.

## Invariant

The declared curvature is the difference between two path transports, and d1d0 equals that
curvature term.

## Boundary

All restrictions live in the compatible additive carrier required by the formula.

## Witness

A noncommuting triangular transport.

## Falsifier

Flat restrictions make the curvature vanish.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F013_curvature_d1d0.lean`

- lean4/research_programs/004_projection_obstruction/po001_l001a_02_curvature_cochain.lean:16-88

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The result is not the same as the generic cell-complex chain law without an adapter.
