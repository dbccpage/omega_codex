# B001 - Exhibit a raw distinction

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A007](A007_assumption_import_ledger.md)
- **Authority effect:** `None`

## Target statement

Define the weakest raw distinction object and its two-point fixture.

## Invariant

There exist a and b in a carrier X with a ≠ b; the two marks remain distinguishable.

## Boundary

Only X and the inequality witness are available; there is no residual function, codomain,
order, time, or observer.

## Witness

Bool with false ≠ true.

## Falsifier

Unit proves that nontriviality is not forced by merely naming a carrier.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B001_raw_distinction.lean`

- lean4/research_programs/000_witnessed_difference/pre_functional_ground.lean:15-18

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This does not derive X, explain why a distinction exists, or select a presentation.
