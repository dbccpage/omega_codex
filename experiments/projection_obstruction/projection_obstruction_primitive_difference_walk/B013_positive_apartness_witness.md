# B013 - Represent Fable's positive apartness witness

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A013](A013_fable_frontier_transport.md)
- **Authority effect:** `None`

## Target statement

Define the exact positive-polarity interface used by Fable and transport its no-go theorems
statement-for-statement.

## Invariant

A carrier X has a relation Apart and selected a,b with Apart a b; no inequality or zero
relation follows automatically.

## Boundary

The relation need not be decidable, stable, symmetric, cotransitive, irreflexive, or
complementary to observational zero.

## Witness

Bool inequality supplies one strong model of the interface.

## Falsifier

A relation may assert Apart a a, showing that the bare positive witness alone does not imply
ordinary inequality.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B013_positive_apartness.lean`
- GOM_010 v0.2.0 self-contained host also covers a Bool witness and a Unit diagonal that does not imply inequality. Does not close this campaign row.

- external 19L57G1 PrimDiff.lean frontier

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A positive Apart witness cannot be quotient-closed as if it were sameness.
