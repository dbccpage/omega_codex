# C004 - Separate the optional groupoid completion

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C003](C003_free_path_category.md)
- **Authority effect:** `None`

## Target statement

Define the optional completion and its universal property separately from the free category.

## Invariant

If formal inverses are imposed, the resulting completion satisfies inverse and cancellation
laws.

## Boundary

Invertibility is an optional quotient of path syntax, not a consequence of composability.

## Witness

The free groupoid on one directed edge.

## Falsifier

A noninvertible monoid action proves that not every operation should acquire an inverse.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C004_groupoid_completion_option.lean`

- lean4/research_programs/000_witnessed_difference/core_l025_34_hott_reading_not_authority.lean

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Directed repair and refinement are not invertible paths.
