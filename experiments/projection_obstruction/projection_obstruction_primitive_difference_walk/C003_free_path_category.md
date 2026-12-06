# C003 - Construct the free path category

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C002](C002_oriented_generators.md)
- **Authority effect:** `None`

## Target statement

Implement typed paths and prove category laws without importing a prebuilt action tape.

## Invariant

Identity paths and associative composition follow from endpoint-checked lists of generators.

## Boundary

Lists and endpoint composability are imported syntax; the free construction is not an
ontology of time.

## Witness

Three composable arrows yield a path whose two parenthesizations are equal.

## Falsifier

A list with a mismatched endpoint is refused as a path.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C003_free_path_category.lean`

- lean4/research_programs/000_witnessed_difference/dda_tape.lean:10-35
- lean4/research_programs/000_witnessed_difference/000_wd002_history_escape.lean:16-36

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A free path category does not force cancellation, commutativity, or invertibility.
