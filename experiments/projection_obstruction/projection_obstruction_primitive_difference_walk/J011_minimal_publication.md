# J011 - Publish the minimal theorem before optional branches

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J001](J001_implement_set_theoretic_spine.md), [J008](J008_paper_branch_rewrite.md), [J009](J009_literature_novelty_boundary.md), [J010](J010_release_receipt.md)
- **Authority effect:** `None`

## Target statement

Prepare a small theorem paper and artifact package for the mandatory spine.

## Invariant

The first publishable unit derives the canonical class map `q` from a
PrimitiveDifference, records that a unique section is extra data, then
proves factorization iff fiber preservation and the finite nonconflation
suite. A supplied report `p` is a declared import, not `q`.

## Boundary

No cohomology or quantum terminology is required for this unit.

## Witness

The paper and Lean artifact can be read and replayed without loading Phases F through I.

## Falsifier

If the proof depends on a branch import, the minimality gate fails.

## Current evidence

- Candidate Lean (not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J011_minimal_publication.lean`
- Punchline `minimal_publication` now carries PD→`q`, no unique section, factorization iff, unique-`T̄` iff, and the four models. MiniUnit flags remain a branch-exclusion pack, not the quotient theorems.
- Support unit: `J011_mini_spine.md`. Receipt: `J011_receipt.md`.
- J008 is declined: the estate paper is not this unit and will not be rewritten to become it.

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Publication of the trunk does not validate later optimization or physical interpretations.
