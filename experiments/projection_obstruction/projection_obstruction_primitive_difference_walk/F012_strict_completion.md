# F012 - Construct strict completion and path independence

- **Evidence status:** `UNROOTED_LEAN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F002](F002_banach_fibers_restrictions.md), [F011](F011_higher_differential_import.md)
- **Authority effect:** `None`

## Target statement

Root the source and build an adapter from the dependent diagram or keep the models separate.

## Invariant

In the selected common-fiber completion, restrictions compose identically along declared
paths exactly under the stated flatness laws.

## Boundary

The current source assumes stronger common additive fibers or total restrictions than the
dependent Banach diagram.

## Witness

A commuting triangle of restrictions.

## Falsifier

A diamond with unequal two-step transports witnesses curvature.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F012_strict_completion.lean`

- lean4/research_programs/004_projection_obstruction/po001_l001a_01_strict_completion.lean:13-91

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Strict completion is not derived from primitive difference.
