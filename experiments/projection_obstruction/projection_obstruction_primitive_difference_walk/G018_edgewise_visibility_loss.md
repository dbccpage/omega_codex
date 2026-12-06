# G018 - Decompose edgewise visibility loss

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F006](F006_raw_defect_tally.md), [G017](G017_observer_tallies_and_verdicts.md)
- **Authority effect:** `None`

## Target statement

State and prove the edgewise and portfolio decomposition identities.

## Invariant

For every edge, p_e is the raw gauge minus the observer portfolio's visible contribution,
and the total visibility gap decomposes into nonnegative edgewise losses under the declared
contractivity hypotheses.

## Boundary

Portfolio aggregation, coverage, and gauge normalization are explicit; no negative loss is
silently clipped.

## Witness

A two-edge portfolio with one invisible coordinate.

## Falsifier

An expansive observer makes an edgewise loss negative and violates the theorem boundary.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G018_edgewise_visibility_loss.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1009-1034

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Visibility loss is not repairable mass.
