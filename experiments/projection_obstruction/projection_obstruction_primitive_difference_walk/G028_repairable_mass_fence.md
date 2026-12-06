# G028 - Keep repairable mass undefined until constructed

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F008](F008_repair_differential.md), [G018](G018_edgewise_visibility_loss.md)
- **Authority effect:** `None`

## Target statement

Add an explicit refused/undefined row and remove premature formulas.

## Invariant

The symbol R for repairable mass is unavailable until a typed definition, units, locator,
and replayable computation are supplied.

## Boundary

Visibility loss, raw tally, quotient distance, and repairable mass remain distinct.

## Witness

A future definition must compute on one finite repair registry and cite its exact theorem.

## Falsifier

Using R in a theorem or dashboard before that definition fails the claim audit.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G028_repairable_mass_fence.lean`

- PO-000 claim D8a and support ledger

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

No current theorem computes repairable mass.
