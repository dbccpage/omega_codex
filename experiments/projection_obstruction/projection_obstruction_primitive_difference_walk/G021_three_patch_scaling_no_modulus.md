# G021 - Prove the three-patch no-recovery-modulus result

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G006](G006_three_patch_visibility_gap.md)
- **Authority effect:** `None`

## Target statement

Mechanize the quantified scaling theorem separately from the base witness.

## Invariant

Scaling the fixed invisible residual family preserves All-Green while making the raw tally
arbitrarily large, so no finite recovery modulus exists for that family.

## Boundary

The theorem is for the fixed observer family and exact scaling action.

## Witness

Scale the exact R³ witness by positive integers.

## Falsifier

A jointly injective family blocks the construction.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G021_three_patch_scaling.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1050-1153

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

One fixed-family no-modulus theorem does not classify all observer families.
