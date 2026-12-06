# G006 - Mechanize the exact three-patch all-green witness

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G004](G004_all_green_kernel.md)
- **Authority effect:** `None`

## Target statement

Replace floating-only replay with exact rational Lean arithmetic.

## Invariant

For the fixed R³ observer family, the declared section is All-Green while its raw tally is
exactly six.

## Boundary

The result is relative to the fixed family and selected norm.

## Witness

Replay the paper's three-patch vectors and observers exactly.

## Falsifier

A jointly injective observer family removes this particular gap.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G006_three_patch_witness.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1050-1153

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The separate scaling/no-recovery-modulus result is G021.
