# F005 - Prove linearity and the coarse d0 norm bound

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F002](F002_banach_fibers_restrictions.md), [F003](F003_section_and_edge_spaces.md), [F004](F004_covering_edge_d0.md)
- **Authority effect:** `None`

## Target statement

Formalize the normed products and the bound without hiding dependent transports.

## Invariant

Under linear contractive restrictions and the declared product norms, d0 is linear and
norm-bounded by the paper's explicit finite constant.

## Boundary

The constant depends on the chosen l-infinity/l-one norms and edge count.

## Witness

Termwise triangle inequality under contractive restrictions.

## Falsifier

An expansive restriction breaks the stated bound.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F005_d0_boundedness.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:241-256

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The bound does not select these norms or prove sharpness.
