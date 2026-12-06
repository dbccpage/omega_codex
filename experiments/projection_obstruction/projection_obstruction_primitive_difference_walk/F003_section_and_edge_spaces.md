# F003 - Construct degree-zero sections and degree-one edge data

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F001](F001_finite_poset_cover.md), [F002](F002_banach_fibers_restrictions.md)
- **Authority effect:** `None`

## Target statement

Construct C0 and C1 from the declared diagram.

## Invariant

C0 is the product of object fibers and C1 is the product over edges e:a→b of the source
fibers F(a), with exact dependent typing.

## Boundary

Finite products and all object/edge enumerations are explicit.

## Witness

The three-object chain yields one coordinate per object and edge.

## Falsifier

A section value in the wrong fiber fails type checking.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F003_section_and_edge_spaces.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:225-240

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

These products are not yet a cochain complex.
