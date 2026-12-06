# D009 - Separate quotient, section, and retraction

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D008](D008_quotient_projection.md)
- **Authority effect:** `None`

## Target statement

Define optional selector interfaces and prove their scope and naturality or record their
failure.

## Invariant

Any claimed section s or retraction r states and proves its exact left/right inverse law and
provenance.

## Boundary

A section imports choice, a metric, an order, or a normal form and may fail naturality.

## Witness

A finite Smith-normal-form selector under a fixed ordered basis.

## Falsifier

Equal-cost symmetric representatives refute an unqualified canonical selector.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D009_section_retraction_debt.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:943-958

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The quotient alone never implies a section.
