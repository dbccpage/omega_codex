# F007 - Admit a residual-to-cochain adapter

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [E008](E008_projection_escape_residual.md), [F003](F003_section_and_edge_spaces.md)
- **Authority effect:** `None`

## Target statement

Define the adapter, loss ledger, and fiber-collision tests for each application.

## Invariant

Each raw residual n_e is mapped by a declared replayable q_e into a typed cochain coordinate
omega_e.

## Boundary

A raw prompt, state change, or projection residual is not automatically a cochain.

## Witness

A finite additive residual vector with a checked coordinate map.

## Falsifier

Missing grounding or an ill-typed q_e returns ADAPTER_INADEQUATE.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F007_residual_to_cochain_adapter.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:487-499,931-956

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Producing omega does not show it is a coboundary.
