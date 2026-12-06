# F011 - Import a higher differential only after composition data

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C011](C011_boundary_squared_zero.md), [F004](F004_covering_edge_d0.md)
- **Authority effect:** `None`

## Target statement

Construct d1 from explicit higher incidence and prove the chain law.

## Invariant

A declared d1 satisfies d1d0=0 by a proved path, face, or curvature identity.

## Boundary

The covering-edge d0 has no native d1 until higher cells or compositional faces are
supplied.

## Witness

A filled triangle with its signed face relation.

## Falsifier

Arbitrary covering-edge maps with path-dependent diamonds break the chain law.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F011_higher_differential_import.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:24-25,223,958

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A graph alone does not force cohomology.
