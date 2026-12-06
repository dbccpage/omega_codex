# G013 - Classify weights under relabeling symmetry

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B012](B012_presentation_map_naturality.md), [G012](G012_weighted_l1_representation.md)
- **Authority effect:** `None`

## Target statement

Formalize the group action and prove orbit constancy without assuming transitivity.

## Invariant

Declared relabeling invariance makes weights constant on the corresponding label or edge
orbits.

## Boundary

The acting group and naturality of local gauges are explicit.

## Witness

A transitive action forces uniform weights.

## Falsifier

Multiple orbits permit distinct orbit weights.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G013_orbit_weight_invariance.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:448-469

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Symmetry does not force one global weight when the action has several orbits.
