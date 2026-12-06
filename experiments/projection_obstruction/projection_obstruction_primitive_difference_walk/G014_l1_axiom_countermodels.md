# G014 - Build exact axiom-drop countermodels

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G009](G009_replica_diagnostic_family.md), [G010](G010_replica_additivity_decomposition.md), [G011](G011_calibration_unweighted_sum.md), [G012](G012_weighted_l1_representation.md)
- **Authority effect:** `None`

## Target statement

Formalize the surviving countermodels and list unproved independence cells as OPEN.

## Invariant

Each retained independence claim has a model satisfying the named remaining axioms and
failing the dropped one.

## Boundary

The paper has withdrawn an unrestricted five-way independence claim; only proved drops
remain.

## Witness

Use p-norm and scaled-ℓ¹ families for the appropriate drops.

## Falsifier

A purported countermodel that also violates an undeclared load-bearing axiom is rejected.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G014_axiom_drop_countermodels.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:471,533-563

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A few examples do not prove a complete characterization of all diagnostics.
