# G027 - Countermodel the RE4 symmetry route

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B012](B012_presentation_map_naturality.md), [G009](G009_replica_diagnostic_family.md)
- **Authority effect:** `None`

## Target statement

Formalize the action and exact failure.

## Invariant

A diagnostic family satisfies the nonsymmetry axioms while violating only the declared
relabeling invariance.

## Boundary

The acting group, data transport, and local-gauge naturality are all explicit.

## Witness

Unequal weights on one transitive orbit.

## Falsifier

Multiple orbits do not violate orbitwise invariance merely by having different weights.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G027_re4_countermodel.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:533-563

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Asymmetry is relative to the declared group action.
