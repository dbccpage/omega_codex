# F010 - Distinguish image membership from distance to closure

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F009](F009_repair_quotient.md)
- **Authority effect:** `None`

## Target statement

Prove the finite case and include a cited formalizable nonclosed-range counterexample for
the general warning.

## Invariant

In finite dimension or with closed im d0, distance zero is equivalent to exactness;
otherwise it means membership in the closure.

## Boundary

The theorem states finite-dimensionality or closed-range hypotheses explicitly.

## Witness

A finite rational matrix has a closed image.

## Falsifier

A standard nonclosed operator range falsifies zero-distance-implies-image in infinite
dimension.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F010_distance_to_image_boundary.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:952-958

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

An infimum of zero is not always an attained repair.
