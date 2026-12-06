# G008 - Separate visibility loss from quotient obstruction

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F009](F009_repair_quotient.md), [F010](F010_distance_to_image_boundary.md), [G006](G006_three_patch_visibility_gap.md)
- **Authority effect:** `None`

## Target statement

Specify the repair complex and certify the residual class.

## Invariant

For the selected three-patch residual, determine with a certificate whether its
repair-quotient distance is positive, zero, or undefined.

## Boundary

Raw I>0 and all-green do not decide Phi; a repair differential and objective are required.

## Witness

An exact primal-dual certificate for the fixed finite instance.

## Falsifier

If the residual lies in im d0, Phi is zero despite the visibility gap.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G008_visibility_vs_quotient.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1144-1153

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Observer invisibility is not automatically cohomological nonexactness.
