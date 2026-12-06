# D008 - Define the quotient projection

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D007](D007_gauge_action.md)
- **Authority effect:** `None`

## Target statement

Transport the generic quotient theorem to the cochain instance.

## Invariant

The gauge quotient map pi_Q:C¹→Q¹=C¹/B¹ is invariant under gauge updates; Q¹ is the full
gauge quotient, not H¹.

## Boundary

The quotient projection is canonical relative to the supplied quotient; a section is not.

## Witness

Gauge-equivalent cochains map to the same class.

## Falsifier

The two-point symmetry no-go blocks an equivariant representative selector.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D008_quotient_projection.lean`

- lean4/shared_kernel/primitive_difference.lean:24-65
- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:118-140

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Q¹ contains nonclosed classes and therefore is generally larger than cohomology.
