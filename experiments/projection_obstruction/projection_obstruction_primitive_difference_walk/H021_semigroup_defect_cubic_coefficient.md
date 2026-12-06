# H021 - Derive the optional C3 semigroup-defect coefficient

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H014](H014_continuous_projected_family.md), [H019](H019_taylor_bounded_a_c3.md)
- **Authority effect:** `None`

## Target statement

Formalize the PO-005 coefficient and its scope.

## Invariant

Under the declared C3 hypotheses, the first nonzero local coefficient of S_{t+s}-S_tS_s is
the explicitly defined K_{Pi,A}(m).

## Boundary

The expansion order, coefficient type, and vanishing lower terms are proved rather than
inferred from notation.

## Witness

A finite-dimensional model with a nonzero coefficient.

## Falsifier

A fiber-preserving linear projection makes the coefficient vanish.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H021_semigroup_defect_coefficient.lean`

- omega_research/programs/004_projection_obstruction/005_projection_memory_curvature/005_projection_memory_curvature.md

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The coefficient is a diagnostic, not automatically memory or cohomology.
