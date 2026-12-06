# H016 - Mechanize the contraction-semigroup noninvariance counterexample

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md), [H014](H014_continuous_projected_family.md)
- **Authority effect:** `None`

## Target statement

Formalize the full model and its two opposing properties.

## Invariant

A contraction semigroup can fail to preserve M while the selected projected family S_t is
the identity on M.

## Boundary

The exact finite-dimensional model and all contraction and retraction laws are checked.

## Witness

Use the paper's Proposition 3.B fixture.

## Falsifier

Any claim that S_t=id implies ambient invariance is falsified.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H016_projected_identity_noninvariance.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:324-361

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Projected quiescence does not prove the ambient state remained in the presentation.
