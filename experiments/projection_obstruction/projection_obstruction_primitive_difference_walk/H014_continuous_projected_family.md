# H014 - Define the continuous projected family

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Formalize S_t and its continuity separately from its semigroup law.

## Invariant

S_t=Pi∘T_t restricted through the chosen section is a typed family on M, with continuity
proved under the named composition hypotheses.

## Boundary

Existence of S_t does not imply S_{t+s}=S_tS_s or true quotient descent.

## Witness

A linear invariant subspace yields a continuous descended semigroup.

## Falsifier

A noninvariant retraction can produce a continuous family with a composition defect.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H014_continuous_projected_family.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-289

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Continuous projection is not exact dynamics descent.
