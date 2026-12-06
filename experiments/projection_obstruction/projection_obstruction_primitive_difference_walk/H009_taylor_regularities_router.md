# H009 - Separate the three finite-time Taylor regularity tiers

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Replace the bundled paper claim with three exact statements and source mappings.

## Invariant

Each remainder order is paired with its own minimal regularity and generator-domain
hypotheses.

## Boundary

C1/o(t), D(A²)+C2/o(t²), and bounded-A+C3/O(t³) are not one interchangeable theorem.

## Witness

The three separately typed obligations H017-H019.

## Falsifier

Applying the quadratic or cubic remainder with only the C1 hypotheses fails the audit.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H009_taylor_regularities_router.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:328-341

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

No strongest remainder is inferred from the weakest differentiability tier.
