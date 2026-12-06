# H015 - Construct a continuous-time projected composition defect

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H014](H014_continuous_projected_family.md)
- **Authority effect:** `None`

## Target statement

Mechanize the paper's B3-style continuous witness.

## Invariant

There exist t,s,m with S_{t+s}(m)≠S_t(S_s(m)) in a fully typed C0-semigroup/retraction
model.

## Boundary

The witness must be genuinely continuous-time and cannot be discharged only by the discrete
E020 model.

## Witness

Build an explicit finite-dimensional matrix semigroup and nonlinear or hidden-state
projection.

## Falsifier

If every T_t preserves the presentation fibers, the defect must vanish.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H015_continuous_composition_defect.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:324-361

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A discrete monoid counterexample is only motivation for this analytic statement.
