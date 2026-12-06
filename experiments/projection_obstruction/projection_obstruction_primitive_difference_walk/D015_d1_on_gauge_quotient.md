# D015 - Descend d1 to the full gauge quotient

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C011](C011_boundary_squared_zero.md), [C012](C012_cochain_dualization.md), [D007](D007_gauge_action.md), [D008](D008_quotient_projection.md)
- **Authority effect:** `None`

## Target statement

Construct dbar1 using the quotient universal property and prove its uniqueness.

## Invariant

Because d1d0=0, d1 is constant on B¹ cosets and induces dbar1:Q¹→C².

## Boundary

Q¹=C¹/B¹ is defined before restricting to closed cochains; all quotient congruence laws are
explicit.

## Witness

Gauge-related cochains have identical d1 values.

## Falsifier

If d1d0≠0, d1 fails to be well-defined on the quotient.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D015_d1_on_gauge_quotient.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:142-201

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The descended map does not make every quotient class a cohomology class.
