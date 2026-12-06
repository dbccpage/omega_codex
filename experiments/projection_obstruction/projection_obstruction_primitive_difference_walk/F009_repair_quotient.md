# F009 - Form the repair quotient

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F008](F008_repair_differential.md)
- **Authority effect:** `None`

## Target statement

Construct the quotient and record the registry digest in its identity.

## Invariant

Q1=C1/im d0 identifies residuals differing by admitted exact repairs.

## Boundary

The image and quotient are relative to the declared repair registry and coefficient domain.

## Witness

Two residuals separated by one verified repair vector.

## Falsifier

Changing the registry changes im d0 and hence the quotient.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F009_repair_quotient.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:943-952

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The quotient does not certify that every desired repair is in the registry.
