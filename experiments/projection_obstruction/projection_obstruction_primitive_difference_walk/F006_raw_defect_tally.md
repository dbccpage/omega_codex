# F006 - Define the raw covering-edge tally

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F004](F004_covering_edge_d0.md), [F005](F005_d0_boundedness.md)
- **Authority effect:** `None`

## Target statement

Define the tally with provenance for every norm and coordinate.

## Invariant

I(s)=sum_e norm((d0s)_e) records the selected represented edge defects.

## Boundary

I is representation-dependent and is not a quotient or cohomology obstruction.

## Witness

A nonconstant section on the identity diagram gives I>0.

## Falsifier

Because every d0s is a coboundary, I may be positive while its quotient class is zero.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F006_raw_defect_tally.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:227,523,1165

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A positive raw tally is not nontrivial cohomology.
