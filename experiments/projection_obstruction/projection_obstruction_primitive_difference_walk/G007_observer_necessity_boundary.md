# G007 - Characterize or leave open necessity of observer conditions

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G005](G005_coverage_sufficiency.md), [G006](G006_three_patch_visibility_gap.md)
- **Authority effect:** `None`

## Target statement

Either prove a finite classification or retain necessity as OPEN.

## Invariant

Any claimed necessity theorem states the exact universe of observer families and defect
carriers it quantifies over.

## Boundary

One fixed counterexample cannot prove a general iff for all families.

## Witness

Construct an alternative adequate family outside one proposed sufficient schema if it
exists.

## Falsifier

A proof that merely restates trivial joint kernel as an assumption fails the
characterization gate.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G007_necessity_boundary.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.md

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Sufficiency must not be rewritten as exactness or canonicity.
