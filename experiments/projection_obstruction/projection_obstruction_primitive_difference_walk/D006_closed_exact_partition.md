# D006 - Classify exact, closed-nonexact, and nonclosed cochains

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D001](D001_cocycles_coboundaries.md), [D002](D002_cohomology_quotient.md)
- **Authority effect:** `None`

## Target statement

Root the logical trichotomy and distinguish classical proof from an executable classifier.

## Invariant

Exact implies closed, and with decidability the three stated cases are exhaustive and
exclusive.

## Boundary

Repair, survivor, and open-obstruction names are interpretations and confer no terminal
authority.

## Witness

A finite complex with representatives of all three cases.

## Falsifier

Without decidability only a proposition-level disjunction is available computationally.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D006_closed_exact_partition.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:379-397

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A classifier label is not a repair or promotion decision.
