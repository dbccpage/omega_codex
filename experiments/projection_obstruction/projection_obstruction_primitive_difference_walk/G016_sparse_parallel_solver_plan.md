# G016 - Exploit sparse disconnected repair components

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F008](F008_repair_differential.md), [G015](G015_primal_dual_certificate.md)
- **Authority effect:** `None`

## Target statement

Prove block decomposition and implement deterministic certificate recombination.

## Invariant

Independent connected components of the declared repair matrix can be solved separately and
recombined with a proved objective decomposition.

## Boundary

Independence requires block-diagonal incidence and additive objective; overlapping repairs
are excluded or conflict-typed.

## Witness

Two disconnected finite subcomplexes with concatenated certificates.

## Falsifier

One repair column touching both components invalidates separate optimization.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G016_block_recombination.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:943-958

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Parallelization changes cost, not mathematical authority or global optimality outside the
declared objective.
