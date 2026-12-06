# G005 - Prove a sufficient global-visibility condition

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G002](G002_watcher_sets_joint_kernels.md), [G004](G004_all_green_kernel.md)
- **Authority effect:** `None`

## Target statement

Formalize the sufficient implication and its missing-kernel countermodel.

## Invariant

Full edge coverage, K_e={0} for every edge, and All-Green together imply that the raw tally
I(s) is zero.

## Boundary

This is a sufficient condition; necessity is not asserted without a separate theorem.

## Witness

Complementary coordinate observers on every edge.

## Falsifier

A nontrivial joint kernel hides a nonzero raw residual.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G005_visibility_sufficiency.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:1155-1161

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The paper has not proved necessity of these exact conditions.
