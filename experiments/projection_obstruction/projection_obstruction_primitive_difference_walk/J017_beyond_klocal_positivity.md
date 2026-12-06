# J017 - Quarantine the k-local positivity skeleton

- **Evidence status:** `REJECTED`
- **Obligation kind:** `QUARANTINE`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J003](J003_quarantine_false_shells.md)
- **Authority effect:** `None`

## Target statement

Remove k-local claim mappings until a real operator theorem exists.

## Invariant

A k-local theorem must contain support-local operators and the claimed norm or information
inequality, not only a positive scalar factor.

## Boundary

The current statement is classified by its syntax and hypotheses.

## Witness

Show that arbitrary positive numbers satisfy the existing theorem.

## Falsifier

A support mutation cannot affect a theorem that never mentions support.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J017_beyond_klocal_positivity.lean`

- lean4/research_programs/004_projection_obstruction/po000_beyond_paper_advancements.lean:87-101

## Required deliverables and gates

- A minimal refutation, inconsistency witness, or vacuity proof tied to the exact source.
- Removal of every theorem-evidence and promotion edge that cites the quarantined claim.
- A regression test forbidding the source from re-entering admitted claim maps.
- Historical preservation with an explicit quarantine reason and source hash.
- A replacement obligation left OPEN unless a valid proof already exists.

## Nonclaims

Scalar positivity does not establish locality scaling.
