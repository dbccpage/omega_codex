# J018 - Quarantine l1 uniqueness by definition

- **Evidence status:** `REJECTED`
- **Obligation kind:** `QUARANTINE`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J003](J003_quarantine_false_shells.md)
- **Authority effect:** `None`

## Target statement

Remove the uniqueness label and route the real question through G009-G014.

## Invariant

A uniqueness theorem quantifies over a comparison class and derives equality from axioms;
defining the target expression directly is not uniqueness.

## Boundary

The comparison family, axioms, and extensional equality are mandatory.

## Witness

Audit the current theorem to show it proves only positivity of its own definition.

## Falsifier

An l2 diagnostic supplies an alternate family when the selection axioms are absent.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J018_beyond_l1_uniqueness_definition.lean`

- lean4/research_programs/004_projection_obstruction/po000_beyond_paper_advancements.lean:103-117

## Required deliverables and gates

- A minimal refutation, inconsistency witness, or vacuity proof tied to the exact source.
- Removal of every theorem-evidence and promotion edge that cites the quarantined claim.
- A regression test forbidding the source from re-entering admitted claim maps.
- Historical preservation with an explicit quarantine reason and source hash.
- A replacement obligation left OPEN unless a valid proof already exists.

## Nonclaims

Definition is not derivation.
