# J016 - Quarantine the fake Pinsker and mutual-information claims

- **Evidence status:** `REJECTED`
- **Obligation kind:** `QUARANTINE`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J003](J003_quarantine_false_shells.md)
- **Authority effect:** `None`

## Target statement

Remove the theorem from information-theory evidence and route real imports through G032.

## Invariant

Pinsker or mutual-information evidence must mention normalized density operators, relative
entropy, trace distance, and the actual inequality.

## Boundary

Nonnegativity of a chosen scalar expression is insufficient.

## Witness

Show the current theorem reduces to scalar nonnegativity without information-theoretic
objects.

## Falsifier

Any claim mapping it to Pinsker or MI fails the evidence audit.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J016_beyond_fake_pinsker_mi.lean`

- lean4/research_programs/004_projection_obstruction/po000_beyond_paper_advancements.lean:41-54

## Required deliverables and gates

- A minimal refutation, inconsistency witness, or vacuity proof tied to the exact source.
- Removal of every theorem-evidence and promotion edge that cites the quarantined claim.
- A regression test forbidding the source from re-entering admitted claim maps.
- Historical preservation with an explicit quarantine reason and source hash.
- A replacement obligation left OPEN unless a valid proof already exists.

## Nonclaims

The quarantine does not refute genuine Pinsker inequalities.
