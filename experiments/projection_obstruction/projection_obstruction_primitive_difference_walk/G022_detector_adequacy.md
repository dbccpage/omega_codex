# G022 - Define detector adequacy as a decision-bearing gate

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [G017](G017_observer_tallies_and_verdicts.md), [G019](G019_full_edge_coverage.md)
- **Authority effect:** `None`

## Target statement

Formalize the target-relative criterion and keep promotion blocked until it passes.

## Invariant

A detector is adequate only relative to a named target functional and scope, with a proved
implication from accepted observations to the target decision predicate.

## Boundary

Green dashboards, coverage, and replay do not imply adequacy; oracle-needed and
detector-inadequate are terminal outcomes.

## Witness

A finite jointly injective observer for a decidable target functional.

## Falsifier

Two target-distinct states with the same detector output refute adequacy.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G022_detector_adequacy.lean`

- lean4/research_programs/000_witnessed_difference/core_l020_22_detector_adequacy.lean
- PO-000 support obligation S12

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Detector adequacy is not absolute truth completeness.
