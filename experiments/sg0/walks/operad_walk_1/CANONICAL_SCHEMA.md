# Canonical JSON Schema for Walk Artifacts — Operad Walk 1 (Option A)

**AuthorityEffect:** None.

All walk artifact JSONs in `experiments/sg0/walks/operad_walk_1/` (`antibodies/`, `operads/`, `rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`) use the flat `reggewalk` 9-key provenance record, extended with `kind` and `dual` for `rules/`, `patterns/`, `skills/`, and `antiskills/`.

## Antirule Definition (Option A)

- **`rule`:** A positive constraint specifying what exhaustion certificate, middle-port record, or global resource check must hold before admission.
- **`antirule`:** The forbidden-inference / negative-constraint dual of a `rule` (`AuthorityEffect: None`). It detects when a prohibited promotion or erasure occurs and returns a typed `Witness`.

## Source & Preservation

All original walk artifacts (`ledger.jsonl`, `ledger_expedition/`, `candidate_antibodies.json`, `corrected_synthesis_tr025.md`, `nano_walk_plan.md`, `plan.json`, `research_report.md`) remain completely unmodified.
