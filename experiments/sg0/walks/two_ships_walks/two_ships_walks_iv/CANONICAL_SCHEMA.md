# Canonical JSON Schema for Walk Artifacts — Two Ships Walk IV (Option A)

**AuthorityEffect:** None.

All walk artifact JSONs in `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/` (`antibodies/`, `operads/`, `rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`) use the flat `reggewalk` 9-key provenance record, extended with `kind` and `dual` for `rules/`, `patterns/`, `skills/`, and `antiskills/`.

## Antirule Definition (Option A)

- **`rule`:** A positive constraint specifying what definition, operator convention, or integrability condition must be checked before an inference is valid.
- **`antirule`:** The forbidden-inference / negative-constraint dual of a `rule` (`AuthorityEffect: None`). It detects when a prohibited inference or boundary violation occurs and returns a typed `Witness`.

## Source & Preservation

All original expedition folders (`live-ledger_expedition/`, `live-ledger-hy4_expedition/`), ledgers (`*.jsonl`), plans (`plan*.json`), `prompt.md`, and `consolidation_assessment.md` remain completely unmodified.
