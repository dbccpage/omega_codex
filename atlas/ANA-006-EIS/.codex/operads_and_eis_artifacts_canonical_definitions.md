# Operads and EIS Artifacts — Canonical Definitions (Golden Walk Layout)

**AuthorityEffect:** None.  
**Golden Reference:** `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/`

All walk artifact JSONs in `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/` (`antibodies/`, `operads/`, `rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`) use the flat `reggewalk` 9-key provenance record, extended with `kind` and `dual` for `rules/`, `patterns/`, `skills/`, and `antiskills/`.
This document defines the canonical directory layout, YAML/JSON schemas, SHA-256 linking rules, and dual-object definitions (`rule`/`antirule`, `pattern_anti`/`pattern_helpful`, `skill`/`antiskill`) for walk bundles, Operads, and EIS artifacts.

## Antirule Definition (Option A)

---

- **`rule`:** A positive constraint specifying what definition, operator convention, or integrability condition must be checked before an inference is valid.
- **`antirule`:** The forbidden-inference / negative-constraint dual of a `rule` (`AuthorityEffect: None`). It detects when a prohibited inference or boundary violation occurs and returns a typed `Witness`.

## 1. Golden 9-Folder Bundle Layout

## Source & Preservation

| Folder | Format | Count in Golden (`two_ships_walks_iv`) | Role |
| --- | --- | ---: | --- |
| `prompts/` | YAML (`<prefix>_prompt_<id>.yaml`) | 13 | Frozen prompt text + exact UTF-8 LF `sha256`. |
| `responses/` | YAML (`<prefix>_response_<id>.yaml`) | 12 | Model reply + `sha256` + `prompt_sha256` back-reference + host check summary. |
| `records/` | JSON (`<prefix>_<id>_{raw,record,usage}.json`, `*_summary.json`) | 38 | Raw provider envelopes, parsed JSON records, token/cost usage, and expedition summaries. |
| `antibodies/` | 9-key JSON (`<prefix>_antibody_<slug>.json`) | 6 | Reproducible failure signatures with explicit trigger scope, counterexample witness, and open obligations. |
| `operads/` | 9-key JSON (`<prefix>_operad_<slug>.json`) | 5 | Typed compositional/transport operations with checked scope and formalization obligations. |
| `rules/` | 11-key JSON (`<prefix>_{rule,antirule}_<slug>.json`) | 6 | Positive admissibility constraints (`rule`) and negative forbidden-inference duals (`antirule`). |
| `patterns/` | 11-key JSON under `anti/` and `helpful/` | 4 | Paired anti-patterns (`pattern_anti`) and helpful patterns (`pattern_helpful`). |
| `skills/` | 11-key JSON (`<prefix>_skill_<slug>.json`) | 2 | Reusable constructive procedures paired with an `antiskill` dual. |
| `antiskills/` | 11-key JSON (`<prefix>_antiskill_<slug>.json`) | 3 | Inert (`AuthorityEffect: None`) failure-mode candidates paired with a `skill` dual. |

All original expedition folders (`live-ledger_expedition/`, `live-ledger-hy4_expedition/`), ledgers (`*.jsonl`), plans (`plan*.json`), `prompt.md`, and `consolidation_assessment.md` remain completely unmodified
---

## 2. YAML Prompt & Response Schemas (`prompts/`, `responses/`)

### `prompts/*.yaml`

- **`sha256`:** Lowercase hex SHA-256 of the exact `prompt` string encoded as UTF-8 with LF (`\n`) line endings and no trailing newline (`|2-` block scalar).
- **`step`:** Step identifier (e.g., `"TS-IV-TR-001"`).
- **`sources`:** List of source paths or ledger references.
- **`prompt`:** Exact prompt body (`|2-`).

### `responses/*.yaml`

- **`sha256`:** Lowercase hex SHA-256 of the exact `response` string (UTF-8, LF, no trailing newline).
- **`prompt_sha256`:** Exact `sha256` of the corresponding `prompts/*.yaml` file.
- **`prompt_file`:** Basename of the corresponding `prompts/*.yaml` file.
- **`step`**, **`role`**, **`source`**, **`finish`**, **`checks`**, and **`response`** (`|2-`).

---

## 3. Provider & Expedition Metadata (`records/`)

Stores the decomposed machine records per dispatch (`<prefix>_<id>_raw.json`, `<prefix>_<id>_record.json`, `<prefix>_<id>_usage.json`) plus expedition-level summaries (`live-ledger_summary.json`, `live-ledger-hy4_summary.json`) so raw provider receipts and token/cost accounting remain preserved without retaining redundant expedition subdirectories.

---

## 4. Flat 9-Key JSON Schema (`antibodies/`, `operads/`)

Every JSON file in `antibodies/` and `operads/` uses this exact 9-key flat structure:

```json
{
  "prompt_sha256": "<64-hex sha256 of triggering prompt>",
  "prompt_file": "<prompt_filename.yaml>",
  "fk_basis": "<extraction / consolidation basis>",
  "step": "<step id>",
  "source": "<repo-relative source path>",
  "name": "<UPPER_SNAKE_OR_KEBAB_ID>",
  "scope": "<bounded applicability or trigger condition>",
  "evidence": "<checked computation, counterexample, or ledger witness>",
  "open_obligations": "<remaining proof, promotion, or dedup obligations>"
}
```

---

## 5. Flat 11-Key JSON Schema (`rules/`, `patterns/{anti,helpful}/`, `skills/`, `antiskills/`)

Extends the 9-key record with `kind` and `dual` (placed between `name` and `scope`):

```json
{
  "prompt_sha256": "<64-hex sha256>",
  "prompt_file": "<prompt_filename.yaml>",
  "fk_basis": "<extraction basis>",
  "step": "<step id>",
  "source": "<repo-relative source path>",
  "name": "<CANONICAL_NAME>",
  "kind": "rule | antirule | pattern_anti | pattern_helpful | skill | antiskill",
  "dual": "<basename of reciprocal dual JSON file>",
  "scope": "<bounded applicability or negative-constraint trigger>",
  "evidence": "<observed ledger or script witness>",
  "open_obligations": "<remaining formalization / admission obligations>"
}
```

### `rule` vs `antirule` Definition

- **`rule` (`kind: "rule"`):** A positive constraint specifying what definition, operator convention, or integrability condition must be checked before an inference is valid.
- **`antirule` (`kind: "antirule"`):** The forbidden-inference / negative-constraint dual of a `rule` (`AuthorityEffect: None`). It detects when a prohibited inference or boundary violation occurs and returns a typed `Witness`.

### `pattern_anti` vs `pattern_helpful` and `skill` vs `antiskill`

- **`pattern_anti` / `pattern_helpful`:** Stored under `patterns/anti/` and `patterns/helpful/`, linked reciprocally via `dual`.
- **`skill` / `antiskill`:** Stored under `skills/` and `antiskills/`, linked reciprocally via `dual`. Antiskill records remain inert candidates (`AuthorityEffect: None`) until explicitly admitted through the EIS catalog compiler.
