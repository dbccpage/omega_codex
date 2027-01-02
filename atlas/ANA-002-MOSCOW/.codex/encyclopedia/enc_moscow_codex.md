# The Moscow Codex — Encyclopedia & Canonical Definitions (`enc`)

**Artifact ID:** `enc.moscow_codex`  
**Member Code:** `enc` (Encyclopedia)  
**Owner:** `encyclopedia` (`atlas/ANA-002-MOSCOW/.codex/encyclopedia/`)  
**Status:** `canonical_v0` (evolving encyclopedia)  
**AuthorityEffect:** `None`  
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

---

## 6. Architectural Principle: Separate Provenance, Definition, and Applicability

The flat 9-key/11-key walk schemas in §4–§5 bind each extracted JSON directly to `prompt_sha256` and `prompt_file`. That captures **genealogy** well, but conflates the genealogy of knowledge with its applicability: a prompt hash is a provenance relationship, **not** the identity of an operad, antibody, or skill. An operad discovered during the Two Ships experiment may later apply to database normalization, category theory, or oncology; its birthplace should not determine its jurisdiction.

For any artifact $a$, its origin and its domain of applicability are distinct:

$$
\operatorname{Origin}(a) \neq \operatorname{Domain}(a).
$$

Three concerns are kept strictly separate:

| Layer | Question | Responsible Component |
| --- | --- | --- |
| **Provenance** | Where did this thing come from? | Unified Global Trace (UGT) |
| **Definition** | What does this thing actually do? | Operads, EIS, Governance |
| **Applicability** | Is this thing useful for the current demand? | Woland |

The walk-bundle schemas in §1–§5 remain valid as **capture/extraction records** for historical runs. The sections below define the target normalized model so the same operad can be discovered independently through many prompts without creating duplicate operads.

---

## 7. Object Roles and Canonical Owners

| Object | Function | Canonical Owner |
| --- | --- | --- |
| **Prompt** | A particular demand presented to a participant | Symbol Game |
| **Response** | A recorded answer to a particular invocation | Trace |
| **Operad** | Typed operation or composition law | Operads |
| **Skill** | Method for accomplishing a task, possibly using several operads | Operads |
| **Antibody** | Detects a specific epistemic failure | EIS |
| **Anti-skill** | Recognizes a defective reasoning procedure | EIS |
| **Rule** | Constraint on an allowed operation or transition (`antirule`: negative-constraint dual per Option A above) | Governance |
| **Helpful pattern** | Reusable pattern suggested by successful observations | Research and Trace |
| **Anti-pattern** | Reusable pattern suggested by failures | Research and Trace |
| **Receipt** | Evidence of what was actually checked or executed | Trace |
| **Narrative** | Human-readable account of the process | UNS |

Distinct conceptual roles do not require separate runtime implementations. An antibody may itself be implemented as an operadic operation:

$$
\text{Claim} \longrightarrow \text{Audit}.
$$

A skill may compose several operations, and a rule may constrain when that composition is admissible.

---

## 8. Three Distinct Identifiers: Identity, Version, and Birthplace

| Identifier | Purpose |
| --- | --- |
| `artifact_id` | Stable identity of a capability |
| `revision_digest` | Exact identity of its current immutable definition |
| `prompt_hash` | Identity of the prompt associated with its discovery or use |

### Example Definition (Operad)

```yaml
artifact_id: sg.frame_defect
kind: operad
revision: 1
revision_digest: sha256:...
signature:
  inputs:
    - frame
    - comparison
  output: defect
scope:
  requires: [...]
  preserves: [...]
  exclusions: [...]
implementation_ref: ...
verification_refs: [...]
```

### Example Provenance Event (Trace)

```yaml
event: artifact_discovered
artifact_id: sg.frame_defect
revision_digest: sha256:...
origin:
  walk: twoshipswalk4
  round: TR-001
  prompt_hash: sha256:...
  response_hash: sha256:...
```

When ten subsequent experiments discover or use the same capability, record ten trace relationships referencing the same `artifact_id` rather than copying the operad:

$$
P_1, P_2, \ldots, P_{10} \longrightarrow O_1.
$$

### Deduplication vs. Mathematical Equivalence

- **Byte-identical artifacts from different prompts:** a **deduplication** problem (same `revision_digest`, multiple `artifact_occurrence` rows).
- **Differently expressed artifacts implementing the same mathematics:** an **Aleph IR equivalence** problem.
- Identical hashes do not establish mathematical equivalence across distinct formulations, and semantic similarity does not establish equivalence.

---

## 9. Dynamic Applicability Routing via Woland

Skills and operads are not permanently bound to prompt families. Woland selects candidate capabilities dynamically against the current demand or decomposed subtask:

```text
Demand
  ↓
Aleph IR normalization and retrieval
  ↓
Subproblems and outstanding obstructions
  ↓
Woland selects candidate capabilities
  ↓
Signature and scope checks
  ↓
EIS and relevant governance gates
  ↓
Execution or typed refusal
  ↓
Receipt
```

Woland's selection is a **routing decision**; it does not by itself establish that a selected theorem or rule applies. A candidate-selection predicate takes the form:

$$
\operatorname{Applicable}(o, s, d) = \operatorname{Typed}(o, s) \land \operatorname{Guard}(o, s) \land \operatorname{Compatible}(o, d).
$$

This extends the existing operad system specification at [`atlas/ANA-005-OPERADS/docs/operad_system_specification.md`](../../../ANA-005-OPERADS/docs/operad_system_specification.md) (coloured planar multicategory, typed substitution, and receipt-bound replay) rather than creating a parallel system.

---

## 10. Two Ships Example as a Relational Graph

*Note: dispositions below are proposed from filenames and require inspection of the actual artifact definitions before consolidation.*

| Artifact | Proposed Disposition |
| --- | --- |
| `sg-w4-op-01-frame-defect` | Candidate reusable mathematical operation |
| `sg-w4-01-det-one-covariance` | Candidate antibody guarding against an insufficient covariance argument |
| `first-principles-sympy-frame-replay` | Executable verification skill |
| `verify-defined-compensator` | Rule requiring an explicit, inspectable compensator definition |
| `accept-refutation-without-definition-check` | Anti-skill identifying defective refutation |
| `hp-signed-det-and-deriv-mutations` | Helpful verification pattern |
| `ap-strawman-compensator` | Anti-pattern distilled from a failed comparison |
| `tr-001_record`, `raw`, `usage` | Historical execution evidence |
| `response_tr-001` | Recorded response |
| `prompt_tr-004` | Subsequent demand in the same genealogy |

Instead of ten independent mechanisms, these form one small relational graph:

```text
Frame Defect Operad
  ├── verified by → SymPy Replay Skill
  ├── constrained by → Defined Compensator Rule
  ├── challenged by → Covariance Antibody
  └── evidenced by → TR-001 Trace
```

---

## 11. Active Catalog Lifecycle and Historical Garbage Collection

### Lifecycle States

| Status | Meaning |
| --- | --- |
| `observed` | Extracted from a run |
| `candidate` | Expressed as a potentially reusable definition |
| `typed` | Signature and scope established |
| `bound` | Connected to an actual implementation |
| `tested` | Verification exists against the exact `revision_digest` |
| `admitted` | Available under the applicable governance terms |
| `retired` | Excluded from active routing |

Only artifacts meeting the relevant runtime admission requirements enter the executable catalog. Everything else remains mining material rather than something Woland loads blindly. This aligns with the existing EIS provenance policy at [`omega_engine/moscow/eis/antiskills/PROVENANCE.md`](../../../../omega_engine/moscow/eis/antiskills/PROVENANCE.md):

```text
Correction episode → candidate invariant → held-out evaluation → explicit admission
```

### Historical Garbage Collection Policy

| Historical Material | Action |
| --- | --- |
| Exact duplicates | Deduplicate automatically |
| Different names for an established operation | Retain aliases and provenance |
| Strong mathematical result with no implementation | Preserve as `candidate` |
| Interesting but unverified conjecture | Archive |
| Demonstrably defective operation | Retire; preserve its counterexample if useful |
| Vague LLM-generated operad with no defined inputs, outputs, or laws | Remove from active collection |
| Obsolete implementation with no remaining consumers | Remove after custody check |

Original documents stay preserved in a pinned Git archival snapshot. Inactive debris is removed from live routing without spending frontier-model calls reviewing every historical operad; individual artifacts can be recovered when a future demand makes them relevant.

---

## 12. Canonical Repository Placement and Storage Reuse

```text
omega_engine/
  os/                   Storage, execution, effects
  moscow/
    woland/             Routing and orchestration
    symbol_game/        Demands, rewriting, continuation
    operads/            Reusable typed capabilities
    eis/                Epistemic failure detection
    govt/               Rules and admission
```

- **Aleph IR** indexes definitions and their mathematical relationships.
- **UGT** records occurrence, discovery, and execution.
- **UNS** renders the human-readable research narrative.
- No component needs its own copy of the entire knowledge estate.
- Investigate reusing the existing content-addressed storage and SQLite-backed task boundary documented in [`omega_engine/os/README.md`](../../../../omega_engine/os/README.md) rather than introducing another storage system.

---

## 13. Minimal Normalized Relational Model

| Relation | Purpose |
| --- | --- |
| `artifact` | Stable capability identity (`artifact_id`) |
| `artifact_revision` | Immutable, versioned definition (`revision_digest`) |
| `artifact_relation` | Dependencies, opposition, composition, equivalence |
| `artifact_occurrence` | Connections to prompts, responses, and traces |
| `artifact_evidence` | Proofs, checkers, counterexamples, and receipts |
| `artifact_usage` | Actual selections and outcomes |

Admission stays in the existing governance system with a searchable projection across these relations. The core link is many-to-many:

$$
\text{Prompts} \longleftrightarrow \text{Artifacts}.
$$

This replaces embedding the complete genealogy inside each operad JSON and supports queries such as:

- Which operations have solved problems with this signature?
- Which antibodies protect this operation?
- Which evidence survives a change of presentation?
- Which skills repeatedly fail on this class of demand?
- Which definitions are equivalent but expressed differently?
- Can this demand be answered by an existing exact computation instead of another LLM call?

---

## 14. Four-Sprint Implementation Plan and Open Mathematical Question

| Sprint | Deliverable | Stop Condition |
| --- | --- | --- |
| **1 — Inventory** | Agree on artifact identity, kinds, existing schemas, and canonical owners | No new parallel registries |
| **2 — Consolidation** | Classify historical artifacts and deduplicate exact copies | Unique evidence preserved; inactive debris removed from routing |
| **3 — Binding** | Connect Symbol Game runs, artifact revisions, and UGT occurrences | One experiment can discover, retrieve, and reuse an artifact |
| **4 — Woland routing** | Select capabilities dynamically using Aleph IR and typed demands | Demonstrate reuse on an unseen problem |

For Sprint 4, test a capability discovered in Two Ships on an **unrelated finite algebra problem** rather than repeating Two Ships runs.

### Demand-Relative Compression Question

Given a historical problem $P$, its representation $R$, and an operad $O$ discovered while solving it, what is the least structure that must be retained for $O$ to remain applicable to new demands?

$$
(P, R, O) \longrightarrow O_{\min}.
$$

The aim is to forget the accidental circumstances of discovery while preserving the mathematical operation and the conditions that make it valid — a direct application of Projection Obstruction, Aleph IR, and Lift/Forget demand-relative compression.

---

### Change & Scope Envelope (2027-01-02 Update)

- **Supports:** Documents the target architectural separation of provenance (`prompt_hash`), definition (`artifact_id`, `revision_digest`), and applicability (Woland dynamic routing) alongside the preserved historical walk-bundle schemas (§1–§5).
- **Does not support:** Schema migration, deduplication, database creation, or runtime Woland routing implementation — none has been executed by this documentation edit.
- **Narrowest defensible claim:** Specification update (`AuthorityEffect: None`) aligning canonical artifact definitions with existing `atlas/ANA-005-OPERADS`, `omega_engine/moscow/eis/antiskills/PROVENANCE.md`, and `omega_engine/os/README.md` boundaries.
- **Next test needed:** Execute Sprint 1 (inventory and inspect actual Two Ships artifact definitions against the proposed `artifact_id` / `revision_digest` / `artifact_occurrence` schema without adding parallel registries).

---

## 15. Encyclopedia Member Convention (`enc`) and Golden Artifact Index

Members of the Moscow Codex encyclopedia live under `atlas/ANA-002-MOSCOW/.codex/encyclopedia/` using the **`enc`** prefix and code:

| Field | Convention |
| --- | --- |
| Directory | `atlas/ANA-002-MOSCOW/.codex/encyclopedia/` |
| Filename | `enc_<slug>.md` (or `.json` / `.yaml` for structured indexes) |
| Artifact ID | `enc.<slug>` |
| Kind | `encyclopedia_entry` |
| Authority | `AuthorityEffect: None` |

### Linked Golden `v0` Artifacts

| Domain Folder | Member(s) |
| --- | --- |
| `encyclopedia/` | [`enc_moscow_codex.md`](enc_moscow_codex.md) (`enc.moscow_codex`, this document) |
| `eis/` | [`antibody_golden_v0.json`](../eis/antibody_golden_v0.json), [`antiskill_golden_v0.json`](../eis/antiskill_golden_v0.json) |
| `operad/` | [`operad_golden_v0.json`](../operad/operad_golden_v0.json), [`skill_golden_v0.json`](../operad/skill_golden_v0.json) |
| `symbol_game/` | [`prompt_golden_v0.yaml`](../symbol_game/prompt_golden_v0.yaml), [`the_symbol_game_codex.md`](../symbol_game/the_symbol_game_codex.md) |
| `trace/` | [`response_golden_v0.yaml`](../trace/response_golden_v0.yaml), [`receipt_golden_v0.json`](../trace/receipt_golden_v0.json), historical UTS: [`unified_trace_system_v0.md`](../trace/historical/unified_trace_system_v0.md) (+ `sg0_walks_trace.jsonl`, `unified_oe_trace_v0.jsonl`, 106 `.traces/`) |
| `govt/` | [`rule_golden_v0.json`](../govt/rule_golden_v0.json), [`antirule_golden_v0.json`](../govt/antirule_golden_v0.json) |
| `research/` | [`helpful_pattern_golden_v0.json`](../research/helpful_pattern_golden_v0.json), [`anti_pattern_golden_v0.json`](../research/anti_pattern_golden_v0.json) |
| `woland/` | [`routing_decision_golden_v0.json`](../woland/routing_decision_golden_v0.json) |
| `pciv/` | [`lineage_golden_v0.json`](../pciv/lineage_golden_v0.json) |
| `uns/` | [`narrative_golden_v0.md`](../uns/narrative_golden_v0.md), historical UNS: [`unified_narrative_system_v0.md`](../uns/historical/unified_narrative_system_v0.md), [`uns_v1_research.md`](../uns/historical/uns_v1_research.md) (+ 202 `.narratives/`) |
| `unv/` | [`unv/`](../unv/.gitkeep) (moved from `universal_novella/`) |
| `ddc/` | [`ddc_story.md`](../ddc/ddc_story.md), [`ddc_alphabet_v0.json`](../ddc/ddc_alphabet_v0.json), 8 letter files (`ddc_01_e`–`ddc_08_t`) |
