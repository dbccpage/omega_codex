# Moscow ("Anomalon") Phase 1 Architecture Index

> **Canonical Operads Consolidation:** The single canonical documentation folder for Moscow and Woland swarm operads is [`moscow/operads/README.md`](moscow/operads/README.md), paired with the canonical operads paper [`../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md). Existing Phase 1 files remain preserved in place.

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Observed Commits:** `omega_codex_1@0f84e12180`, `anomalon@5b766e181b8d00f8dcfd88a8e36a2a45ca412497` (`#1790`), `code/rust/anomalon/inventory.tsv` SHA-256 baseline.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This index has force only on its declared inspection **terms** (`holds_on`: direct read-only inspection of `c:\Users\a343o\source\repos\omega_codex_1` — specifically `experiments/pfp/`, `experiments/pfp/docs/`, `experiments/woland/`, `education/anomalon/`, `code/rust/Cargo.toml`, `code/rust/protocol/`, `code/rust/runtime/`, `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/`, `code/rust/checks/checks_g09/` — and sibling `C:\Users\a343o\source\repos\anomalon` at `5b766e181b8d00f8dcfd88a8e36a2a45ca412497` [`origin/main` `#1790`, `2026-12-08T00:43:21Z`, superseding the Stage-1 baseline commit `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` on branch `fix/reconcile-local-wip-security-ea049b0a`]; `supplies_terms`: Phase 1 wrapper scaffolding, system map, Woland Retinue v0.1 outline, external opposition review & design file YAML map, Rust copy inventory pointers, and Phase 2 decomposition design). Phase 1 performs zero decomposition of `experiments/pfp/` or `experiments/woland/` and wires zero crates from `code/rust/anomalon/` into `code/rust/Cargo.toml`.

---

## 1. Purpose & Phase 1 Scope ("Moscow")

**"Moscow"** is the Phase 1 architectural wrapper under `experiments/anomalon/` unifying seven coupled components across the `omega_codex_1` and `[EXTERNAL_ANOMALON]` (`C:\Users\a343o\source\repos\anomalon`) estates: `woland`, `pfp`, `operads`, `pciv`, `eis`, `cog_ops`, and `operating_system`.

Phase 1 delivers four bounded outputs:
1. **Top-level architecture & Phase 2 plan:** This index, [MOSCOW_SYSTEM_MAP.md](MOSCOW_SYSTEM_MAP.md), [WOLAND_RETINUE_V01_OUTLINE.md](WOLAND_RETINUE_V01_OUTLINE.md), and [PHASE2_RESEARCH_DESIGN.md](PHASE2_RESEARCH_DESIGN.md).
2. **Seven component design documents:** `DESIGN.md` specifications inside `experiments/anomalon/woland/`, `experiments/anomalon/pfp/`, `experiments/anomalon/operads/`, `experiments/anomalon/pciv/`, `experiments/anomalon/eis/`, `experiments/anomalon/cog_ops/`, and `experiments/anomalon/operating_system/`.
3. **As-is missing Rust copy & inventory:** Unwired Rust crates, missing matched-crate files, workspace tests, and Swarm3 archival pilots copied from `[EXTERNAL_ANOMALON]` into `code/rust/anomalon/`, indexed in [RUST_COPY_INVENTORY.md](../../code/rust/anomalon/RUST_COPY_INVENTORY.md) and [inventory.tsv](../../code/rust/anomalon/inventory.tsv).
4. **Source integrity preservation:** Zero modifications to `experiments/pfp/`, `experiments/woland/`, `education/anomalon/`, `code/rust/Cargo.toml`, `code/rust/Cargo.lock`, existing `code/rust/` crates outside `code/rust/anomalon/`, or `C:\Users\a343o\source\repos\anomalon`.

---

## 2. Deliverable Directory & Navigation

### 2.1 Top-Level Moscow Architecture Documents (`experiments/anomalon/`)

| Document | Link | Primary Contents |
|---|---|---|
| `experiments/anomalon/README.md` | [README.md](README.md) | Phase 1 wrapper index, Three-World reconciliation summary, `education/anomalon/` rename note, and retired stale assumptions (`CHAL-01`–`CHAL-12`). |
| `experiments/anomalon/MOSCOW_SYSTEM_MAP.md` | [MOSCOW_SYSTEM_MAP.md](MOSCOW_SYSTEM_MAP.md) | 7-component architecture map across Worlds A/B/C and explicit end-to-end call-chain trace of where Woland plugs into PFP for LLM communication. |
| `experiments/anomalon/moscow/WOLAND_RETINUE_V01_OUTLINE.md` | [moscow/WOLAND_RETINUE_V01_OUTLINE.md](moscow/WOLAND_RETINUE_V01_OUTLINE.md) | Woland Retinue Agentic Swarm v0.1 outline and target `woland.exe` standalone Rust manager architecture across 6 consolidation pillars. |
| `experiments/anomalon/PHASE2_RESEARCH_DESIGN.md` | [PHASE2_RESEARCH_DESIGN.md](PHASE2_RESEARCH_DESIGN.md) | Team-ready Phase 2 research charters, de-waterfalled Wave 0 (`wave0_spine_lock.json`), disjoint ownership matrix, falsifiable `RQ-*` questions, and Tier 1/Tier 2 empirical gating. |
| `experiments/anomalon/EXTERNAL_OPPOSITION_REVIEW.md` | [EXTERNAL_OPPOSITION_REVIEW.md](EXTERNAL_OPPOSITION_REVIEW.md) | External adversarial review panel (`fugu-max` across 11/11 files, `nvidia/nemotron-3-ultra-550b-a55b` on OpenRouter free & NIM, `nvidia/nemotron-3.5-lightning:free`, plus `fugu-ultra-v2.0` timeout receipts) and `OPP-01`–`OPP-11` / `OPP-R1`–`OPP-R4` dispositions. |
| `experiments/anomalon/DESIGN_FILE_MAP.yaml` | [DESIGN_FILE_MAP.yaml](DESIGN_FILE_MAP.yaml) | Machine-parseable YAML inventory of all Moscow plans, component `DESIGN.md` specs, `code/rust/anomalon/` manifests, and upstream `experiments/pfp/docs/` specs by name, location, and summary. |

### 2.2 Seven Moscow Component Folders (`experiments/anomalon/`)

| Component | Design Doc | World B (`code/rust/`) Counterparts | World C (`[EXTERNAL_ANOMALON]`) Package Root | Education Hub (`education/anomalon/`) |
|---|---|---|---|---|
| **Woland (`woland`)** | [moscow/woland_v0001/DESIGN.md](moscow/woland_v0001/DESIGN.md) | `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/`, `code/rust/checks/checks_g09/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\` | `education/anomalon/005_oewoland/` |
| **PFP (`pfp`)** | [pfp/DESIGN.md](pfp/DESIGN.md) | `code/rust/runtime/symbol_host_runtime/`, `code/rust/protocol/pfp_operads/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\` | `education/anomalon/000_oepfp/` |
| **Operads (`operads`)** | [operads/DESIGN.md](operads/DESIGN.md) | `code/rust/protocol/operad_canon/`, `code/rust/protocol/operads/`, `code/rust/protocol/pfp_operads/`, `code/rust/protocol/obstruction_transfer/`, `code/rust/math/operad_theory/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_operad_canon\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_operads\` | `education/anomalon/002_oeop/` |
| **PCIV (`pciv`)** | [pciv/DESIGN.md](pciv/DESIGN.md) | `code/rust/protocol/prompt_civilization/` (aliased `engine_prompt_evolution` in `code/rust/Cargo.toml`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_prompt_civilization\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_prompt_civilization\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_prompt_workbench\` | `education/anomalon/004_oepciv/` |
| **EIS (`eis`)** | [eis/DESIGN.md](eis/DESIGN.md) | `code/rust/protocol/epistemic_immune_system/`, `code/rust/protocol/pfp_immune/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_epistemic_immune_system\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_immune\` | `education/anomalon/003_oeeis/` |
| **Cognitive Operations (`cog_ops`)** | [cog_ops/DESIGN.md](cog_ops/DESIGN.md) | `[NONE_DIRECT]` (related checks in `code/rust/cognitive_warfare/` and `code/rust/core/contracts/enforcement_governance_woland.rs`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\` | `education/anomalon/006_oecogops/` |
| **Operating System (`operating_system`)** | [operating_system/DESIGN.md](operating_system/DESIGN.md) | `code/rust/protocol/sandbox/`, `code/rust/protocol/intelligence/`, `code/rust/runtime/symbol_host_runtime/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_intelligence\` | `education/anomalon/008_oeos/` |

### 2.3 Rust Copy Artifacts (`code/rust/anomalon/`)

| Artifact | Link | Role |
|---|---|---|
| `code/rust/anomalon/RUST_COPY_INVENTORY.md` | [RUST_COPY_INVENTORY.md](../../code/rust/anomalon/RUST_COPY_INVENTORY.md) | Human-readable mapping of every copied crate, matched-crate missing file, test tree, and Swarm3 pilot snapshot from `C:\Users\a343o\source\repos\anomalon` into `code/rust/anomalon/`. |
| `code/rust/anomalon/inventory.tsv` | [inventory.tsv](../../code/rust/anomalon/inventory.tsv) | Machine-checkable TSV (`source_rel_path`, `dest_rel_path`, `category`, `sha256`, `bytes`) covering all copied files. Not wired into `code/rust/Cargo.toml`. |

---

## 3. Three-World Reconciliation Summary & `education/anomalon/` Rename Note

Following [experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md](../pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md) and [experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md](../pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md), Moscow documentation separates **three distinct code worlds** on disk rather than treating external Anomalon prose as live `omega_codex_1` state:

1. **World A (`experiments/pfp/` + `experiments/woland/` in `omega_codex_1`):**
   - `experiments/pfp/` contains `18` top-level directories and `0` top-level files (`35,409` files total), including the dual-origin `experiments/pfp/operads/`, `experiments/pfp/eis/`, and `experiments/pfp/pciv/` overlays (`omega_codex` `v0.0` slices overlaid onto deposited `proposal_fidelity_protocol_pfp` trees), `experiments/pfp/workflows/` (`wf01_typed_answer/` through `wf57_host_tested_patch_repair/`), `experiments/pfp/pfp/workflows/` (`wf0001/`–`wf0005/`), `experiments/pfp/pfp_core/workflow_families/` (`36` `HostedFamily` + `3` CLI + `9` Python `WorkflowFamily` = `48` total), `experiments/pfp/plans/` (`17` files: `4` `KEPT`, `11` `EXPANDED/UPDATED`, `2` `REJECTED`), `experiments/pfp/pfp_data/` (`35` files: `7` `KEPT`, `9` `EXPANDED/UPDATED`, `19` `REJECTED`), `experiments/pfp/ops/adversary/`, and `experiments/pfp/docs/` (`9` canonical review/expansion docs).
   - `experiments/woland/` contains `38` files (`11` root reviews + `12` specs in `experiments/woland/design/` + `15` archived V0.0RC files in `experiments/woland/_archive/` measuring `372,512` bytes on disk under CRLF checkout rather than `364,086` bytes).
2. **World B (Live `code/rust/` in `omega_codex_1`):**
   - Active Cargo workspace (`code/rust/Cargo.toml`: `81` raw `members` lines expanding to `92` workspace packages; `106` `Cargo.toml` manifests on disk excluding `target/`), including `code/rust/protocol/` (`9` crates: `epistemic_immune_system`, `intelligence`, `obstruction_transfer`, `operad_canon`, `operads`, `pfp_immune`, `pfp_operads` with `42` `wf*` modules, `prompt_civilization`, `sandbox` fail-closed with `IsolationUnavailable` on both POSIX and Windows), `code/rust/runtime/` (`5` crates including `code/rust/runtime/symbol_host_runtime/` with `72` `.rs` / `81` total files), `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/`, and `code/rust/checks/checks_g09/`.
   - Live defects verified on disk (`CHAL-06`, `CHAL-09`, `CHAL-12`): `code/rust/runtime/symbol_host_runtime/operand.rs` lines `122`–`135` silent `continue;`; `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs` `.parse::<f64>()` and `code/rust/runtime/symbol_host_runtime/driver.rs` `as f64` (`OBS-09`) plus `"RED"`/`"BLUE"`/`"RED_BLUE"` vs `"Open"`/`"Closed"`/`"Exact"` colour mismatch; `code/rust/runtime/symbol_host_runtime/lean_verify.rs` lacking `#1778` `MANDATORY_FORBIDDEN_CONSTRUCTS`; and Signal-2-alone `HOLD_OR_REPAIR` / `DEFENSIVE_LOCKDOWN` drift across `code/rust/protocol/pfp_immune/main.rs` and `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs`.
3. **World C (`[EXTERNAL_ANOMALON]` at `C:\Users\a343o\source\repos\anomalon`):**
   - Local checkout updated during Phase 1 to commit `5b766e181b8d00f8dcfd88a8e36a2a45ca412497` (`origin/main` `#1790`, `2026-12-08T00:43:21Z`, superseding Stage-1 baseline commit `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` on branch `fix/reconcile-local-wip-security-ea049b0a`). The copied Rust snapshot under `code/rust/anomalon/` (`1,274` total files, `1,161` `.rs` files, `47,368,897` bytes per `code/rust/anomalon/RUST_COPY_INVENTORY.md`) comes from `5b766e181b8d00f8dcfd88a8e36a2a45ca412497`. Hosts `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\Cargo.toml` (`57` member crates + `Cargo.toml` = `58` manifests; `13` non-test crates absent from World B incl. `omega_woland`, `omega_symbol_game`, `omega_woland_bench`, `omega_prompt_workbench`, `omega_context_verify`, `alpha_engine`), plus the `7` Python component packages (`omega_engine_pfp/`, `omega_engine_woland/`, `omega_engine_operating_system/`, `omega_engine_operads/`, `omega_engine_prompt_civilization/`, `omega_engine_epistemic_immune_system/`, `omega_engine_cognitive_operations/`).

### Explicit Rename Note (`education/anomalon/`) & Retired Stale Paths

- **`education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]` -> `education/anomalon/`:** The ten numbered Anomalon documentation packages cited as `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]` in `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md` through `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md` (and earlier as `education/9_omega_engine_documentation/` `[HISTORICAL_PATH_MOVED]`) now reside on disk at `education/anomalon/`:
  - `education/anomalon/000_oepfp/` (`004. Proposal Fidelity Protocol (PFP) & The Symbol Game`)
  - `education/anomalon/001_oelggr/` (`007_oelggr: Local Green, Global Red (OELGGR)`)
  - `education/anomalon/002_oeop/` (`008_oeop: Engine Operads (OEOP)`)
  - `education/anomalon/003_oeeis/` (`009_oeeis: Epistemic Immune System & Threat Elimination Architecture (OEEIS)`)
  - `education/anomalon/004_oepciv/` (`010_oepciv: Prompt Civilization & Lamarckian Evolution (OEPCIV)`)
  - `education/anomalon/005_oewoland/` (`011_oewoland: Omega Engine Agentic Woland Swarm Design Index`)
  - `education/anomalon/006_oecogops/` (`012_oecogops: Epistemic Cognitive Operations & Autonomous Swarm Deliberation`)
  - `education/anomalon/007_oegov/` (`013_oegov: Governance curriculum`)
  - `education/anomalon/008_oeos/` (`018_oeos: Host Operating System Kernel, CAS Vaults, and Append-Only Event Streams`)
  - `education/anomalon/009_oeops/` (`019_oeops: Operations Estate, CI/CD Verification & Skill Operad Engine`)
- **Retired Absent/Moved Paths (Tracked from `CHAL-01`–`CHAL-12`):** `experiments/pfp/README.md` `[ABSENT_ON_DISK]`, `experiments/pfp/IMPORT.md` `[ABSENT_ON_DISK]`, `experiments/pfp/SCORING.md` `[ABSENT_ON_DISK]`, `experiments/pfp/actors/` `[ABSENT_ON_DISK]`, `experiments/pfp/institutions/` `[ABSENT_ON_DISK]`, `experiments/pfp/lean4/PfpKernel.lean` `[ABSENT_ON_DISK]`, `experiments/pfp/eis/lean4/` `[ABSENT_ON_DISK]`, `experiments/pfp/eis/code/rust/` `[ABSENT_ON_DISK]`, `experiments/pfp/pciv/lean4/` `[ABSENT_ON_DISK]`, `experiments/pfp/pciv/code/` `[ABSENT_ON_DISK]`, `dag/derivations_dag.json` `[ABSENT_ON_DISK]` (live repo root holds singular `dag/derivation_dag.json`), and `dag/benchmark/` `[HISTORICAL_PATH_MOVED]` (moved to `experiments/pfp/workflows/wf52_finite_qm_benchmark/`).

---

## 4. Upstream Reference Indexes

- PFP & Pillar Canonical Docs (`experiments/pfp/docs/`): [experiments/pfp/docs/README.md](../pfp/docs/README.md)
- Woland Review & Recomposition Blueprint (`experiments/woland/`): [experiments/woland/00_INDEX.md](../woland/00_INDEX.md) and [experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md)

---

## 5. Claim Hygiene Summary

1. **What this supports:** An accurate Phase 1 navigation index for `experiments/anomalon/` and `code/rust/anomalon/`, reconciling World A (`experiments/pfp/`, `experiments/woland/`), World B (`code/rust/`), World C (`C:\Users\a343o\source\repos\anomalon`), and the `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]` -> `education/anomalon/` directory rename without mutating any pre-existing files.
2. **What it does not support:** Compilation or runtime test status of `code/rust/` or `code/rust/anomalon/`, empirical effectiveness of PFP/EIS/PCIV/Woland workflows, or automated promotion authority (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, all Moscow Phase 1 wrapper directories, architecture specs, Rust copy manifests, and `education/anomalon/` hubs are mapped cleanly to verified disk paths while keeping `experiments/pfp/`, `experiments/woland/`, `code/rust/Cargo.toml`, and `C:\Users\a343o\source\repos\anomalon` intact.
4. **Next test needed:** Run YAML & Markdown link/hygiene validation on [DESIGN_FILE_MAP.yaml](DESIGN_FILE_MAP.yaml) and all `13` Markdown deliverables in `experiments/anomalon/`, verify `code/rust/anomalon/inventory.tsv` SHA-256 parity (`1,274/1,274`), and proceed to Phase 2 Wave 0 (`wave0_spine_lock.json`).
