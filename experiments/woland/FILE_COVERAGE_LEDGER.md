# FILE_COVERAGE_LEDGER — 100% Machine-Verifiable Coverage Ledger

**AuthorityEffect:** None.  
**Review Date:** 2026-12-06  
**Scope:** Machine-verifiable coverage ledger mapping 100% of the inspected files and subsystems across `omega_engine_woland/`, `omega_engine/crates_rs/`, `omega_engine_pfp/`, `omega_engine_epistemic_immune_system/`, `omega_engine_prompt_civilization/`, [experiments/pfp/](../pfp/README.md), `[LOCAL_WIP]` diffs, and frozen [./_archive/](./_archive/) to their covering review documents (`00`–`08`, `90`).

---

## Coverage Summary Matrix

| Estate / Baseline | Verified Count | Verbatim Paths in Ledger | Explicit Series / Directory Accounting | Covering Review Document(s) |
|---|---:|---:|---|---|
| `omega_engine_woland/` (`[MAIN_ea049b0a]`) | **938** | **938** (`100%`) | `0` (all 938 verbatim) | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) (`237`), [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) (`138`), [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) (`183`), [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) (`380`) |
| `omega_engine/crates_rs/` (`[MAIN_ea049b0a]`) | **56 / 56** in-scope crates + **57** in-scope `tests/` subdirs (`4,049` in-scope files; **1,603** manifest files) | **1,603** (`100%` of `crates_rs_related.txt`) + **5** workspace/test root files | **24** additional in-scope crates (`979` crate files) + **57** in-scope `tests/` subdirs (`1,462` test files) inventoried verbatim in `05` & `06`; **3** excluded scaffolds (`153` crate + `3` test = `156` files) noted | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) (`12` crates + `18` `tests/` dirs), [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) (`44` crates + `39` in-scope `tests/` dirs + `3` excluded scaffolds) |
| `omega_engine_pfp/` (`[MAIN_ea049b0a]`) | **2,812** manifest (`1,829` core + `983` `level_engine`) / **11,557** total disk files | **1,635** (`1,519` core distinct + `113` `level_engine` distinct + `3` `lifts/`) | Homogeneous series with exact counts (`stage_000`–`stage_100` [`101`], `mss-000`–`mss-100` [`101`], `reach/data/v1/receipts/` [`108`], `level_engine/adapters/` [`108`], `v1/bindings/adapters/` [`108`], `level_engine/payload/` [`327` manifest / `651` disk], `v1/payload/` [`327` manifest / `703` disk]) + non-manifest directory accounting (`8,745`) | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) (`§ 3.1`–`§ 3.5`, `§ 5.1`) |
| `omega_engine_epistemic_immune_system/` (`[MAIN_ea049b0a]`) | **289** | **289** (`100%`) | `0` (all 289 verbatim) | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) (`§ 3.6`, `§ 5.2`) |
| `omega_engine_prompt_civilization/` (`[MAIN_ea049b0a]`) | **157** | **157** (`100%`) | `0` (all 157 verbatim) | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) (`§ 3.7`, `§ 5.3`) |
| [experiments/pfp/](../pfp/README.md) (`[CODEX_d8260ceb]`) | **35,956** (`wf01`–`wf57`, `22` subdirs + `13` root files) | **13** root files + **57** `wf01`–`wf57` dirs + **22** top-level dirs | Subsystem & workflow directory accounting summing to `35,956` | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) (`§ 2`–`§ 6`, `§ 8.1`–`§ 8.2`) |
| `[LOCAL_WIP]` (`ac437050` + dirty tree) | **33** in-scope (`32` tracked diffs + `1` untracked test; `69` total porcelain items) | **33** in-scope verbatim | `36` non-review-scope dirty items summarized by directory | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md)–[06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md), [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md), [90](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| [./_archive/](./_archive/) (`[FROZEN_V0.0RC]`) | **15** (`364,086` bytes) | **15** (`100%`) | `0` (all 15 verbatim, frozen read-only) | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |

---

## 1. `omega_engine_woland/` (`938 / 938` Files Verbatim)

Source manifest: `omega_engine_woland_all.txt` (`anomalon` `main` @ `ea049b0a`, **938** files: **237** in [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md), **138** in [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md), **183** in [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md), and **380** in [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md)).

| # | File Path (`anomalon`) | Covering Document | Section(s) |
|---:|---|---|---|
| 1 | `omega_engine_woland/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 2 | `omega_engine_woland/_fixtures/graph/triangle_repair.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 3 | `omega_engine_woland/config/scene_plan_example.json` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 4 | `omega_engine_woland/config/seat_routing_v1.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 5 | `omega_engine_woland/config/software_gate_scope_v1.json` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 6 | `omega_engine_woland/config/teamwork_finding_adjudication_cases_v1.json` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 7 | `omega_engine_woland/config/teamwork_finding_scope_cases_v1.json` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 8 | `omega_engine_woland/context.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 9 | `omega_engine_woland/controllers/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 10 | `omega_engine_woland/controllers/woland_bout_controller.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 11 | `omega_engine_woland/controllers/woland_controller.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 12 | `omega_engine_woland/documentation/absorbed_swarm_experiments.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 13 | `omega_engine_woland/documentation/archive_recovery_custody.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 14 | `omega_engine_woland/documentation/checked_task_reuse.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 15 | `omega_engine_woland/documentation/formal_operad_contract.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 16 | `omega_engine_woland/documentation/live_cli.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 17 | `omega_engine_woland/documentation/native_model_correspondence.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 18 | `omega_engine_woland/documentation/native_report_operation.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 19 | `omega_engine_woland/documentation/native_transfer_custody.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 20 | `omega_engine_woland/documentation/omega_swarm_charter.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 21 | `omega_engine_woland/documentation/preregistration_sign_gauge_v1.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 22 | `omega_engine_woland/documentation/prompt_geometry.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 23 | `omega_engine_woland/documentation/providers_repair_notes.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 24 | `omega_engine_woland/documentation/recursive_digestion_source_notes.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 25 | `omega_engine_woland/documentation/resource_observation.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 26 | `omega_engine_woland/documentation/retinue_gate_integration.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 27 | `omega_engine_woland/documentation/seat_cover_correspondence.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 28 | `omega_engine_woland/documentation/shared_teamwork.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 29 | `omega_engine_woland/documentation/swarm_rc_scope.json` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 30 | `omega_engine_woland/documentation/teamwork_upgrade_source_notes.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 31 | `omega_engine_woland/documentation/wire_pair_contracts.v1.json` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 32 | `omega_engine_woland/domain/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 33 | `omega_engine_woland/domain/ast_lint.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 34 | `omega_engine_woland/domain/bout_journal.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 35 | `omega_engine_woland/domain/canonical.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 36 | `omega_engine_woland/domain/checked_reuse.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 37 | `omega_engine_woland/domain/circuit.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 38 | `omega_engine_woland/domain/coda_refusal.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 39 | `omega_engine_woland/domain/cognitive_screen.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 40 | `omega_engine_woland/domain/connection.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 41 | `omega_engine_woland/domain/contracts/__init__.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 42 | `omega_engine_woland/domain/contracts/gate_contracts.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 43 | `omega_engine_woland/domain/contracts/gate_occurrences.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 44 | `omega_engine_woland/domain/contracts/session_rewrite.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 45 | `omega_engine_woland/domain/council_notice.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 46 | `omega_engine_woland/domain/ddc_program.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 47 | `omega_engine_woland/domain/debate/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 48 | `omega_engine_woland/domain/debate/hella.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 49 | `omega_engine_woland/domain/debate/koroviev.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 50 | `omega_engine_woland/domain/domain_laws.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 51 | `omega_engine_woland/domain/estate_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 52 | `omega_engine_woland/domain/evaluation.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 53 | `omega_engine_woland/domain/evidence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 54 | `omega_engine_woland/domain/fixture_input_context.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 55 | `omega_engine_woland/domain/genealogy.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 56 | `omega_engine_woland/domain/graph_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 57 | `omega_engine_woland/domain/graph_task.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 58 | `omega_engine_woland/domain/instruction_ingress.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 59 | `omega_engine_woland/domain/intelligence_digestion/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 60 | `omega_engine_woland/domain/intelligence_digestion/omc_dag_models.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 61 | `omega_engine_woland/domain/intelligence_digestion/paper_review_models.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 62 | `omega_engine_woland/domain/intelligence_digestion/ports.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 63 | `omega_engine_woland/domain/intelligence_mining.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 64 | `omega_engine_woland/domain/intergates/__init__.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 65 | `omega_engine_woland/domain/intergates/cogwar_shield.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 66 | `omega_engine_woland/domain/intergates/evaluator.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 67 | `omega_engine_woland/domain/intergates/intergate_loader.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 68 | `omega_engine_woland/domain/intergates/models.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 69 | `omega_engine_woland/domain/intergates/payload_contract.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.2, § 4 |
| 70 | `omega_engine_woland/domain/legacy_bout_wire.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 71 | `omega_engine_woland/domain/models.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 72 | `omega_engine_woland/domain/native.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 (also cited in [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) § 3.1) |
| 73 | `omega_engine_woland/domain/native_gate_check.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 74 | `omega_engine_woland/domain/network.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 75 | `omega_engine_woland/domain/omc_intake.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 76 | `omega_engine_woland/domain/packets.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 77 | `omega_engine_woland/domain/ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 78 | `omega_engine_woland/domain/projection.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 79 | `omega_engine_woland/domain/prompt_family.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 80 | `omega_engine_woland/domain/providers/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 81 | `omega_engine_woland/domain/providers/allowlist.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 82 | `omega_engine_woland/domain/providers/attempt.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 83 | `omega_engine_woland/domain/providers/budget.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 84 | `omega_engine_woland/domain/providers/ledger.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 85 | `omega_engine_woland/domain/providers/model_registry.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 86 | `omega_engine_woland/domain/providers/ports.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 87 | `omega_engine_woland/domain/providers/scripted_wave_transport.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 88 | `omega_engine_woland/domain/providers/types.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 89 | `omega_engine_woland/domain/qa_evidence/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 90 | `omega_engine_woland/domain/qa_evidence/factory.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 91 | `omega_engine_woland/domain/qa_evidence/qa_receipt.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 92 | `omega_engine_woland/domain/report_operation_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 93 | `omega_engine_woland/domain/research/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 94 | `omega_engine_woland/domain/research/authorization.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 95 | `omega_engine_woland/domain/research/claim_ir.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 96 | `omega_engine_woland/domain/research/claim_node.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 97 | `omega_engine_woland/domain/research/code_plan.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 98 | `omega_engine_woland/domain/research/dispatch_profile.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 99 | `omega_engine_woland/domain/research/enums.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 100 | `omega_engine_woland/domain/research/errors.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 101 | `omega_engine_woland/domain/research/job.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 102 | `omega_engine_woland/domain/research/literature_receipt.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 103 | `omega_engine_woland/domain/research/math_skeleton.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 104 | `omega_engine_woland/domain/research/obligation_node.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 105 | `omega_engine_woland/domain/research/paper_run_graph.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 106 | `omega_engine_woland/domain/research/program_profile.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 107 | `omega_engine_woland/domain/research/protocols.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 108 | `omega_engine_woland/domain/research/run_plan.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 109 | `omega_engine_woland/domain/research/stage_spec.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 110 | `omega_engine_woland/domain/research/transition_event.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 111 | `omega_engine_woland/domain/research_swarm/models.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 112 | `omega_engine_woland/domain/research_swarm/ports.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 113 | `omega_engine_woland/domain/researcher/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 114 | `omega_engine_woland/domain/researcher/models.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 115 | `omega_engine_woland/domain/researcher/ports.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 116 | `omega_engine_woland/domain/residual_algebra/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 117 | `omega_engine_woland/domain/residual_algebra/character_operators.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 118 | `omega_engine_woland/domain/residual_algebra/dialogue_personas.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 119 | `omega_engine_woland/domain/residual_algebra/dialogue_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 120 | `omega_engine_woland/domain/residual_algebra/dialogue_synthesizer.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 121 | `omega_engine_woland/domain/residual_algebra/errors.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 122 | `omega_engine_woland/domain/residual_algebra/licensing_boundary.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 123 | `omega_engine_woland/domain/residual_algebra/protocols.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 124 | `omega_engine_woland/domain/residual_algebra/residual_package.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 125 | `omega_engine_woland/domain/residual_algebra/residual_sorts.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 126 | `omega_engine_woland/domain/residual_algebra/scene_models.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 127 | `omega_engine_woland/domain/residual_algebra/scene_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.3, § 4 |
| 128 | `omega_engine_woland/domain/role_directives.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 129 | `omega_engine_woland/domain/run.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 130 | `omega_engine_woland/domain/services/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 131 | `omega_engine_woland/domain/services/paper_run.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 132 | `omega_engine_woland/domain/specialization.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 133 | `omega_engine_woland/domain/stage_contracts.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 134 | `omega_engine_woland/domain/stage_ports.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 135 | `omega_engine_woland/domain/swarm_models.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 136 | `omega_engine_woland/domain/swarm_triangle.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 137 | `omega_engine_woland/domain/telemetry/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 138 | `omega_engine_woland/domain/telemetry/ast_fault_tracer.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 139 | `omega_engine_woland/domain/telemetry/diff_telemetry.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 140 | `omega_engine_woland/domain/telemetry/state_graph_recovery.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 141 | `omega_engine_woland/domain/topology.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4, § 4 |
| 142 | `omega_engine_woland/eis_runtime.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 143 | `omega_engine_woland/entrypoints/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 144 | `omega_engine_woland/entrypoints/calibration_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 145 | `omega_engine_woland/entrypoints/checked_reuse_cli.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 146 | `omega_engine_woland/entrypoints/cli.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 147 | `omega_engine_woland/entrypoints/code_repair_cli.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 148 | `omega_engine_woland/entrypoints/intake_omc_dags.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 149 | `omega_engine_woland/entrypoints/pfp_workflows_cli.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 150 | `omega_engine_woland/entrypoints/probes/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 151 | `omega_engine_woland/entrypoints/report_operation_cli.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 152 | `omega_engine_woland/entrypoints/research/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 153 | `omega_engine_woland/entrypoints/research/cloud_kill_dispatch.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 154 | `omega_engine_woland/entrypoints/research/harness_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 155 | `omega_engine_woland/entrypoints/research/http_api.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 156 | `omega_engine_woland/entrypoints/research/multi_host_parity.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 157 | `omega_engine_woland/entrypoints/research/plan_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 158 | `omega_engine_woland/entrypoints/research/true_i3_board.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 159 | `omega_engine_woland/entrypoints/research_audit.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 160 | `omega_engine_woland/entrypoints/researcher_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 161 | `omega_engine_woland/entrypoints/run_ddc_operad_bout.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 162 | `omega_engine_woland/entrypoints/self_digestion_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 163 | `omega_engine_woland/entrypoints/soviet_gate_cli.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 164 | `omega_engine_woland/entrypoints/synthetic_memory_experiment.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 165 | `omega_engine_woland/entrypoints/teamwork_cli.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 166 | `omega_engine_woland/entrypoints/woland_retinue_cli.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 167 | `omega_engine_woland/evidence/provider_review_repair_20261010/README.md` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 168 | `omega_engine_woland/evidence/provider_review_repair_20261010/coverage.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 169 | `omega_engine_woland/evidence/provider_review_repair_20261010/coverage.txt` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 170 | `omega_engine_woland/evidence/provider_review_repair_20261010/mutations.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 171 | `omega_engine_woland/evidence/provider_review_repair_20261010/python-contracts.xml` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 172 | `omega_engine_woland/evidence/provider_review_repair_20261010/receipt.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 173 | `omega_engine_woland/evidence/provider_review_repair_20261010/run_mutations.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 174 | `omega_engine_woland/experiments/kcsa_binding_v1/.gitattributes` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 175 | `omega_engine_woland/experiments/kcsa_binding_v1/README.md` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 176 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/REPORT.md` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 177 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/budget-accounting.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 178 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/energy-profiles.png` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 179 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/kcsa-binding-pilot-evidence.zip` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 180 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/numerical-coverage.png` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 181 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/package-receipt.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 182 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/package-replay.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 183 | `omega_engine_woland/experiments/kcsa_binding_v1/delivery/search-comparison.png` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 184 | `omega_engine_woland/experiments/kcsa_binding_v1/requirements.txt` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 185 | `omega_engine_woland/experiments/kcsa_binding_v1/sources/1K4C.cif` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 186 | `omega_engine_woland/experiments/kcsa_binding_v1/sources/1K4D.cif` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 187 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/cargo-test.txt` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 188 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/delivery-validation.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 189 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/prior-claim-hygiene-hashes.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 190 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/python-tests-final.xml` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 191 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/python-tests.xml` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 192 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/repository-checks.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 193 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/rust-kernel-tests.txt` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 194 | `omega_engine_woland/experiments/kcsa_binding_v1/validation/scoring-isolation-test.xml` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 195 | `omega_engine_woland/infrastructure/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 196 | `omega_engine_woland/infrastructure/bout_journal_store.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 197 | `omega_engine_woland/infrastructure/canonical_lean.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 198 | `omega_engine_woland/infrastructure/claim_hygiene_runtime.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 199 | `omega_engine_woland/infrastructure/cochain_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 200 | `omega_engine_woland/infrastructure/coda_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 201 | `omega_engine_woland/infrastructure/ddc_code_repair.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 202 | `omega_engine_woland/infrastructure/dialogue/providers.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 203 | `omega_engine_woland/infrastructure/diff_oracle.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 204 | `omega_engine_woland/infrastructure/estates/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 205 | `omega_engine_woland/infrastructure/estates/coda_lggr.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 206 | `omega_engine_woland/infrastructure/estates/envelope_store.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 207 | `omega_engine_woland/infrastructure/estates/native_bout_port.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 208 | `omega_engine_woland/infrastructure/estates/native_immune_screen.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 209 | `omega_engine_woland/infrastructure/estates/null_estate.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 210 | `omega_engine_woland/infrastructure/estates/oeeis_immune.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 211 | `omega_engine_woland/infrastructure/estates/oewas_anti_skill.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 212 | `omega_engine_woland/infrastructure/estates/oewas_native_anti_skill.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 213 | `omega_engine_woland/infrastructure/estates/probe_only.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 214 | `omega_engine_woland/infrastructure/estates/probe_support.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 215 | `omega_engine_woland/infrastructure/estates/prompt_civ_genealogy.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 216 | `omega_engine_woland/infrastructure/estates/stage_sgt.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 217 | `omega_engine_woland/infrastructure/experiments/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2–§ 3.4, § 5 |
| 218 | `omega_engine_woland/infrastructure/experiments/cognitive_screen.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2–§ 3.4, § 5 |
| 219 | `omega_engine_woland/infrastructure/experiments/council_notice.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2–§ 3.4, § 5 |
| 220 | `omega_engine_woland/infrastructure/fixture_turns.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 221 | `omega_engine_woland/infrastructure/gate_occurrences.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 222 | `omega_engine_woland/infrastructure/graph_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 223 | `omega_engine_woland/infrastructure/graph_persistence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 224 | `omega_engine_woland/infrastructure/graph_replay_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 225 | `omega_engine_woland/infrastructure/intelligence_digestion_filesystem.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 226 | `omega_engine_woland/infrastructure/ion_filter/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 227 | `omega_engine_woland/infrastructure/ion_filter/budget.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 228 | `omega_engine_woland/infrastructure/ion_filter/chemistry.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 229 | `omega_engine_woland/infrastructure/ion_filter/common.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 230 | `omega_engine_woland/infrastructure/ion_filter/opencl.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 231 | `omega_engine_woland/infrastructure/ion_filter/process.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 232 | `omega_engine_woland/infrastructure/ion_filter/report.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 233 | `omega_engine_woland/infrastructure/ion_filter/runner.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 234 | `omega_engine_woland/infrastructure/kcsa_postmortem.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.4, § 5 |
| 235 | `omega_engine_woland/infrastructure/lake_candidate_checker.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 236 | `omega_engine_woland/infrastructure/level_engine_checker.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 237 | `omega_engine_woland/infrastructure/lggr_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 238 | `omega_engine_woland/infrastructure/live_configuration.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 239 | `omega_engine_woland/infrastructure/live_openrouter_transport.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 240 | `omega_engine_woland/infrastructure/matrix_transport_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 241 | `omega_engine_woland/infrastructure/native.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 242 | `omega_engine_woland/infrastructure/native_bout.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 243 | `omega_engine_woland/infrastructure/oewas_instruction_ingress.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 244 | `omega_engine_woland/infrastructure/operad_binding.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 245 | `omega_engine_woland/infrastructure/operad_contracts.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 246 | `omega_engine_woland/infrastructure/pfp_staged_operad.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 247 | `omega_engine_woland/infrastructure/pilot035_check.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 248 | `omega_engine_woland/infrastructure/pilot035_continuation.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 249 | `omega_engine_woland/infrastructure/pilot035_play.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 250 | `omega_engine_woland/infrastructure/pilot035_replay.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 251 | `omega_engine_woland/infrastructure/prime_continuation_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 252 | `omega_engine_woland/infrastructure/prime_descent_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 253 | `omega_engine_woland/infrastructure/projection_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 254 | `omega_engine_woland/infrastructure/prompt_family_binder.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 255 | `omega_engine_woland/infrastructure/prompt_geometry.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.6, § 4 |
| 256 | `omega_engine_woland/infrastructure/providers/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 257 | `omega_engine_woland/infrastructure/providers/adapters/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 258 | `omega_engine_woland/infrastructure/providers/adapters/graph_task_adapter.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 259 | `omega_engine_woland/infrastructure/providers/adapters/llm_proposer.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 260 | `omega_engine_woland/infrastructure/providers/adapters/model_backends.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 261 | `omega_engine_woland/infrastructure/providers/adapters/native_functional.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 262 | `omega_engine_woland/infrastructure/providers/adapters/sakana_adapter.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 263 | `omega_engine_woland/infrastructure/providers/anthropic_bounded.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 264 | `omega_engine_woland/infrastructure/providers/anthropic_cached_bounded.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 265 | `omega_engine_woland/infrastructure/providers/anthropic_messages.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 266 | `omega_engine_woland/infrastructure/providers/anthropic_structured_bounded.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 267 | `omega_engine_woland/infrastructure/providers/budget_ledger.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 268 | `omega_engine_woland/infrastructure/providers/credential_source.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 269 | `omega_engine_woland/infrastructure/providers/gateway.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 270 | `omega_engine_woland/infrastructure/providers/generation_reconciler.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 271 | `omega_engine_woland/infrastructure/providers/http.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 272 | `omega_engine_woland/infrastructure/providers/llm_gateway.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 273 | `omega_engine_woland/infrastructure/providers/memory_cli.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 274 | `omega_engine_woland/infrastructure/providers/model_registry.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 275 | `omega_engine_woland/infrastructure/providers/model_registry_v1.json` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 276 | `omega_engine_woland/infrastructure/providers/ollama_local.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 277 | `omega_engine_woland/infrastructure/providers/openai_compat.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 278 | `omega_engine_woland/infrastructure/providers/openrouter_bounded.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 279 | `omega_engine_woland/infrastructure/providers/openrouter_catalog.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 280 | `omega_engine_woland/infrastructure/providers/openrouter_deadline.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 281 | `omega_engine_woland/infrastructure/providers/openrouter_experiment_deadline.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 282 | `omega_engine_woland/infrastructure/providers/openrouter_key_check.ts` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 283 | `omega_engine_woland/infrastructure/providers/openrouter_pricing.ts` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 284 | `omega_engine_woland/infrastructure/providers/openrouter_transport.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 285 | `omega_engine_woland/infrastructure/providers/operad_pre_miner.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 286 | `omega_engine_woland/infrastructure/providers/residual_memory.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 287 | `omega_engine_woland/infrastructure/providers/rust_budget.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 288 | `omega_engine_woland/infrastructure/providers/wire.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 289 | `omega_engine_woland/infrastructure/pytest_probe.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 290 | `omega_engine_woland/infrastructure/report_learning_host.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 291 | `omega_engine_woland/infrastructure/research/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 292 | `omega_engine_woland/infrastructure/research/carrier_adapter.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 293 | `omega_engine_woland/infrastructure/research/checker_adapter.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 294 | `omega_engine_woland/infrastructure/research/claim_queue.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 295 | `omega_engine_woland/infrastructure/research/digest_store.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 296 | `omega_engine_woland/infrastructure/research/harness_evaluator.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 297 | `omega_engine_woland/infrastructure/research/harness_protocol.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 298 | `omega_engine_woland/infrastructure/research/harness_replay.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 299 | `omega_engine_woland/infrastructure/research/harness_store.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 300 | `omega_engine_woland/infrastructure/research/harness_tasks.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 301 | `omega_engine_woland/infrastructure/research/increment_pad.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 302 | `omega_engine_woland/infrastructure/research/literature_store.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 303 | `omega_engine_woland/infrastructure/research/reference_harness.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 304 | `omega_engine_woland/infrastructure/research/skeleton_db.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 305 | `omega_engine_woland/infrastructure/research/skill_resolution.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 306 | `omega_engine_woland/infrastructure/research/snapshot.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 307 | `omega_engine_woland/infrastructure/research/stage_routes.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 308 | `omega_engine_woland/infrastructure/research/store.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 309 | `omega_engine_woland/infrastructure/research/tree_hash.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 310 | `omega_engine_woland/infrastructure/research/typed_harness_check.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 311 | `omega_engine_woland/infrastructure/research_swarm/source_audit.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 312 | `omega_engine_woland/infrastructure/researcher/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 313 | `omega_engine_woland/infrastructure/researcher/native_research_host.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 314 | `omega_engine_woland/infrastructure/researcher/run_custody_store.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 315 | `omega_engine_woland/infrastructure/researcher/symbol_game_dispatch.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 316 | `omega_engine_woland/infrastructure/scenes/receipt_writer.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 317 | `omega_engine_woland/infrastructure/scenes/repository.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 318 | `omega_engine_woland/infrastructure/seat_routing_loader.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 319 | `omega_engine_woland/infrastructure/session_acset.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 320 | `omega_engine_woland/infrastructure/source_file_reader.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 321 | `omega_engine_woland/infrastructure/specialization_check.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 322 | `omega_engine_woland/infrastructure/swarm_triangle_host.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 323 | `omega_engine_woland/infrastructure/symbol_game_checker.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 324 | `omega_engine_woland/infrastructure/teamwork_anthropic.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 325 | `omega_engine_woland/infrastructure/teamwork_check_gate.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 326 | `omega_engine_woland/infrastructure/teamwork_cleanup_host.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 327 | `omega_engine_woland/infrastructure/teamwork_file_host.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 328 | `omega_engine_woland/infrastructure/teamwork_intelligence_host.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 329 | `omega_engine_woland/infrastructure/teamwork_kernel_observation.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 330 | `omega_engine_woland/infrastructure/teamwork_native_gates.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 331 | `omega_engine_woland/infrastructure/teamwork_openrouter.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 332 | `omega_engine_woland/infrastructure/teamwork_pfp.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 333 | `omega_engine_woland/infrastructure/teamwork_process_observation.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 334 | `omega_engine_woland/infrastructure/teamwork_remote.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 335 | `omega_engine_woland/infrastructure/teamwork_reporting.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 336 | `omega_engine_woland/infrastructure/teamwork_resource_observation.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 337 | `omega_engine_woland/infrastructure/teamwork_retinue.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 338 | `omega_engine_woland/infrastructure/teamwork_state.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 339 | `omega_engine_woland/infrastructure/typed_operad.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 340 | `omega_engine_woland/infrastructure/wdp_claim_ledger_certification_adapter.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 341 | `omega_engine_woland/infrastructure/wire_contracts.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 342 | `omega_engine_woland/infrastructure/workflow_comparison.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 343 | `omega_engine_woland/infrastructure/workflow_comparison_replay.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 344 | `omega_engine_woland/infrastructure/workflow_comparison_replay_v2.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 345 | `omega_engine_woland/infrastructure/workflow_comparison_rescore.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 346 | `omega_engine_woland/infrastructure/workflow_comparison_v2.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 347 | `omega_engine_woland/profile/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 348 | `omega_engine_woland/profile/adjudication.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 349 | `omega_engine_woland/profile/anti_skill.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 350 | `omega_engine_woland/profile/factory_phi.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 351 | `omega_engine_woland/profile/models.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 352 | `omega_engine_woland/profile/operating_profile.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 353 | `omega_engine_woland/profile/profile_loader.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 354 | `omega_engine_woland/profile/qualification.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 355 | `omega_engine_woland/profile/render.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 356 | `omega_engine_woland/profile/selection.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 357 | `omega_engine_woland/profile/topology.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 358 | `omega_engine_woland/program_profiles/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 359 | `omega_engine_woland/program_profiles/operating/vectors/families/controller_integrity.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 360 | `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_crash_recovery.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 361 | `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_lineage_taint.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 362 | `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_receipt_custody.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 363 | `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_reply_shape.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 364 | `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_two_signal.md` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 365 | `omega_engine_woland/program_profiles/operating/vectors/vectors.json` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 366 | `omega_engine_woland/program_profiles/operating/woland_v1.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 367 | `omega_engine_woland/program_profiles/research/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 368 | `omega_engine_woland/program_profiles/research/atlas.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 369 | `omega_engine_woland/program_profiles/research/engine.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 370 | `omega_engine_woland/program_profiles/research/fermion-sign.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 371 | `omega_engine_woland/program_profiles/research/foc-po.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 372 | `omega_engine_woland/program_profiles/research/gr.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 373 | `omega_engine_woland/program_profiles/research/gtla.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 374 | `omega_engine_woland/program_profiles/research/hcd.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 375 | `omega_engine_woland/program_profiles/research/lean4.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 376 | `omega_engine_woland/program_profiles/research/mind-auth.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 377 | `omega_engine_woland/program_profiles/research/mub.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 378 | `omega_engine_woland/program_profiles/research/q.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 379 | `omega_engine_woland/program_profiles/research/qm.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 380 | `omega_engine_woland/program_profiles/research/skill_program_map.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 381 | `omega_engine_woland/program_profiles/research/software.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 382 | `omega_engine_woland/program_profiles/research/tuft.yaml` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.5, § 4 |
| 383 | `omega_engine_woland/render/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 384 | `omega_engine_woland/render/render_novella.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 385 | `omega_engine_woland/replay.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 386 | `omega_engine_woland/replay_evidence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 387 | `omega_engine_woland/runtime.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.1, § 4 |
| 388 | `omega_engine_woland/tests/PILOTS_RELOCATED.md` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 389 | `omega_engine_woland/tests/domain/test_oew_qa_evidence_falsification.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 390 | `omega_engine_woland/tests/domain/test_role_directives.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 391 | `omega_engine_woland/tests/evidence_support.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 392 | `omega_engine_woland/tests/fixtures/alpha_proposal_device.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 393 | `omega_engine_woland/tests/fixtures/bout_advance_parity.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 394 | `omega_engine_woland/tests/fixtures/legacy_bout_wire/.gitattributes` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 395 | `omega_engine_woland/tests/fixtures/legacy_bout_wire/receipt_pre_rename_v1.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 396 | `omega_engine_woland/tests/fixtures/receipts/runtime_intervention_receipts.jsonl` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 397 | `omega_engine_woland/tests/fixtures/research_pack_v1/README.md` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 398 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_01.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 399 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_02.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 400 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_03.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 401 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_04.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 402 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_05.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 403 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_06.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 404 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_07.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 405 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_08.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 406 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_star_research.schema.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 407 | `omega_engine_woland/tests/fixtures/research_pack_v1/examples/mission.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 408 | `omega_engine_woland/tests/fixtures/research_pack_v1/examples/response_stage_6.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 409 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_01.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 410 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_02.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 411 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_03.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 412 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_04.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 413 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_05.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 414 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_06.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 415 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_07.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 416 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_08.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 417 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_star_research.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 418 | `omega_engine_woland/tests/fixtures/research_pack_v1/researcher_workflow.pfp.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 419 | `omega_engine_woland/tests/fixtures/research_pack_v1/source_custody.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 420 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/controller.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 421 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_1_compression_gate.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 422 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_2_ideation.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 423 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_3_audit.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 424 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_4_l2_extraction.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 425 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_5_evaluation.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 426 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_6_adversarial.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 427 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_7_countermodel.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 428 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_8_evidence_plan.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 429 | `omega_engine_woland/tests/fixtures/rust_research_loop/example_mission.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 430 | `omega_engine_woland/tests/fixtures/teamwork/compact_v003_long_ddc.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 431 | `omega_engine_woland/tests/fixtures/teamwork/saved_scoped_history_063b897e.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 432 | `omega_engine_woland/tests/generate_rust_council_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 433 | `omega_engine_woland/tests/generate_rust_evidence_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 434 | `omega_engine_woland/tests/generate_rust_evidence_parser_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 435 | `omega_engine_woland/tests/generate_rust_family_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 436 | `omega_engine_woland/tests/generate_rust_novella_acceptance.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 437 | `omega_engine_woland/tests/generate_rust_novella_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 438 | `omega_engine_woland/tests/generate_rust_persistence_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 439 | `omega_engine_woland/tests/generate_rust_python_case_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 440 | `omega_engine_woland/tests/generate_rust_python_repr_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 441 | `omega_engine_woland/tests/generate_rust_routing_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 442 | `omega_engine_woland/tests/generate_rust_storage_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 443 | `omega_engine_woland/tests/geometry/test_checkpoint_hooks.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 444 | `omega_engine_woland/tests/geometry/test_graph_reporting.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 445 | `omega_engine_woland/tests/geometry/test_native_reporting_outcome.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 446 | `omega_engine_woland/tests/geometry/test_observer_configuration.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 447 | `omega_engine_woland/tests/geometry/test_pilot035_continuation_replay.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 448 | `omega_engine_woland/tests/geometry/test_pilot035_retained_json.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 449 | `omega_engine_woland/tests/intelligence_mining/test_intelligence_miner.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 450 | `omega_engine_woland/tests/ion_filter/test_kcsa_binding_pilot.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 451 | `omega_engine_woland/tests/mub6/goal_dag.jsonl` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 452 | `omega_engine_woland/tests/mub6/mub6_conj2_triples_proposal.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 453 | `omega_engine_woland/tests/mub6/mub6_cover_gate_runner.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 454 | `omega_engine_woland/tests/mub6/mub6_generic_cover_proposal.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 455 | `omega_engine_woland/tests/mub6/mub6_radius_cover_proposal.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 456 | `omega_engine_woland/tests/mub6/prompt_01_mub6_generic_cover.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 457 | `omega_engine_woland/tests/mub6/prompt_02_mub6_radius_cover.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 458 | `omega_engine_woland/tests/mub6/prompt_03_mub6_conj2_triples.yaml` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 459 | `omega_engine_woland/tests/native_boundary/test_native_envelope_shape.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 460 | `omega_engine_woland/tests/native_boundary/test_woland_r52_03_support_port_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 461 | `omega_engine_woland/tests/providers/conftest.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 462 | `omega_engine_woland/tests/providers/generate_rust_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 463 | `omega_engine_woland/tests/providers/generate_rust_message_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 464 | `omega_engine_woland/tests/providers/openrouter_call_site_debt.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 465 | `omega_engine_woland/tests/providers/test_alpha_notebook_transport.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 466 | `omega_engine_woland/tests/providers/test_anthropic_bounded.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 467 | `omega_engine_woland/tests/providers/test_anthropic_cached_bounded.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 468 | `omega_engine_woland/tests/providers/test_backend_pfp_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 469 | `omega_engine_woland/tests/providers/test_bounded_url_owner.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 470 | `omega_engine_woland/tests/providers/test_budget.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 471 | `omega_engine_woland/tests/providers/test_call_site_historical_contexts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 472 | `omega_engine_woland/tests/providers/test_completion_contracts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 473 | `omega_engine_woland/tests/providers/test_completion_failure_bytes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 474 | `omega_engine_woland/tests/providers/test_contract_test_selection.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 475 | `omega_engine_woland/tests/providers/test_credential_source.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 476 | `omega_engine_woland/tests/providers/test_harness_anthropic_budget.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 477 | `omega_engine_woland/tests/providers/test_http_error_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 478 | `omega_engine_woland/tests/providers/test_llm_gateway_pfp.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 479 | `omega_engine_woland/tests/providers/test_llm_proposer.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 480 | `omega_engine_woland/tests/providers/test_model_backends.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 481 | `omega_engine_woland/tests/providers/test_model_registry.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 482 | `omega_engine_woland/tests/providers/test_native_functional.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 483 | `omega_engine_woland/tests/providers/test_openai_compat_body.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 484 | `omega_engine_woland/tests/providers/test_openai_mining_schema.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 485 | `omega_engine_woland/tests/providers/test_openrouter_bounded.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 486 | `omega_engine_woland/tests/providers/test_openrouter_experiment_deadline.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 487 | `omega_engine_woland/tests/providers/test_openrouter_transport.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 488 | `omega_engine_woland/tests/providers/test_pricing_observations.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 489 | `omega_engine_woland/tests/providers/test_provider_http_relay.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 490 | `omega_engine_woland/tests/providers/test_provider_http_unsent.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 491 | `omega_engine_woland/tests/providers/test_provider_output_schema_parity.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 492 | `omega_engine_woland/tests/providers/test_residual_memory.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 493 | `omega_engine_woland/tests/providers/test_sakana_adapter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 494 | `omega_engine_woland/tests/providers/test_single_openrouter_call_site.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.2, § 5 |
| 495 | `omega_engine_woland/tests/research/__init__.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 496 | `omega_engine_woland/tests/research/conftest.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 497 | `omega_engine_woland/tests/research/harness_fixtures.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 498 | `omega_engine_woland/tests/research/test_code_panel_gateway_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 499 | `omega_engine_woland/tests/research/test_domain_research_ddd_modules.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 500 | `omega_engine_woland/tests/research/test_domain_research_disk_io_ast.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 501 | `omega_engine_woland/tests/research/test_harness_checker_adapter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 502 | `omega_engine_woland/tests/research/test_harness_contracts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 503 | `omega_engine_woland/tests/research/test_harness_corpus_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 504 | `omega_engine_woland/tests/research/test_harness_execution.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 505 | `omega_engine_woland/tests/research/test_harness_review_regressions.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 506 | `omega_engine_woland/tests/research/test_http_ingress_limits.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 507 | `omega_engine_woland/tests/research/test_http_pfp_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 508 | `omega_engine_woland/tests/research/test_increment_pad.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 509 | `omega_engine_woland/tests/research/test_live_residual_input_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 510 | `omega_engine_woland/tests/research/test_module_identity.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 511 | `omega_engine_woland/tests/research/test_oears_host_s1.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 512 | `omega_engine_woland/tests/research/test_oears_host_s2_providers.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 513 | `omega_engine_woland/tests/research/test_oears_host_s3_api.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 514 | `omega_engine_woland/tests/research/test_oears_host_s4_skeleton.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 515 | `omega_engine_woland/tests/research/test_oears_host_s5_digest_literature.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 516 | `omega_engine_woland/tests/research/test_oears_host_s6_stage_zip.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 517 | `omega_engine_woland/tests/research/test_oears_host_s7_dashboard.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 518 | `omega_engine_woland/tests/research/test_oears_host_s8_soviet_estate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 519 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s1_openrouter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 520 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s2_stage_routes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 521 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s3_ollama_local.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 522 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s4_soviet_estate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 523 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s1_skill_panel.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 524 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s2_claim_queue.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 525 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s3_live_residual.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 526 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s4_stage5_on_demand.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 527 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s5_soviet_estate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 528 | `omega_engine_woland/tests/research/test_oears_host_scale_003_s3_gemini_provider.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 529 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s1_warm_cache.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 530 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s2_cloud_kill_dispatch.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 531 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s3_multi_job_isolation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 532 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s4_soviet_estate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 533 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s1_code_pipeline.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 534 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s2_code_panel.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 535 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s3_code_routes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 536 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s4_soviet_estate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 537 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s1_soviet_cheap_routes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 538 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s2_multi_host_parity.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 539 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s3_cloud_kill_soviet.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 540 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s4_true_i3_ceremony.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 541 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s5_saga_honesty.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 542 | `omega_engine_woland/tests/research/test_oears_host_scale_nvidia_provider.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 543 | `omega_engine_woland/tests/research/test_oears_host_true_i3_board.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 544 | `omega_engine_woland/tests/research/test_paper_run_graph_s0.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 545 | `omega_engine_woland/tests/research/test_pfp_model_routes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 546 | `omega_engine_woland/tests/research/test_program_and_merge_apply.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 547 | `omega_engine_woland/tests/research/test_program_map_and_estate_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 548 | `omega_engine_woland/tests/research/test_provider_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 549 | `omega_engine_woland/tests/research/test_provider_json_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 550 | `omega_engine_woland/tests/research/test_stage_receipt_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 551 | `omega_engine_woland/tests/research/test_stage_route_binding.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 552 | `omega_engine_woland/tests/research/test_stage_transition_gates.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 553 | `omega_engine_woland/tests/research/test_windows_harness.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.3, § 5 |
| 554 | `omega_engine_woland/tests/researcher/test_executor_policy.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 555 | `omega_engine_woland/tests/researcher/test_reply_validation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 556 | `omega_engine_woland/tests/researcher/test_run_custody_recovery.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.4, § 5 |
| 557 | `omega_engine_woland/tests/spine/test_black_rod_halt_gap.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 558 | `omega_engine_woland/tests/spine/test_cognitive_screen_port.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 559 | `omega_engine_woland/tests/spine/test_connection_matrix.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 560 | `omega_engine_woland/tests/spine/test_council_notice_port.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 561 | `omega_engine_woland/tests/spine/test_cross_engine_disconnected_contract.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 562 | `omega_engine_woland/tests/spine/test_cross_engine_task_binding.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 563 | `omega_engine_woland/tests/spine/test_experiment_ports_removable.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 564 | `omega_engine_woland/tests/spine/test_immune_formulary_marshal.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 565 | `omega_engine_woland/tests/spine/test_llm_mediation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 566 | `omega_engine_woland/tests/spine/test_native_anti_skill_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 567 | `omega_engine_woland/tests/spine/test_native_cross_engine_pipeline.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 568 | `omega_engine_woland/tests/spine/test_native_immune_screen.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 569 | `omega_engine_woland/tests/spine/test_no_retired_module_paths.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 570 | `omega_engine_woland/tests/spine/test_oeeis_candidate_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 571 | `omega_engine_woland/tests/spine/test_op_term_binding.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 572 | `omega_engine_woland/tests/spine/test_prompt_custody_readback.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 573 | `omega_engine_woland/tests/spine/test_skill_reference_resolution.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 574 | `omega_engine_woland/tests/spine/test_specialization_contract.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 575 | `omega_engine_woland/tests/spine/test_swarm_specialization_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 576 | `omega_engine_woland/tests/swarm/conftest.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 577 | `omega_engine_woland/tests/swarm/fixtures/seat_cover_sources.zip` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 578 | `omega_engine_woland/tests/swarm/fixtures/triangle_transport_v2.json` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 579 | `omega_engine_woland/tests/swarm/fixtures/vector_predicate_checker.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 580 | `omega_engine_woland/tests/swarm/host_triangle_fixture.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 581 | `omega_engine_woland/tests/swarm/test_exact_reply_wire.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 582 | `omega_engine_woland/tests/swarm/test_host_triangle.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 583 | `omega_engine_woland/tests/swarm/test_inventory_git.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 584 | `omega_engine_woland/tests/swarm/test_pfp_wire.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 585 | `omega_engine_woland/tests/swarm/test_seat_cover_inventory.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 586 | `omega_engine_woland/tests/swarm/test_triangle_certificate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 587 | `omega_engine_woland/tests/swarm/test_triangle_host_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 588 | `omega_engine_woland/tests/swarm/test_wire_contracts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 589 | `omega_engine_woland/tests/swarm/triangle_transport_cases.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.5, § 5 |
| 590 | `omega_engine_woland/tests/teamwork_support.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 591 | `omega_engine_woland/tests/test_adversarial_m1_1_challenger.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 592 | `omega_engine_woland/tests/test_adversarial_m1_challenger.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 593 | `omega_engine_woland/tests/test_adversarial_m1_it2_1_challenger.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 594 | `omega_engine_woland/tests/test_adversarial_m1_it2_challenger2.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 595 | `omega_engine_woland/tests/test_algorithm_receipt_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 596 | `omega_engine_woland/tests/test_architecture_fitness.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 597 | `omega_engine_woland/tests/test_ast_lint.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 598 | `omega_engine_woland/tests/test_bout_advance.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 599 | `omega_engine_woland/tests/test_calibration_campaign.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 600 | `omega_engine_woland/tests/test_checked_ddc_reuse.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 601 | `omega_engine_woland/tests/test_circuit_algorithm_evidence.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 602 | `omega_engine_woland/tests/test_clean_output_layout.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 603 | `omega_engine_woland/tests/test_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 604 | `omega_engine_woland/tests/test_coda_hypothesis_fuzzing.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 605 | `omega_engine_woland/tests/test_coda_native_subprocess.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 606 | `omega_engine_woland/tests/test_code_pipeline_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 607 | `omega_engine_woland/tests/test_code_repair_benchmark.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 608 | `omega_engine_woland/tests/test_critique_loop_replay.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 609 | `omega_engine_woland/tests/test_critique_pfp_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 610 | `omega_engine_woland/tests/test_ddc_code_repair.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 611 | `omega_engine_woland/tests/test_ddc_operad_bout_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 612 | `omega_engine_woland/tests/test_ddc_program_reuse.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 613 | `omega_engine_woland/tests/test_diamond_pullback_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 614 | `omega_engine_woland/tests/test_diff_oracle.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 615 | `omega_engine_woland/tests/test_digestion_extraction.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 616 | `omega_engine_woland/tests/test_dispatch_judge.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 617 | `omega_engine_woland/tests/test_dispatch_oracle.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 618 | `omega_engine_woland/tests/test_domain_no_file_io.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 619 | `omega_engine_woland/tests/test_evidence_gate_review_findings.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 620 | `omega_engine_woland/tests/test_fable_long_horizon_critique.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 621 | `omega_engine_woland/tests/test_gate14_finite_bridge.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 622 | `omega_engine_woland/tests/test_gate_contracts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 623 | `omega_engine_woland/tests/test_gate_occurrences.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 624 | `omega_engine_woland/tests/test_governing_councils_bout_use_case.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 625 | `omega_engine_woland/tests/test_governing_councils_input_binding.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 626 | `omega_engine_woland/tests/test_graph_boundaries.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 627 | `omega_engine_woland/tests/test_graph_ingress_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 628 | `omega_engine_woland/tests/test_graph_instruction_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 629 | `omega_engine_woland/tests/test_graph_pfp_boundary.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 630 | `omega_engine_woland/tests/test_graph_replay.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 631 | `omega_engine_woland/tests/test_graph_tasks.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 632 | `omega_engine_woland/tests/test_hand_ledger.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 633 | `omega_engine_woland/tests/test_honest_gate_falsifiers.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 634 | `omega_engine_woland/tests/test_human_projection_adapter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 635 | `omega_engine_woland/tests/test_ingress_ordering.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 636 | `omega_engine_woland/tests/test_lake_candidate_binding.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 637 | `omega_engine_woland/tests/test_lean4_dual_witness_cross_verification.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 638 | `omega_engine_woland/tests/test_learning_completion.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 639 | `omega_engine_woland/tests/test_legacy_bout_wire.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 640 | `omega_engine_woland/tests/test_legacy_rip_manifest_absence_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 641 | `omega_engine_woland/tests/test_level_engine_checker.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 642 | `omega_engine_woland/tests/test_live_configuration_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 643 | `omega_engine_woland/tests/test_matrix_transport_adapter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 644 | `omega_engine_woland/tests/test_model_backend_budget_reservation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 645 | `omega_engine_woland/tests/test_models.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 646 | `omega_engine_woland/tests/test_mub6_review_refusals.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 647 | `omega_engine_woland/tests/test_native_c011_composition.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 648 | `omega_engine_woland/tests/test_native_estate_refusals.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 649 | `omega_engine_woland/tests/test_native_gate_outcomes.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 650 | `omega_engine_woland/tests/test_native_gate_summary_native.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 651 | `omega_engine_woland/tests/test_native_live_retirement.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 652 | `omega_engine_woland/tests/test_native_required_estates.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 653 | `omega_engine_woland/tests/test_native_runtime.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 654 | `omega_engine_woland/tests/test_native_scheduler_is_the_live_default.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 655 | `omega_engine_woland/tests/test_nomos_contract_compliance.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 656 | `omega_engine_woland/tests/test_oewas_signed_ingress.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 657 | `omega_engine_woland/tests/test_omc_dag_intake.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 658 | `omega_engine_woland/tests/test_operad_pre_miner_harness.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 659 | `omega_engine_woland/tests/test_operad_wire_colours.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 660 | `omega_engine_woland/tests/test_operating_profile_v1.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 661 | `omega_engine_woland/tests/test_package_imports.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 662 | `omega_engine_woland/tests/test_pfp_route_closure_20261027.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 663 | `omega_engine_woland/tests/test_pfp_teamwork_integration.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 664 | `omega_engine_woland/tests/test_pfp_workflows.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 665 | `omega_engine_woland/tests/test_pfp_workflows_installed.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 666 | `omega_engine_woland/tests/test_pilot035_continuation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 667 | `omega_engine_woland/tests/test_pilot035_play.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 668 | `omega_engine_woland/tests/test_pilot_owner_migration.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 669 | `omega_engine_woland/tests/test_prime_descent_adapter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 670 | `omega_engine_woland/tests/test_prior_art_native_transition_composition.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 671 | `omega_engine_woland/tests/test_product_mgmt_bout_use_case.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 672 | `omega_engine_woland/tests/test_prompt_family.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 673 | `omega_engine_woland/tests/test_prompt_family_binder.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 674 | `omega_engine_woland/tests/test_prompt_transport_profile.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 675 | `omega_engine_woland/tests/test_pytest_probe.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 676 | `omega_engine_woland/tests/test_replay_evidence_contracts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 677 | `omega_engine_woland/tests/test_replay_evidence_refusals.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 678 | `omega_engine_woland/tests/test_report_learning.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 679 | `omega_engine_woland/tests/test_retinue_22_cast_totality.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 680 | `omega_engine_woland/tests/test_retired_facade_removed.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 681 | `omega_engine_woland/tests/test_rsi_grade.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 682 | `omega_engine_woland/tests/test_rsi_host_rule.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 683 | `omega_engine_woland/tests/test_rust_cochain_adapter_parity.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 684 | `omega_engine_woland/tests/test_scene_plan_teamwork_order.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 685 | `omega_engine_woland/tests/test_scripted_swarm_wave.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 686 | `omega_engine_woland/tests/test_seat_cover_correspondence.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 687 | `omega_engine_woland/tests/test_seat_routing.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 688 | `omega_engine_woland/tests/test_self_digestion.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 689 | `omega_engine_woland/tests/test_self_digestion_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 690 | `omega_engine_woland/tests/test_session_acset.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 691 | `omega_engine_woland/tests/test_skill_learning_notice.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 692 | `omega_engine_woland/tests/test_skill_run_ic_routing.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 693 | `omega_engine_woland/tests/test_skill_work_status.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 694 | `omega_engine_woland/tests/test_software_dev_bout_use_case.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 695 | `omega_engine_woland/tests/test_soviet_gate_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 696 | `omega_engine_woland/tests/test_spec_001_exact_admission.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 697 | `omega_engine_woland/tests/test_structurebench_quad_persistence.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 698 | `omega_engine_woland/tests/test_swarm_lab_admission.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 699 | `omega_engine_woland/tests/test_swarm_lab_replay.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 700 | `omega_engine_woland/tests/test_teamwork.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 701 | `omega_engine_woland/tests/test_teamwork_acceptance_continuation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 702 | `omega_engine_woland/tests/test_teamwork_adaptive_retinue.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 703 | `omega_engine_woland/tests/test_teamwork_allowance.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 704 | `omega_engine_woland/tests/test_teamwork_anthropic.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 705 | `omega_engine_woland/tests/test_teamwork_check_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 706 | `omega_engine_woland/tests/test_teamwork_checked_reuse.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 707 | `omega_engine_woland/tests/test_teamwork_checked_reuse_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 708 | `omega_engine_woland/tests/test_teamwork_cleanup.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 709 | `omega_engine_woland/tests/test_teamwork_cli.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 710 | `omega_engine_woland/tests/test_teamwork_compact_profile.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 711 | `omega_engine_woland/tests/test_teamwork_compact_v2.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 712 | `omega_engine_woland/tests/test_teamwork_continuation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 713 | `omega_engine_woland/tests/test_teamwork_ddc_host.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 714 | `omega_engine_woland/tests/test_teamwork_default_gate_scope.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 715 | `omega_engine_woland/tests/test_teamwork_digestion.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 716 | `omega_engine_woland/tests/test_teamwork_f0_falsifiers.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 717 | `omega_engine_woland/tests/test_teamwork_factory.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 718 | `omega_engine_woland/tests/test_teamwork_gate_input_report.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 719 | `omega_engine_woland/tests/test_teamwork_gate_inputs.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 720 | `omega_engine_woland/tests/test_teamwork_gate_scope.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 721 | `omega_engine_woland/tests/test_teamwork_ide_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 722 | `omega_engine_woland/tests/test_teamwork_installed.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 723 | `omega_engine_woland/tests/test_teamwork_kernel_learning_privacy.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 724 | `omega_engine_woland/tests/test_teamwork_kernel_observation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 725 | `omega_engine_woland/tests/test_teamwork_learning_context.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 726 | `omega_engine_woland/tests/test_teamwork_learning_projection.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 727 | `omega_engine_woland/tests/test_teamwork_learning_readback.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 728 | `omega_engine_woland/tests/test_teamwork_measurement_honesty.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 729 | `omega_engine_woland/tests/test_teamwork_native_gates.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 730 | `omega_engine_woland/tests/test_teamwork_native_host_facts.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 731 | `omega_engine_woland/tests/test_teamwork_openrouter.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 732 | `omega_engine_woland/tests/test_teamwork_operad_learning.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 733 | `omega_engine_woland/tests/test_teamwork_operads.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 734 | `omega_engine_woland/tests/test_teamwork_pfp.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 735 | `omega_engine_woland/tests/test_teamwork_pilot035_gates.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 736 | `omega_engine_woland/tests/test_teamwork_plain_digestion.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 737 | `omega_engine_woland/tests/test_teamwork_process_observation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 738 | `omega_engine_woland/tests/test_teamwork_reference_repairs.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 739 | `omega_engine_woland/tests/test_teamwork_reporting.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 740 | `omega_engine_woland/tests/test_teamwork_reports.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 741 | `omega_engine_woland/tests/test_teamwork_resource_observation.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 742 | `omega_engine_woland/tests/test_teamwork_retinue_adversarial.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 743 | `omega_engine_woland/tests/test_teamwork_routing.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 744 | `omega_engine_woland/tests/test_teamwork_run_custody.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 745 | `omega_engine_woland/tests/test_teamwork_schedule.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 746 | `omega_engine_woland/tests/test_teamwork_semantic_review.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 747 | `omega_engine_woland/tests/test_teamwork_source_profile.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 748 | `omega_engine_woland/tests/test_teamwork_typed_findings.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 749 | `omega_engine_woland/tests/test_teamwork_v3.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 750 | `omega_engine_woland/tests/test_teamwork_verdict.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 751 | `omega_engine_woland/tests/test_test4_descent_gate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 752 | `omega_engine_woland/tests/test_thanatos_bout_use_case.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 753 | `omega_engine_woland/tests/test_the_master_live_routed_bout.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 754 | `omega_engine_woland/tests/test_the_master_seed_prover_bout.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 755 | `omega_engine_woland/tests/test_truthful_turn_content.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 756 | `omega_engine_woland/tests/test_typed_operad.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 757 | `omega_engine_woland/tests/test_typed_session_hint.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 758 | `omega_engine_woland/tests/test_valuation_exact.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 759 | `omega_engine_woland/tests/test_versioned_symbol_game_connector.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 760 | `omega_engine_woland/tests/test_woland_council_loader.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 761 | `omega_engine_woland/tests/test_woland_hella_koroviev_debate.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 762 | `omega_engine_woland/tests/test_woland_phi_qualification.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 763 | `omega_engine_woland/tests/test_woland_profile.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 764 | `omega_engine_woland/tests/test_woland_scene_locations.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 765 | `omega_engine_woland/tests/test_woland_swarm.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 766 | `omega_engine_woland/tests/test_woland_thymus_gate_integration.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 767 | `omega_engine_woland/tests/test_yardstick.py` | [04](./04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md) | § 3.1, § 5 |
| 768 | `omega_engine_woland/the_master_and_margarita/gates/01_hella_cold_syntax.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 769 | `omega_engine_woland/the_master_and_margarita/gates/02_koroviev_nocebo_plunge.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 770 | `omega_engine_woland/the_master_and_margarita/gates/03_begemot_gauge_break.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 771 | `omega_engine_woland/the_master_and_margarita/gates/04_azazello_scope_assassin.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 772 | `omega_engine_woland/the_master_and_margarita/gates/05_abadonna_terminal_gaze.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 773 | `omega_engine_woland/the_master_and_margarita/gates/06_margarita_primal_dual.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 774 | `omega_engine_woland/the_master_and_margarita/gates/07_the_master_manuscript_truth.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 775 | `omega_engine_woland/the_master_and_margarita/gates/08_bezdomny_scar_chronicler.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 776 | `omega_engine_woland/the_master_and_margarita/gates/09_bengalsky_anti_hype.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 777 | `omega_engine_woland/the_master_and_margarita/gates/10_annushka_oil_spill.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 778 | `omega_engine_woland/the_master_and_margarita/gates/11_stravinsky_quarantine.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 779 | `omega_engine_woland/the_master_and_margarita/gates/12_pilate_anti_cowardice.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 780 | `omega_engine_woland/the_master_and_margarita/gates/13_woland_terminal_reality.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 781 | `omega_engine_woland/the_master_and_margarita/gates/14_natasha_context_transport.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 782 | `omega_engine_woland/the_master_and_margarita/gates/15_jeremy_ground_reality.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 783 | `omega_engine_woland/the_master_and_margarita/gates/16_liudmila_resilience.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 784 | `omega_engine_woland/the_master_and_margarita/gates/17_polina_gauge_breaker.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 785 | `omega_engine_woland/the_master_and_margarita/gates/18_yaroslava_discipline.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 786 | `omega_engine_woland/the_master_and_margarita/gates/19_levy_matvei_custody.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 787 | `omega_engine_woland/the_master_and_margarita/gates/20_aphranius_covert_verification.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 788 | `omega_engine_woland/the_master_and_margarita/gates/21_yeshua_truth_repair.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 789 | `omega_engine_woland/the_master_and_margarita/gates/22_ratslayer_hardware_constraint.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 790 | `omega_engine_woland/the_master_and_margarita/gates/README.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 791 | `omega_engine_woland/the_master_and_margarita/gates/empirical/01_token_amortization_gate.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 792 | `omega_engine_woland/the_master_and_margarita/gates/empirical/02_injection_containment_gate.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 793 | `omega_engine_woland/the_master_and_margarita/gates/empirical/03_egraph_preservation_gate.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 794 | `omega_engine_woland/the_master_and_margarita/gates/empirical/README.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 795 | `omega_engine_woland/the_master_and_margarita/gates/gate_register.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 796 | `omega_engine_woland/the_master_and_margarita/gates/gate_types.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 797 | `omega_engine_woland/the_master_and_margarita/gates/intergates/01_flow_state_hysteresis.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 798 | `omega_engine_woland/the_master_and_margarita/gates/intergates/02_epistemic_surprise_break.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 799 | `omega_engine_woland/the_master_and_margarita/gates/intergates/03_cowardice_evasion_filter.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 800 | `omega_engine_woland/the_master_and_margarita/gates/intergates/04_playful_reversibility_sandbox.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 801 | `omega_engine_woland/the_master_and_margarita/gates/intergates/05_false_urgency_desensitization.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 802 | `omega_engine_woland/the_master_and_margarita/gates/intergates/06_affective_deescalation_rejoin.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 803 | `omega_engine_woland/the_master_and_margarita/gates/intergates/07_manufactured_consensus_audit.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 804 | `omega_engine_woland/the_master_and_margarita/gates/intergates/08_quarantine_recovery_containment.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 805 | `omega_engine_woland/the_master_and_margarita/gates/intergates/09_deception_countermeasure_tie.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 806 | `omega_engine_woland/the_master_and_margarita/gates/intergates/10_terminal_reality_tether.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 807 | `omega_engine_woland/the_master_and_margarita/gates/intergates/README.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 808 | `omega_engine_woland/the_master_and_margarita/operator_registry.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 809 | `omega_engine_woland/the_master_and_margarita/persona_registry.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 810 | `omega_engine_woland/the_master_and_margarita/retinue_presets.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 811 | `omega_engine_woland/the_master_and_margarita/retinue_schedules.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 812 | `omega_engine_woland/the_master_and_margarita/scene_plans/teamwork_retinue_order_v1.json` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 813 | `omega_engine_woland/the_master_and_margarita/scenes.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 814 | `omega_engine_woland/the_master_and_margarita/topology_profiles.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 815 | `omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 816 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/abadonna.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 817 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/aloisy_mogarych.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 818 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/annushka.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 819 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/aphranius.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 820 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/azazello.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 821 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/begemot.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 822 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/bengalsky.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 823 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/berlioz.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 824 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/bezdomny.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 825 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/hella.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 826 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/jeremy.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 827 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/koroviev.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 828 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/levy_matvei.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 829 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/liudmila.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 830 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/margarita.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 831 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/mark_ratslayer.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 832 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/master.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 833 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/natasha.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 834 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/nikanor_bosoy.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 835 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/polina.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 836 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/pontius_pilate.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 837 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/professor_verdict.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 838 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/stravinsky.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 839 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/woland.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 840 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/yaroslava.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 841 | `omega_engine_woland/the_master_and_margarita/wolands_retinue/yeshua.md` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.1–§ 2.2, § 4 |
| 842 | `omega_engine_woland/tools/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 843 | `omega_engine_woland/tools/inventory_git.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 844 | `omega_engine_woland/tools/seat_cover_correspondence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 845 | `omega_engine_woland/tools/seat_cover_scope.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 846 | `omega_engine_woland/tools/verify_seat_cover_inventory.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 847 | `omega_engine_woland/tools/verify_wire_contracts.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 848 | `omega_engine_woland/use_cases/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 849 | `omega_engine_woland/use_cases/act_helpers.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 850 | `omega_engine_woland/use_cases/anti_skill_predispatch.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 851 | `omega_engine_woland/use_cases/auxiliary_queries.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 852 | `omega_engine_woland/use_cases/base_swarm/__init__.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 853 | `omega_engine_woland/use_cases/base_swarm/specializations.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 854 | `omega_engine_woland/use_cases/base_swarm/woland_swarm.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.2, § 4 |
| 855 | `omega_engine_woland/use_cases/bounded_loop.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 856 | `omega_engine_woland/use_cases/bout_recovery.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 857 | `omega_engine_woland/use_cases/bout_service.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 858 | `omega_engine_woland/use_cases/calibration_campaign.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 859 | `omega_engine_woland/use_cases/checked_ddc_reuse.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 860 | `omega_engine_woland/use_cases/claim_ledger_certification_use_case.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 861 | `omega_engine_woland/use_cases/code_pipeline_gate.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 862 | `omega_engine_woland/use_cases/code_repair_benchmark.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 863 | `omega_engine_woland/use_cases/diamond_pullback_gate.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 864 | `omega_engine_woland/use_cases/dispatch_oracle.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 865 | `omega_engine_woland/use_cases/governing_councils_bout_use_case.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 866 | `omega_engine_woland/use_cases/hand_ledger.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 867 | `omega_engine_woland/use_cases/hct_dendroidal_set_run.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 868 | `omega_engine_woland/use_cases/hct_operadic_nerve_run.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 869 | `omega_engine_woland/use_cases/hct_swarm_phase2_run.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 870 | `omega_engine_woland/use_cases/hct_swarm_phase3_run.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 871 | `omega_engine_woland/use_cases/intelligence_digestion/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 872 | `omega_engine_woland/use_cases/intelligence_digestion/archive_custody.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 873 | `omega_engine_woland/use_cases/intelligence_digestion/archive_operations.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 874 | `omega_engine_woland/use_cases/intelligence_digestion/corpora_scraper.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 875 | `omega_engine_woland/use_cases/intelligence_digestion/digestion_models.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 876 | `omega_engine_woland/use_cases/intelligence_digestion/digestion_service.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 877 | `omega_engine_woland/use_cases/intelligence_digestion/finding_extraction.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 878 | `omega_engine_woland/use_cases/intelligence_digestion/harvest_operations.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 879 | `omega_engine_woland/use_cases/intelligence_digestion/lifecycle_operations.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 880 | `omega_engine_woland/use_cases/intelligence_digestion/omc_dag_miner.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 881 | `omega_engine_woland/use_cases/intelligence_digestion/paper_review_miner.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 882 | `omega_engine_woland/use_cases/intelligence_digestion/transfer_custody.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 883 | `omega_engine_woland/use_cases/intelligence_miner.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 884 | `omega_engine_woland/use_cases/intergate_transition.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 885 | `omega_engine_woland/use_cases/mub6_target_c3_run.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 886 | `omega_engine_woland/use_cases/multi_round_critique_service.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 887 | `omega_engine_woland/use_cases/nomos_compliance_use_case.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 888 | `omega_engine_woland/use_cases/omc_dag_intake.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 889 | `omega_engine_woland/use_cases/persistence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 890 | `omega_engine_woland/use_cases/pfp_workflows.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 891 | `omega_engine_woland/use_cases/product_mgmt_bout_use_case.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 892 | `omega_engine_woland/use_cases/project_human_problem.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 893 | `omega_engine_woland/use_cases/prompt_family_replay.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 894 | `omega_engine_woland/use_cases/providers/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 895 | `omega_engine_woland/use_cases/providers/completion.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.1, § 5 |
| 896 | `omega_engine_woland/use_cases/report_operation.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 897 | `omega_engine_woland/use_cases/research/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 898 | `omega_engine_woland/use_cases/research/code_panel_driver.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 899 | `omega_engine_woland/use_cases/research/code_plan.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 900 | `omega_engine_woland/use_cases/research/harness_campaign.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 901 | `omega_engine_woland/use_cases/research/live_residual.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 902 | `omega_engine_woland/use_cases/research/merge_apply.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 903 | `omega_engine_woland/use_cases/research/multi_job_isolation.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 904 | `omega_engine_woland/use_cases/research/package_digest.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 905 | `omega_engine_woland/use_cases/research/package_export.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 906 | `omega_engine_woland/use_cases/research/paper_plan.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 907 | `omega_engine_woland/use_cases/research/skill_panel_driver.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 908 | `omega_engine_woland/use_cases/research/stage5_on_demand.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 909 | `omega_engine_woland/use_cases/research/stage_driver.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 910 | `omega_engine_woland/use_cases/research/warm_cache.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 911 | `omega_engine_woland/use_cases/research_swarm/repo_wide_coda_lggr_auditor.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 912 | `omega_engine_woland/use_cases/researcher/__init__.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 913 | `omega_engine_woland/use_cases/researcher/researcher_swarm.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.2, § 5 |
| 914 | `omega_engine_woland/use_cases/rsi_host_rule.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 915 | `omega_engine_woland/use_cases/run_graph.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 916 | `omega_engine_woland/use_cases/scenes/woland_bout_use_case.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 917 | `omega_engine_woland/use_cases/scripted_swarm_wave.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 918 | `omega_engine_woland/use_cases/self_digestion.py` | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 3.3, § 5 |
| 919 | `omega_engine_woland/use_cases/skill_run_persistence.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 920 | `omega_engine_woland/use_cases/software_dev_bout_use_case.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 921 | `omega_engine_woland/use_cases/swarm_action.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 922 | `omega_engine_woland/use_cases/swarm_lab_admission.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 923 | `omega_engine_woland/use_cases/swarm_lab_replay.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 924 | `omega_engine_woland/use_cases/teamwork.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 925 | `omega_engine_woland/use_cases/teamwork/actions.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 926 | `omega_engine_woland/use_cases/teamwork/allowance.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 927 | `omega_engine_woland/use_cases/teamwork/brief.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 928 | `omega_engine_woland/use_cases/teamwork/finding.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 929 | `omega_engine_woland/use_cases/teamwork/legacy.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 930 | `omega_engine_woland/use_cases/teamwork/run.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 931 | `omega_engine_woland/use_cases/teamwork/trace_v3.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 932 | `omega_engine_woland/use_cases/teamwork/verdict.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 933 | `omega_engine_woland/use_cases/teamwork_pfp.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 934 | `omega_engine_woland/use_cases/teamwork_reports.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 935 | `omega_engine_woland/use_cases/teamwork_schedule.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4, § 4 |
| 936 | `omega_engine_woland/use_cases/thanatos_bout_use_case.py` | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 2.4–§ 2.5, § 4 |
| 937 | `omega_engine_woland/use_cases/triangle_transport.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |
| 938 | `omega_engine_woland/use_cases/yardstick.py` | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 2.4–§ 2.6, § 4 |

---

## 2. `omega_engine/crates_rs/` (`56 / 56` In-Scope Crates, `tests/` Subdirs & `1,603 / 1,603` Manifest Files)

Workspace manifest: `omega_engine/crates_rs/Cargo.toml` (**60** workspace members = **59** crates + `tests`). **56** crates are in scope (**12** in [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) + **44** in [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md)), and **3** leaf domain scaffolds (`omega_biology`, `omega_economics`, `omega_machine_learning`; `153` crate files + `3` test files = `156` total) are excluded from deep review and documented in [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 5.4`. All **4,049** in-scope files on disk (`4,047` in `05`/`06` + `2` shared `include!` root helpers; `4,049 + 156 = 4,205` total workspace files) are accounted for below.

### 2.1 Workspace Root Files, All 59 Workspace Crates (`56` In-Scope + `3` Excluded) & All `60` `tests/` Subdirectories

#### Workspace Root & Shared Helper Files (4 Root Files + `tests/Cargo.toml`)

| File Path (`anomalon`) | Role | Covering Document & Section |
|---|---|---|
| `omega_engine/crates_rs/Cargo.toml` | Workspace manifest (60 members: 59 crates + `tests`) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) `§ 1.1`, `§ 5.1`; [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 2.1` |
| `omega_engine/crates_rs/Cargo.lock` | Workspace dependency lockfile (`[LOCAL_WIP]` +1 line delta) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) `§ 4.3` (`[LOCAL_WIP]`) |
| `omega_engine/crates_rs/contract_shapes_build.rs` | Shared `include!` build-time packet contract shape enforcer | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 3.4` (`build.rs` enforcement via `omega_contracts`) |
| `omega_engine/crates_rs/jcs_subset.rs` | Shared `include!` deterministic JCS subset canonicalizer & limits checker | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 3.4` (`include!`d by `omega_contracts` / policy crates) |
| `omega_engine/crates_rs/tests/Cargo.toml` | Unified integration test crate manifest | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) `§ 5.1`; [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 5.1`–`§ 5.3` |

#### All 56 In-Scope Crates + 3 Excluded Leaf Scaffolds (with `tests/` Subdirectory Counts)

| Crate / Scope Group | Crate Directory (`anomalon`) | Crate Files | `tests/` Subdir & Count | Covering Document & Section |
|---|---|---:|---|---|
| M3 Manifest (12) | `omega_engine/crates_rs/omega_woland/` | 128 | `omega_engine/crates_rs/tests/omega_woland/` (140) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.1, § 5.2.1 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_woland_bench/` | 29 | `omega_engine/crates_rs/tests/omega_woland_bench/` (12) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.2, § 5.2.2 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_symbol_game/` | 131 | `omega_engine/crates_rs/tests/omega_symbol_game/` (54) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.3, § 5.2.3 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_symbol_game_runtime/` | 80 | `omega_engine/crates_rs/tests/omega_symbol_game_runtime/` (27) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.4, § 5.2.4 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_sandbox/` | 5 | `omega_engine/crates_rs/tests/omega_sandbox/` (3) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.5, § 5.2.5 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_replay/` | 20 | `omega_engine/crates_rs/tests/omega_replay/` (8) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.6, § 5.2.6 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_task_harness/` | 7 | `omega_engine/crates_rs/tests/omega_task_harness/` (1) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.7 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_id_run/` | 6 | None (0) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.8 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_mcp_client/` | 5 | `omega_engine/crates_rs/tests/omega_mcp_client/` (3) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.9 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_context_verify/` | 4 | `omega_engine/crates_rs/tests/omega_context_verify/` (2) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.10 |
| M3 Manifest (12) | `omega_engine/crates_rs/omega_intelligence/` | 7 | None (0) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.11 |
| M3 Manifest (12) | `omega_engine/crates_rs/alpha_engine/` | 15 | `omega_engine/crates_rs/tests/alpha_engine/` (2) | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.7, § 5.2.12 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_contracts/` | 106 | `omega_engine/crates_rs/tests/omega_contracts/` (32) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.4, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_policy/` | 15 | `omega_engine/crates_rs/tests/omega_policy/` (10) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.4, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_certifiers/` | 13 | `omega_engine/crates_rs/tests/omega_certifiers/` (5) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.4, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_terminalizers/` | 3 | `omega_engine/crates_rs/tests/omega_terminalizers/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.4, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_state/` | 24 | `omega_engine/crates_rs/tests/omega_state/` (108) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.5, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_pipelines/` | 11 | `omega_engine/crates_rs/tests/omega_pipelines/` (6) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.5, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_engines/` | 41 | `omega_engine/crates_rs/tests/omega_engines/` (8) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.5, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_local_green_global_red_lggr/` | 29 | `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/` (10) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.5, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_operad_canon/` | 9 | None (0) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.1, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_operad_theory/` | 37 | `omega_engine/crates_rs/tests/omega_operad_theory/` (9) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.1, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_operads/` | 15 | `omega_engine/crates_rs/tests/omega_operads/` (20) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.1, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/pfp_operads/` | 171 | None (0) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.1, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_epistemic_immune_system/` | 24 | `omega_engine/crates_rs/tests/omega_epistemic_immune_system/` (24) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.2, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/pfp_immune/` | 5 | None (0) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.2, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_prompt_civilization/` | 33 | `omega_engine/crates_rs/tests/omega_prompt_civilization/` (18) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.3, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_prompt_workbench/` | 22 | `omega_engine/crates_rs/tests/omega_prompt_workbench/` (14) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.3, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_wdp/` | 238 | `omega_engine/crates_rs/tests/omega_wdp/` (310) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.7, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_wdp_action_host/` | 2 | None (0) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.7, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_quantum_physics/` | 203 | `omega_engine/crates_rs/tests/omega_quantum_physics/` (109) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.7, § 5.1 |
| M4 Core Manifest (20) | `omega_engine/crates_rs/omega_mub/` | 165 | `omega_engine/crates_rs/tests/omega_mub/` (289) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.7, § 5.1 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/constants/` | 3 | `omega_engine/crates_rs/tests/constants/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_types/` | 103 | `omega_engine/crates_rs/tests/omega_types/` (21) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_kernel/` | 15 | `omega_engine/crates_rs/tests/omega_kernel/` (3) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_functional/` | 41 | `omega_engine/crates_rs/tests/omega_functional/` (10) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_solvers/` | 69 | `omega_engine/crates_rs/tests/omega_solvers/` (40) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_linear_algebra/` | 83 | `omega_engine/crates_rs/tests/omega_linear_algebra/` (17) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_homology/` | 129 | `omega_engine/crates_rs/tests/omega_homology/` (19) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_holonomy/` | 13 | `omega_engine/crates_rs/tests/omega_holonomy/` (8) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_sheaf_theory/` | 23 | `omega_engine/crates_rs/tests/omega_sheaf_theory/` (6) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_number_theory/` | 38 | `omega_engine/crates_rs/tests/omega_number_theory/` (14) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_lifts/` | 17 | `omega_engine/crates_rs/tests/omega_lifts/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_category_theory/` | 173 | `omega_engine/crates_rs/tests/omega_category_theory/` (19) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_homotopy_type_theory/` | 24 | `omega_engine/crates_rs/tests/omega_homotopy_type_theory/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_majorana/` | 25 | `omega_engine/crates_rs/tests/omega_majorana/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Transitive In-Scope (15) | `omega_engine/crates_rs/omega_measurement/` | 9 | `omega_engine/crates_rs/tests/omega_measurement/` (2) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.2 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_finite_probability/` | 17 | `omega_engine/crates_rs/tests/omega_finite_probability/` (6) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_combinatorics/` | 9 | `omega_engine/crates_rs/tests/omega_combinatorics/` (4) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_general_relativity/` | 49 | `omega_engine/crates_rs/tests/omega_general_relativity/` (9) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_fusion_categories/` | 12 | `omega_engine/crates_rs/tests/omega_fusion_categories/` (3) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_lie_theory/` | 20 | `omega_engine/crates_rs/tests/omega_lie_theory/` (17) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.8, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_higher_category_theory/` | 20 | `omega_engine/crates_rs/tests/omega_higher_category_theory/` (19) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.6, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_chemistry/` | 54 | `omega_engine/crates_rs/tests/omega_chemistry/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.6, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_language_census/` | 6 | None (0) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.6, § 5.3 |
| M4 Additional In-Scope (9) | `omega_engine/crates_rs/omega_search/` | 27 | `omega_engine/crates_rs/tests/omega_search/` (1) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 3.6, § 5.3 |
| Excluded Scaffold (3) | `omega_engine/crates_rs/omega_biology/` | 48 | `omega_engine/crates_rs/tests/omega_biology/` (1, excluded) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 5.4 (Excluded leaf domain scaffold) |
| Excluded Scaffold (3) | `omega_engine/crates_rs/omega_economics/` | 64 | `omega_engine/crates_rs/tests/omega_economics/` (1, excluded) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 5.4 (Excluded leaf domain scaffold) |
| Excluded Scaffold (3) | `omega_engine/crates_rs/omega_machine_learning/` | 41 | `omega_engine/crates_rs/tests/omega_machine_learning/` (1, excluded) | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) § 5.4 (Excluded leaf domain scaffold) |

#### Shared & Integration `tests/` Subdirectories Covered in Doc 05 (8 Non-Crate-Named + 10 Crate-Named = 18 Subdirs, 266 Files)

| Test Subdirectory (`anomalon`) | File Count | Covering Document & Section |
|---|---:|---|
| `omega_engine/crates_rs/tests/omega_woland/` | 140 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_woland_bench/` | 12 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_symbol_game/` | 54 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/` | 27 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_context_verify/` | 2 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_replay/` | 8 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_task_harness/` | 1 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_sandbox/` | 3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/omega_mcp_client/` | 3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/alpha_engine/` | 2 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/e2e_anomalon_pfp/` | 1 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/adversarial/` | 2 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/common/` | 2 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/e2e/` | 1 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/integration/` | 1 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/probes/` | 4 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/receipts/` | 1 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |
| `omega_engine/crates_rs/tests/fix01_paired_fixtures/` | 2 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) § 2.8, § 5.3 |

*(All files inside the 24 additional crates [`979` files] and all `57` in-scope `tests/` subdirectories [`266` in Doc 05 + `1,196` in Doc 06 = `1,462` files; plus `3` excluded scaffold test files and `tests/Cargo.toml` = `1,466` total under `tests/`] are inventoried verbatim in [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) `§ 5.3` and [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) `§ 5.1`–`§ 5.3`.)*

### 2.2 Verbatim Manifest Inventory (`crates_rs_related.txt`: `1,603 / 1,603` Files Across `32` Crates)

| # | Crate | File Path (`anomalon`) | Covering Document | Section(s) |
|---:|---|---|---|---|
| 1 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 2 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/bin/alpha.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 3 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/branch.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 4 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/candidates.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 5 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/claim_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 6 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/engine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 7 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/grades.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 8 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/iso.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 9 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/jsonfmt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 10 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 11 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/pipeline.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 12 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/proposer.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 13 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/receipt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 14 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/receipts/alpha_engine_receipt.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 15 | `alpha_engine` | `omega_engine/crates_rs/alpha_engine/src/web.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.12 |
| 16 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 17 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/authority_minting.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 18 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/c005_decode_checks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 19 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/certificate_boundary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 20 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/checked_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 21 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/closure_certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 22 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/counterfeit_detection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 23 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 24 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/mathematical_claim.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 25 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/meron_certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 26 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/meron_hamiltonian_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 27 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/operator_closure_certifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 28 | `omega_certifiers` | `omega_engine/crates_rs/omega_certifiers/src/phi1_certifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 29 | `omega_context_verify` | `omega_engine/crates_rs/omega_context_verify/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.10 |
| 30 | `omega_context_verify` | `omega_engine/crates_rs/omega_context_verify/src/bin/omega_context_verify.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.10 |
| 31 | `omega_context_verify` | `omega_engine/crates_rs/omega_context_verify/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.10 |
| 32 | `omega_context_verify` | `omega_engine/crates_rs/omega_context_verify/src/offline_bundle.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.10 |
| 33 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 34 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/build.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 35 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/EvidenceExport.lean` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 36 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/ec16c_pilot_inject.sh` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 37 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/ec16c_pilot_injections.txt` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 38 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/injections.md` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 39 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/obl04_correspondence.md` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 40 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 41 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_spec.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 42 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/artifact_policy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 43 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/audit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 44 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/audit_declarations.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 45 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/authorization_basis.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 46 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/bin/attest_build.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 47 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/bin/evidence_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 48 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/binding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 49 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/build_attestation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 50 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/certificate_promotion.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 51 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/contract_descriptors.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 52 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/contract_images.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 53 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/contract_property_witnesses.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 54 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/contracts_contract.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 55 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/corpus_ids.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 56 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/council_canon.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 57 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/council_decision_wire.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 58 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/council_standard_decision.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 59 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/descriptors.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 60 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/descriptors_bindings.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 61 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/descriptors_laws.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 62 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/descriptors_product_spine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 63 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 64 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_artifacts.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 65 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_generate_macros.py` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 66 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_generated.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 67 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_governance.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 68 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_blackrod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 69 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_errors.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 70 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_woland.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 71 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/enforcement_macros.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 72 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/evidence_manifest.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 73 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/file_contract_substring.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 74 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/functional_property_witnesses.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 75 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/improvement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 76 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/improvement_canonical_json.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 77 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/improvement_ids.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 78 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/improvement_types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 79 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/in_code_contracts.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 80 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/kinds.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 81 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 82 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/mub_domain_ownership.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 83 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/no_authority.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 84 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/nomos_urn.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 85 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/nomos_urn_golden_parity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 86 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/normal_forms.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 87 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/omega_contract_binding_audit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 88 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/operator_gauge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 89 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/published_corpus.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 90 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 91 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_math_corpus.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 92 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_projections.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 93 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_v1_loader.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 94 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_v1_types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 95 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_v1_validate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 96 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/registry_v1_vocabulary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 97 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 98 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/runtime_subsystem.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 99 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/schema.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 100 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/sealed.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 101 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/three_role_authority.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 102 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 103 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_analysis.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 104 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_authority_laws.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 105 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_candidates.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 106 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_evidence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 107 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_execution.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 108 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_fixed_layer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 109 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_governance.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 110 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_identity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 111 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_intake.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 112 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_operators.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 113 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_representation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 114 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/traits_structure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 115 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 116 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validate_architecture.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 117 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 118 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_artifact.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 119 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_assertions.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 120 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_decision.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 121 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_file_audit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 122 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_generated.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 123 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_invariant_atlas.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 124 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_lean_obligations.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 125 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 126 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_rules.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 127 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_source_bindings.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 128 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_validator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 129 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/validation_violation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 130 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 131 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_capability.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 132 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_directive.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 133 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_empirical.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 134 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_evidence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 135 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_law_checker.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 136 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_property_macros.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 137 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_totality_macros.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 138 | `omega_contracts` | `omega_engine/crates_rs/omega_contracts/src/witness_witness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 139 | `omega_engines` | `omega_engine/crates_rs/omega_engines/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 140 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/cycle_aware.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 141 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/engine_invariants.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 142 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/engine_stream.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 143 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/everett.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 144 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/examples/benchmarks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 145 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/examples/replays.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 146 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/examples/replays/cases.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 147 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 148 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/licensed_commit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 149 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/multipath_iterator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 150 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/obstruction_branch_search.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 151 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/obstruction_metrics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 152 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/obstruction_runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 153 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/operator_algebra_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 154 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/prompt_intake_engine.rs.parked` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 155 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/complex_quantum_density_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 156 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/cycle_space_projector.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 157 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/dda_orbit_state_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 158 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 159 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density_config.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 160 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density_diagnostics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 161 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density_error.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 162 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density_from_h1.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 163 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/density_matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 164 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/entropy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 165 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/eqcm_deliberation_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 166 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/gomc_diagnostics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 167 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/graph_density.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 168 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/harmonic_density.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 169 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 170 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/packed_density_operator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 171 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/process_matrix_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 172 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/prompt_density.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 173 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/quantum_channel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 174 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/quantum_density_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 175 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/quantum_geometry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 176 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/quantum_information_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 177 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/reasoning_density.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 178 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/residual_density_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 179 | `omega_engines` | `omega_engine/crates_rs/omega_engines/src/quantum/semantic_geometry_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 180 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 181 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 182 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation_ports.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 183 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation_use_case.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 184 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 185 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/allostery.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 186 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/anti_skill.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 187 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/authenticated.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 188 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/authorization_envelope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 189 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/bin/sign_capability_registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 190 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/capability_registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 191 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/clonal_selection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 192 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/danger_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 193 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/formulary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 194 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/host_checks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 195 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/host_health.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 196 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/independence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 197 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 198 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/normalization.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 199 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/pfp_turn_loop.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 200 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/pharmacy_search.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 201 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 202 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/signal_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 203 | `omega_epistemic_immune_system` | `omega_engine/crates_rs/omega_epistemic_immune_system/src/thymus.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 204 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 205 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/src/bin/omega_id_run.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 206 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/src/deposit.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 207 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 208 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/src/run.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 209 | `omega_id_run` | `omega_engine/crates_rs/omega_id_run/src/seed.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.8 |
| 210 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 211 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 212 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/lifecycle.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 213 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/manifest.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 214 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/port.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 215 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/refusal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 216 | `omega_intelligence` | `omega_engine/crates_rs/omega_intelligence/src/retention.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.11 |
| 217 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 218 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/adequacy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 219 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/bound_measurement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 220 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/descent.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 221 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/finite_cases.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 222 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/finite_geometry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 223 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/history.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 224 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 225 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 226 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_iv.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 227 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_overlay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 228 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_v.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 229 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_vi.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 230 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 231 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/linear.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 232 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/matrix_path_kernel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 233 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/prime_seam.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 234 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 235 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/record.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 236 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/recurrence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 237 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 238 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/signature.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 239 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/wire.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 240 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/streaming.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 241 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 242 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verdict.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 243 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verified_continuation_context_v2.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 244 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verified_continuation_context_v2_refusal_store.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 245 | `omega_local_green_global_red_lggr` | `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/witnesses.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 246 | `omega_mcp_client` | `omega_engine/crates_rs/omega_mcp_client/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.9 |
| 247 | `omega_mcp_client` | `omega_engine/crates_rs/omega_mcp_client/src/bin/mcp_listing_check.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.9 |
| 248 | `omega_mcp_client` | `omega_engine/crates_rs/omega_mcp_client/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.9 |
| 249 | `omega_mcp_client` | `omega_engine/crates_rs/omega_mcp_client/src/listing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.9 |
| 250 | `omega_mcp_client` | `omega_engine/crates_rs/omega_mcp_client/src/stdio.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.9 |
| 251 | `omega_mub` | `omega_engine/crates_rs/omega_mub/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 252 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub6_conj2_verifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 253 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub6_gap_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 254 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub6_prompt05_campaign_checks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 255 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub6_smale_sentry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 256 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_continuous_manifold_residue.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 257 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_deep_run.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 258 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_dita_seed_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 259 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_grand_unified_verifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 260 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_haagerup_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 261 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_karlsson_volume_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 262 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_quadratic_lift.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 263 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_deltoid_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 264 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_triad_search.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 265 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_tao_confluence_verifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 266 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/mub_tao_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 267 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/omega_mub_emit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 268 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/bin/omega_mub_verify_all.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 269 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/deep_run/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 270 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/deep_run/tests.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 271 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_deformation_invariance_probe.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 272 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_path_b_gate_candidates.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 273 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_second_basepoint_probe.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 274 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/balanced_quadratic_coefficients_20261011.jsonl` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 275 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub6_prompt05_campaign_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 276 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_flat_extension_rank_obstruction_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 277 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_karlsson_volume_cover.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 278 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_executable_system.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 279 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_gauged_executable_system.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 280 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_gauged_lean_coefficients.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 281 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_lean_coefficients.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 282 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_4_gap_propagation_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 283 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a10_global_cover_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 284 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a11_orbit_exhaustiveness_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 285 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a12_smale_sentry_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 286 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a13_grand_synthesis_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 287 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a2_deltoid_cusp_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 288 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a8_collar_boundary_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 289 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a9_haagerup_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 290 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_b2_global_gluing_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 291 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_b3_manifold_integration_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 292 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_g1_matolcsi_conjecture2_receipt.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 293 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/quadratic_lift_coefficients_20261011.jsonl` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 294 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/source_manifest.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 295 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_collar_boundary.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 296 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_constants.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 297 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_continuous_chaining.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 298 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_continuous_manifold_residue.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 299 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_deltoid_cusp.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 300 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_g1_variety.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 301 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_gap_propagation.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 302 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_gap_solver.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 303 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_global_gluing.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 304 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_grand_synthesis.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 305 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_haagerup.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 306 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_karlsson_volume_cover.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 307 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_manifold_integration.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 308 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_moment_ledger.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 309 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_orbit_exhaustiveness.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 310 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_szollosi_deltoid_cover.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 311 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/fixtures/omega_mub_verify_all.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 312 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 313 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/basis_gluing_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 314 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/campaign/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 315 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/census/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 316 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/char_two_parametric_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 317 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d10_gtfoc_cross_validation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 318 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d10_wall_status.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 319 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_curvature_cochain.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 320 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_deformation_invariance_probe.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 321 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_deformation_invariance_probe_b.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 322 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_lift_repair.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 323 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_maurer_cartan.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 324 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_obstruction_cohomology.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 325 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_path_b_gate_candidates.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 326 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_second_basepoint_probe.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 327 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 328 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos_gram.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 329 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos_real.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 330 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_tangent_obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 331 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_gtfoc_wall_cross_validation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 332 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/d6_sos_float_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 333 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/dual_witness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 334 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/exact/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 335 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/extension.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 336 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/float_check/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 337 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/global_atlas.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 338 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/gtfoc_float_wall.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 339 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/gtor_gttc_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 340 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/local_transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 341 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 342 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_atlas_c2.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 343 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_balanced_table_replay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 344 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_basis_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 345 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_basis_extension_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 346 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_chm_registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 347 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_claim_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 348 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_boundary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 349 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 350 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 351 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_constants.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 352 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/anchor.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 353 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/curve.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 354 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 355 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_homotopy_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 356 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_manifold_residue.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 357 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 358 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover_run.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 359 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover_tree.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 360 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cyclotomic_enclosure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 361 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree2_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 362 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree4_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 363 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree6_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 364 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree8_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 365 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_deltoid_cusp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 366 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_deltoid_cusp_asymptotics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 367 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_dita_seed_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 368 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_f6_chart.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 369 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_f6_external_b3.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 370 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_field.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 371 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_firewall.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 372 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_fixtures.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 373 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_flat_extension_certifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 374 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_frame_potential.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 375 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_g1_variety.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 376 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_gap_propagation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 377 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_global_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 378 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_global_gluing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 379 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_grand_synthesis.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 380 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_groebner_slice_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 381 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_haagerup.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 382 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_haagerup_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 383 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_hyper_gramian.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 384 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_interval_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 385 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_karlsson_volume_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 386 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_manifold_integration.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 387 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matolcsi_weiner_conj2.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 388 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matrix6.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 389 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matrix_residuals.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 390 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_moduli_atlas.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 391 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_moment_ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 392 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_multi_chart_cocycle.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 393 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_nerve_chaining.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 394 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_normalized_triples.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 395 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_orbit_exhaustiveness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 396 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_prompt05_campaign_checks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 397 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_quad_sdp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 398 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_quadratic_lift.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 399 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_r1_parametric_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 400 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_r7_positivstellensatz_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 401 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_smale_sentry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 402 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_sporadic_chm_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 403 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_deltoid_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 404 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_executable.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 405 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_t5_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 406 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_chart.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 407 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_confluence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 408 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_cover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 409 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_obstruction_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 410 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_zerorel_variety.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 411 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/operator_ladder.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 412 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/omega_native/szollosi_triad_solver.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 413 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/primitive_map.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 414 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/python.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 415 | `omega_mub` | `omega_engine/crates_rs/omega_mub/src/runtime_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 416 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 417 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/canon/operad_canon.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 418 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/src/bin/operad_canon.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 419 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 420 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/src/render.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 421 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/src/subcolour.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 422 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/src/types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 423 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/tests/canon.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 424 | `omega_operad_canon` | `omega_engine/crates_rs/omega_operad_canon/tests/wire_reader.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 425 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 426 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/applications/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 427 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/applications/oeas_workflow_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 428 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/catalog/operad_colours.v1.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 429 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/deformation/bar_cobar.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 430 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/deformation/cooperad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 431 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/deformation/koszul_duality.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 432 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/deformation/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 433 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/deformation/quadratic_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 434 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/colored_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 435 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/colour.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 436 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/colour_catalog.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 437 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 438 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/monoidal_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 439 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/operation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 440 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/planar_tree.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 441 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/foundation/span_operand.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 442 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/geometric/en_algebra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 443 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 444 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/geometric/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 445 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/canonical.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 446 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/capability.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 447 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/cells.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 448 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 449 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/model.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 450 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/obligations.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 451 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/observer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 452 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/reindex.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 453 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/result.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 454 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/terms.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 455 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/kernel/trace.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 456 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 457 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/python.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 458 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/realization/algebra_over_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 459 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/realization/associativity_witness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 460 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/realization/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 461 | `omega_operad_theory` | `omega_engine/crates_rs/omega_operad_theory/src/realization/module_over_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 462 | `omega_operads` | `omega_engine/crates_rs/omega_operads/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 463 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/compose.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 464 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/estate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 465 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/graph.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 466 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/immune_guards.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 467 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/immune_ports.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 468 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 469 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/op_inventory.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 470 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/operad_runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 471 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/planar.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 472 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/policy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 473 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/skill_garden.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 474 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/skill_listing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 475 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/workflow.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 476 | `omega_operads` | `omega_engine/crates_rs/omega_operads/src/workflow_quotient.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 477 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 478 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/bounded_rewrite.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 479 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/coda_gtla.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 480 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/coda_gtlanf.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 481 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/finite_lambda_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 482 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/kleisli.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 483 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 484 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/loop_step.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 485 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/report_route.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 486 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/rewrite_scheduler.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 487 | `omega_pipelines` | `omega_engine/crates_rs/omega_pipelines/src/runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 488 | `omega_policy` | `omega_engine/crates_rs/omega_policy/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 489 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/bin/omega_policy_manifest_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 490 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/bin/policy_gate_eval.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 491 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/closure_regime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 492 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/custody_manifest.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 493 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/evaluation_hierarchy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 494 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/jcs.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 495 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 496 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/local_ci_gates.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 497 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/pr_audit/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 498 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/pr_audit/refute.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 499 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/pr_audit/verify.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 500 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/pr_audit/wire.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 501 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/trichotomy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 502 | `omega_policy` | `omega_engine/crates_rs/omega_policy/src/xi_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 503 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 504 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/antimorphism.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 505 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/civilization.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 506 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/convergence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 507 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/crossover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 508 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/domain.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 509 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/ecology.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 510 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/evidence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 511 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/fitness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 512 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/forge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 513 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/genealogy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 514 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/allostery.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 515 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/clonal.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 516 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/complement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 517 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/danger_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 518 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/mhc.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 519 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 520 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/proofreading.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 521 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/thymus.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 522 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immune/treg.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 523 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/immunity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 524 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/lamarckian.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 525 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/learning_signals.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 526 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 527 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/matching.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 528 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/metabolism.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 529 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/pharmacy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 530 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/prompt_family.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 531 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/prompt_family_v2.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 532 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/rank.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 533 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/rank_port.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 534 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/record.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 535 | `omega_prompt_civilization` | `omega_engine/crates_rs/omega_prompt_civilization/src/society.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 536 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 537 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/apply.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 538 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/bin/ab_workbench.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 539 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/bin/record_demo.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 540 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/catalog/procurement_response.schema.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 541 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/catalog/workbench_ops.v1.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 542 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/check.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 543 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/extract.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 544 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 545 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/ops.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 546 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/package.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 547 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/prepare.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 548 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/prompts.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 549 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/quantum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 550 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/receipt.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 551 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/restart.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 552 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/revision.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 553 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/tiered.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 554 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/topology.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 555 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/trajectory.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 556 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/util.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 557 | `omega_prompt_workbench` | `omega_engine/crates_rs/omega_prompt_workbench/src/zip.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.3, § 5.1 |
| 558 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 559 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/adaptive_integrator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 560 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/algebraic_qft.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 561 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/ancilla_capacity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 562 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/anyon.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 563 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/anyon_model.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 564 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/atomic_dirac_lamb_hartree_fock.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 565 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/bell_state.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 566 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/bin/emit_pfp_workpads.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 567 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 568 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/branch_finegraining.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 569 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/busch_effects.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 570 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/cancellation_certificates.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 571 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/carrier_tests.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 572 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/chain_histories.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 573 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/classical_storage.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 574 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/classical_structure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 575 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/cochain_repair_code.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 576 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 577 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/commutator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 578 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/commuting_observables.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 579 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/completely_positive_map.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 580 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/complex_realification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 581 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 582 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/composition_quantum_bound.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 583 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/composition_tensor_mub.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 584 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 585 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/contextuality_obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 586 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/continuous_time_locality_limit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 587 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/continuum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 588 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/cptp_channels_stinespring.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 589 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/cptp_trajectory_verifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 590 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/dagger_category.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 591 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/decoherence_functional.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 592 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/density_matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 593 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/derivation_dag_witnesses.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 594 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/difference_transport_channel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 595 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/dirac_gamma_admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 596 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/dynamics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 597 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/dynamics_dichotomy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 598 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/embedding_relativity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 599 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/engine_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 600 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/entanglement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 601 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/entropy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 602 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/everett.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 603 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 604 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/exact_entropy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 605 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 606 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/exact_instrument.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 607 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/exact_operator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 608 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/feynman_diagram.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 609 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/fidelity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 610 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_bell_extension.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 611 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_bell_preparation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 612 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 613 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_geometry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 614 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_report_dynamics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 615 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_schrodinger_step.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 616 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/finite_spinfoam.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 617 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/four_wall_reconstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 618 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/frame_function_polytope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 619 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/frobenius_algebra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 620 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/gauge_cochain_complex.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 621 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/gaussian_frame_readout.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 622 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/ghz_state.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 623 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 624 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/grover.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 625 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/growth_refinement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 626 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_picture.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 627 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_representation_uniqueness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 628 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/hermitian_spectral.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 629 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/higher_dim.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 630 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/hilbert_space.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 631 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 632 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/instrument_repeatability.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 633 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/instruments.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 634 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/kochen_specker.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 635 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/kraus_operators.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 636 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/lattice_dirac_doubling.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 637 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/lattice_gauge_manybody_benchmark.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 638 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 639 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/local_operator_algebra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 640 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/majorization.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 641 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 642 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/measurement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 643 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/measurement_update.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 644 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/meron_source_field.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 645 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/meron_spatial_source.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 646 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/meron_time_refinement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 647 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/modular_tensor_category.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 648 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 649 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/algebra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 650 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/carrier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 651 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/char_two.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 652 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/char_two_weyl_board.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 653 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 654 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_completion_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 655 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_controls.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 656 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_tensor_family_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 657 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/d10_controls.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 658 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/dimension_stratification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 659 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/finite_projector_control.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 660 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/gtmur_projector_ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 661 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/hilbert_transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 662 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/non_cyclic_falser.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 663 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 664 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_gauss_certificate_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 665 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_controls.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 666 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_field_theorem_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 667 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_parametric_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 668 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_weyl.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 669 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_weyl.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 670 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/prime_controls.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 671 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/prime_power_gtmur_boundary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 672 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/projector_algebra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 673 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/mub/spectral_lift.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 674 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/no_cloning.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 675 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/no_signalling.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 676 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/norm_approximation_frontier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 677 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/observable.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 678 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/operational_axiom_selection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 679 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/packed_hermitian.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 680 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/pair_exchange_characters.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 681 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 682 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 683 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/path_integral.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 684 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/pauli.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 685 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/pauli_context_table.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 686 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/pauli_spin_statistics_graph.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 687 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/perturbation_theory.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 688 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/phase_averaged_shadow.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 689 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 690 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/phase_estimation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 691 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/phase_readout.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 692 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 693 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/power_rule_outcomes.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 694 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/process_matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 695 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/product_defect_bound.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 696 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/projective_preservers.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 697 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/purification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 698 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/qddc.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 699 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/qed_weak_hadronic_finite_maps.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 700 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_channel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 701 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_correlation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 702 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_entropy_cone.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 703 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_hamiltonian.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 704 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 705 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/algebraic_bound_state_spectra.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 706 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/electroweak_dfm_weinberg_control.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 707 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 708 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/foundational_derivation_closure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 709 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/page_wootters_tsirelson_wigner.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 710 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/page_wootters_tsirelson_wigner/cyclotomic_rings.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 711 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/qcd_beta0_wilson_confinement_control.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 712 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/ravera_dfm_finite_to_continuum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 713 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/vacuum_polarization_lamb_shift.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 714 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_mutual_information.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 715 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_regge_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 716 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_relative_entropy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 717 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_state.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 718 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quantum_walk.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 719 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 720 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/qubit_bloch_map.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 721 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/r_matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 722 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/refinement_subsystem_tower.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 723 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/regge_gravity_ghz_chern_finite_maps.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 724 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 725 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 726 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/residual_density_calculus.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 727 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/richardson.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 728 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/s_matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 729 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/scattering_amplitude.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 730 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/sector_conditioning.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 731 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/separating_predictions.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 732 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/shor.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 733 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/signed_sampling.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 734 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/simplicial_entropy_schedule.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 735 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/spin_area_spectrum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 736 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/spin_structure_obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 737 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/stabilizer_code_distance.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 738 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/stinespring_dilation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 739 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/stochastic_unitary_boundary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 740 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/superselection_sector.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 741 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/teleportation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 742 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/tensor_commuting_correlation_frontier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 743 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 744 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/time_sliced_action_shadow.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 745 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/tomography.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 746 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/topological_quantum_computing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 747 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/toric_code.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 748 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/tower.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 749 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/tower_topological_completion.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 750 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/tower_walk_validator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 751 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 752 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 753 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/trace_observer_certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 754 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/transport_isometry_orbits.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 755 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/u1_gauge_triviality.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 756 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 757 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/unitary_operator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 758 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/w_state.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 759 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/wigner.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 760 | `omega_quantum_physics` | `omega_engine/crates_rs/omega_quantum_physics/src/yang_baxter_equation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 761 | `omega_replay` | `omega_engine/crates_rs/omega_replay/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 762 | `omega_replay` | `omega_engine/crates_rs/omega_replay/data/semconv_genai_pin.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 763 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/append_log.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 764 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/dual_trace_memory.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 765 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 766 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/otlp_projection.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 767 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/record_log.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 768 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/replay_harness.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 769 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/replay_hash.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 770 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/retention.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 771 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/run_folder.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 772 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/run_trace.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 773 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/secret_scrubber.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 774 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/subtree_cache.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 775 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/t3_authority.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 776 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/trace.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 777 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/trace_config.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 778 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/trace_paths.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 779 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/trace_policy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 780 | `omega_replay` | `omega_engine/crates_rs/omega_replay/src/trace_writer.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.6, § 5.2.6 |
| 781 | `omega_sandbox` | `omega_engine/crates_rs/omega_sandbox/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 5.2.5 |
| 782 | `omega_sandbox` | `omega_engine/crates_rs/omega_sandbox/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 5.2.5 |
| 783 | `omega_sandbox` | `omega_engine/crates_rs/omega_sandbox/src/main.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 5.2.5 |
| 784 | `omega_sandbox` | `omega_engine/crates_rs/omega_sandbox/src/posix.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 5.2.5 |
| 785 | `omega_sandbox` | `omega_engine/crates_rs/omega_sandbox/src/windows.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 5.2.5 |
| 786 | `omega_state` | `omega_engine/crates_rs/omega_state/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 787 | `omega_state` | `omega_engine/crates_rs/omega_state/src/application_convergence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 788 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda1_classifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 789 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda2_degree_shift.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 790 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda3_lift_license.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 791 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda4_transition_coverage.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 792 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda6_defect_terminalization.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 793 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda7_migration_bundle.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 794 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda8_import_oracle_firewall.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 795 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda_corpus_migration.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 796 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda_foundations_registry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 797 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda_gtla_protocol.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 798 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda_gtla_run_receipt.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 799 | `omega_state` | `omega_engine/crates_rs/omega_state/src/coda_gtla_t26_glue.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 800 | `omega_state` | `omega_engine/crates_rs/omega_state/src/delta2_closure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 801 | `omega_state` | `omega_engine/crates_rs/omega_state/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 802 | `omega_state` | `omega_engine/crates_rs/omega_state/src/operator_registry_runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 803 | `omega_state` | `omega_engine/crates_rs/omega_state/src/published_series_agreement.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 804 | `omega_state` | `omega_engine/crates_rs/omega_state/src/research_claim_binding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 805 | `omega_state` | `omega_engine/crates_rs/omega_state/src/research_program_common.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 806 | `omega_state` | `omega_engine/crates_rs/omega_state/src/software_change_profile.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 807 | `omega_state` | `omega_engine/crates_rs/omega_state/src/sprint_governance.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 808 | `omega_state` | `omega_engine/crates_rs/omega_state/src/task_admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 809 | `omega_state` | `omega_engine/crates_rs/omega_state/src/witness_receipt_dag.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 5.1 |
| 810 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 811 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/build.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 812 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/context/observation_cost.codex_pin.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 813 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/anthropic_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 814 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/anti_skill_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 815 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/architecture_dag.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 816 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/arms.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 817 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi2.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 818 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi3.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 819 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi4.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 820 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_wall_functionals.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 821 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/certifiers.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 822 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/challenge.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 823 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/coda.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 824 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/admission.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 825 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/attestation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 826 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/limits.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 827 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 828 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/observation_cost.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 829 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/record.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 830 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/refusal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 831 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/registry.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 832 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/context/replay.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 833 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/continuum.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 834 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/coupled_relational_operad.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 835 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/daemon.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 836 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/ddc.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 837 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/decode_v2.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 838 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/derivation_dag_witnesses.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 839 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/compile.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 840 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/machine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 841 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 842 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 843 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/coda.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 844 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/dda.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 845 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/debate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 846 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/grammar.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 847 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/guard.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 848 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/library.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 849 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/manifold.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 850 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 851 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/modular.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 852 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/ooutwire.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 853 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/probing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 854 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/retraction.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 855 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/epics/transport.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 856 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/foundation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 857 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/foundation/dda.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 858 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/foundation/extension.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 859 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/foundation/packet.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 860 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/foundation/repair.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 861 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/functional.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 862 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/genesis.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 863 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/genesis_reports.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 864 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/genesis_resolution.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 865 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/glyph_trajectory.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 866 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/graph.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 867 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 868 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/host/frontier.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 869 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/host/intake.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 870 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/host/prime_execution.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 871 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 872 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/council.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 873 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/decode_controls.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 874 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/evidence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 875 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/exact.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 876 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/level_engine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 877 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/majorana_math.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 878 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_functional.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 879 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_homology.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 880 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_matrix.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 881 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/normal_forms.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 882 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/oeos.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 883 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/operads.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 884 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/paper_rules.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 885 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_aggregates.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 886 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_cochain.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 887 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 888 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_immune.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 889 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_math.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 890 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_tower.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 891 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/policy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 892 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/ports.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 893 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/pr_audit.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 894 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/presentations.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 895 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/qddc.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 896 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/qm_classical.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 897 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/requests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 898 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 899 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/wire.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 900 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/woland_domain.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 901 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/invoke/workflow.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 902 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/jcs.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 903 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/lggr.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 904 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 905 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/main.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 906 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/mcp.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 907 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/measurement_certificate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 908 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/model.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 909 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/mssn_sn_stages.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 910 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/mssn_tower.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 911 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/mssn_tower_tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 912 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/pinned_permutation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 913 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/policy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 914 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/port_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 915 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/prime.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 916 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/projection.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 917 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/prompt_geometry_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 918 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/protocol.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 919 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/public_runs.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 920 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/reply_control.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 921 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/report_operation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 922 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/research_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 923 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/review.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 924 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/run.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 925 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/server.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 926 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/signed_transport.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 927 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/wdp_kernel.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 928 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/wdp_observation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 929 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/wdp_packet.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 930 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/wire_limits.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 931 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_checker.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 932 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_checker_tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 933 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_command.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 934 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_custody.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 935 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 936 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_live_admission.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 937 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_scoring.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 938 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/woland_support.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 939 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/work.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 940 | `omega_symbol_game` | `omega_engine/crates_rs/omega_symbol_game/src/workbench_routes.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 5.2.3 |
| 941 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 942 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/build.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 943 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 944 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/code_change.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 945 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/code_change_goldens.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 946 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/llm_turn.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 947 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/llm_turn_goldens.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 948 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 949 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/answer.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 950 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/canonical.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 951 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 952 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/prompt_operads.v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 953 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/review_checks.v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 954 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/work_prices.v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 955 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 956 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 957 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/commands.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 958 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 959 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/validation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 960 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/curriculum.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 961 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/decode_control.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 962 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/density.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 963 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/diff_parser.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 964 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/driver.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 965 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/f2.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 966 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/homology_holonomy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 967 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/immune_fence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 968 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/interface.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 969 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/jcs.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 970 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 971 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 972 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/main.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 973 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/mine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 974 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/modular.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 975 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/operad.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 976 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/operand.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 977 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/packet_wire.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 978 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/packets.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 979 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/code_tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 980 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/deposit.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 981 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/latex.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 982 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/lean.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 983 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/math_claims.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 984 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 985 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/notebooks.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 986 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/package.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 987 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/packaging.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 988 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/pandoc.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 989 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/review.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 990 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/supplement.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 991 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/text.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 992 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/golden.v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 993 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/host_stage_golden.v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 994 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/host_stages.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 995 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 996 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/pyval.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 997 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 998 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/text.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 999 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_task_turn.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1000 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/prompt_artifact.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1001 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/prompt_turn.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1002 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rational.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1003 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/refusal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1004 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/research_evidence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1005 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1006 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/operation_tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1007 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/peak.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1008 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/permutation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1009 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/reduction.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1010 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/tests.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1011 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/scoring_frontier.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1012 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/scratch_board.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1013 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/certificate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1014 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/input.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1015 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1016 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/solver.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1017 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/strict_json.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1018 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/symbol_game_host.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1019 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/synthesis_dag.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1020 | `omega_symbol_game_runtime` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/turn.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 5.2.4 |
| 1021 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1022 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/arena.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1023 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/harness_event_v1.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1024 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1025 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/receipt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1026 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/route_binding.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1027 | `omega_task_harness` | `omega_engine/crates_rs/omega_task_harness/src/task_machine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.7, § 5.2.7 |
| 1028 | `omega_terminalizers` | `omega_engine/crates_rs/omega_terminalizers/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 1029 | `omega_terminalizers` | `omega_engine/crates_rs/omega_terminalizers/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 1030 | `omega_terminalizers` | `omega_engine/crates_rs/omega_terminalizers/src/pointed_classifier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 5.1 |
| 1031 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1032 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/action_observation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1033 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/amplitude_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1034 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/application_kernel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1035 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/authority_gap.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1036 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/genesis_extension.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1037 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/obl04_correspondence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1038 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/omega_coda_cli.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1039 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/omega_dda_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1040 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/omega_ddc_parse.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1041 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/omega_operad_mcp.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1042 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_history.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1043 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_search.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1044 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/bridges.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1045 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/calibrated_reports.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1046 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/calibration_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1047 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/carrier_binding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1048 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/clock_adequacy_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1049 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/cochains.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1050 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/coda_gtla.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1051 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/diagnostic_routing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1052 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/k_cell_projection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1053 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer1_foc.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1054 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer2_mur.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1055 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer3_cs.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1056 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer4_cs_q.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1057 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer5_q.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1058 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer6_a.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1059 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer7_or.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1060 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer8_fda.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1061 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/layer9_coda_gtla.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1062 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1063 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/pipeline.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1064 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1065 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/authority.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1066 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/bridge_admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1067 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/bridge_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1068 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/coda_cs_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1069 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/coda_stack.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1070 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/continuum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1071 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/descent.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1072 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/errors.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1073 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/finite_qm_types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1074 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/finite_shadow_exact.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1075 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1076 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1077 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1078 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/probe.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1079 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/product_vertical_slice.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1080 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/spectral_layer_binding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1081 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/spectral_membrane.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1082 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1083 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/q/zeta.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1084 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/coda/types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1085 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/composition.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1086 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/connection.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1087 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/covering_edge_descent.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1088 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/agent_contract.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1089 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_alphabet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1090 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_trace.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1091 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1092 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/episode.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1093 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1094 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/motif.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1095 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/move_network.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1096 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1097 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/non_authority.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1098 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1099 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/parser.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1100 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/sprint_trajectory_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1101 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/ddc/transition_effects.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1102 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/difference.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1103 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/distinct_image_completion.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1104 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/dyadic_character_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1105 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/empirical_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1106 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/empirical_repair.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1107 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/error.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1108 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/balance_preserving_edits.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1109 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/finite_derivations.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1110 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/genesis_bell.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1111 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/genesis_construction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1112 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/guarded_chain_transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1113 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/prime_rosetta_report.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1114 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/question_preserving_encoding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1115 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/sparse_guarded_transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1116 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/examples/witnessed_reasoning_replay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1117 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/fenchel_duality.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1118 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/finite_cost_report.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1119 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/functional_classification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1120 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/gauge_classification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1121 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_admission_execution.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1122 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_balance_transition.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1123 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_bell.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1124 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_carrier.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1125 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_computation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1126 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_construction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1127 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_future_compression.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1128 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_gauge_result.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1129 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_geometry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1130 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_guard_report.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1131 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_guarded_history.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1132 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_joint_dynamics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1133 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_marked_result.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1134 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_observer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1135 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_ongoing_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1136 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_passage.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1137 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_primitive_execution.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1138 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_questions.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1139 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_realification_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1140 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_refusal.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1141 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_report_runtime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1142 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_report_runtime/tests.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1143 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_source_execution.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1144 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_translation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1145 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/genesis_transport_descent.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1146 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1147 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport/sparse.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1148 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/institution.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1149 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/institution_ic.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1150 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/instrument_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1151 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/joint_support_recovery.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1152 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/kan_wdp_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1153 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/legacy_observer_adapters.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1154 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/legacy_six_observer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1155 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1156 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/measurement_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1157 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/meron_field_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1158 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/meron_time_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1159 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/mutation_suite.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1160 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/observation_cost.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1161 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/observer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1162 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/observer_adapter_completeness.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1163 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/observer_site.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1164 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/observer_world_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1165 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1166 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/path_kernel_gluing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1167 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/phi1_coda_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1168 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/phi1_d_sel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1169 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/po000_projection_obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1170 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/policy_observer_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1171 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/presheaf.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1172 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/descent_engine.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1173 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/domain_adapters.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1174 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/finite_routing.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1175 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/licensed_lift_gate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1176 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1177 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1178 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0_admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1179 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0_conformance.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1180 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_1.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1181 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_2.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1182 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_candidate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1183 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_scope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1184 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/prime_algos/rosetta.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1185 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitive_axiomatics.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1186 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/admission.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1187 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/cochain_presentation.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1188 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/covering_edge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1189 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/family_bound.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1190 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/gauge_coupling_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1191 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/main.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1192 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/matrix.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1193 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1194 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/observer_carriers.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1195 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/projection_factor.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1196 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/rational.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1197 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/replica_hierarchy.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1198 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/retraction_geometry.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1199 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/transfer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1200 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/automorphism.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1201 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/bin/genesis_replay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1202 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/boundary.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1203 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/bounds.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1204 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/budget.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1205 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/candidate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1206 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/canonical.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1207 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/census.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1208 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/certificate.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1209 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/certification.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1210 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/closure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1211 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/context.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1212 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/enumeration.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1213 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/event.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1214 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/export.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1215 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/hash.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1216 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/hidden.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1217 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/imposition.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1218 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/judgment.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1219 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/license.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1220 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/main.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1221 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/mark.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1222 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/measure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1223 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/menu.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1224 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/minima.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1225 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/mod.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1226 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/observer.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1227 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/obstruction.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1228 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/omega.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1229 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/outside.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1230 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/panel.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1231 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/profile.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1232 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/reading.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1233 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/refusal.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1234 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/regime.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1235 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/renaming.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1236 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/repair.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1237 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/replay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1238 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/response.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1239 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/retention.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1240 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/role.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1241 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/scope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1242 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/separability.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1243 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/supply.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1244 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/support.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1245 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/terminal.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1246 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/testkit.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1247 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/token.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1248 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/tree.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1249 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/primitives/world.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1250 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/profile_evaluator.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1251 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/proposal_admission_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1252 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/quantum_geometries.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1253 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/question_preserving_encoding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1254 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/rational_phase_bridge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1255 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/relational_retention.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1256 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/retention.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1257 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/self_reference_adapter.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1258 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/solver_of_solvers.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1259 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/sql_normal_form.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1260 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/stochastic_package.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1261 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/tolerance_retention.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1262 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/types.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1263 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/wdp_kernel_check.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1264 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/wdp_lggr_chromatic.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1265 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/wdp_rust_routes.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1266 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/wdp_source_packet.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1267 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1268 | `omega_wdp` | `omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning_replay.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1269 | `omega_wdp_action_host` | `omega_engine/crates_rs/omega_wdp_action_host/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1270 | `omega_wdp_action_host` | `omega_engine/crates_rs/omega_wdp_action_host/src/main.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.7, § 5.1 |
| 1271 | `omega_woland` | `omega_engine/crates_rs/omega_woland/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1272 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/abstention_receipt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1273 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/act_capture.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1274 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/action_observation_checker.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1275 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/algorithm_metadata.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1276 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/authorization.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1277 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bin/woland_check_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1278 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bin/woland_dialectic.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1279 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bin/woland_gluing_check.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1280 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bout_auxiliary.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1281 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bout_boundary.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1282 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/bout_claim_terms_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1283 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/candidate_checks.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1284 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/candidate_proposals.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1285 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/carrier.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1286 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/carrier_digits.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1287 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/carrier_framing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1288 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/check_output_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1289 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/checker_ports.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1290 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/claim_terms.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1291 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/complete_bout.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1292 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/council.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1293 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/council_layout_v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1294 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/custody.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1295 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/descent_gate.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1296 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/dialectic.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1297 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/evidence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1298 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/evidence_parse.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1299 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/exact.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1300 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/gateway.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1301 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/gauge_break.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1302 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/gluing_wal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1303 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/independent_witness.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1304 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/instruction_plan.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1305 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/intergates.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1306 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/intergates_source_contract.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1307 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/jcs.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1308 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/journal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1309 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/journal_store.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1310 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/kernel_observation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1311 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/ledger.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1312 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1313 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/literature_receipt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1314 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/mam.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1315 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/mam_voices_v1.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1316 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/model_json.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1317 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/native_gate_summary.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1318 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/novella.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1319 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/observation_identity.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1320 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/obstruction_identification.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1321 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/oears_job.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1322 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/oewas_oeeis_bridge.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1323 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/out_of_model_guard.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1324 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/pfp_gateway.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1325 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/pinned_derivation_dag_17dab78b.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1326 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/primary_gates.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1327 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/process_observation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1328 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1329 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/raw_store.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1330 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/request.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1331 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/response.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1332 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/tool_round.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1333 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/anthropic/transport.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1334 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/budget.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1335 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/credentials.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1336 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/direct.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1337 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1338 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/provider_output_schema_cases.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1339 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/request.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1340 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/providers/transport.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1341 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/receipt.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1342 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/recovery.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1343 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/render_record.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1344 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1345 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/canonical.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1346 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/invalidation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1347 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/mission.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1348 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1349 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/occurrence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1350 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/pack.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1351 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/phase.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1352 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/response_schema.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1353 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/routing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1354 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_loop/state.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1355 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/research_policy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1356 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/residual_ledger.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1357 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/residual_licensing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1358 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/routing.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1359 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/run_folder_store.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1360 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/run_persistence.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1361 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/run_reporting.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1362 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/scene_orchestration.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1363 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/scene_plan.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1364 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/scoring_ports.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1365 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/seat_cover.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1366 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/sign_gauge_endpoints.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1367 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/skill_run.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1368 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/soundness.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1369 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/specialization.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1370 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/canonical.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1371 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/ddc.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1372 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/ddc_tape_evaluator.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1373 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/diagnostics.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1374 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/emission.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1375 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/evaluation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1376 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/exact.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1377 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/file_adapters.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1378 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/genealogy.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1379 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1380 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/numpy_rng.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1381 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/numpy_ziggurat.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1382 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/oscillation.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1383 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/packets.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1384 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/ports.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1385 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/receipt_replay.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1386 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/run.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1387 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/run_swarm.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1388 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/scheduler.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1389 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/synthetic_diagnostic.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1390 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/stage/topology.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1391 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/supplied_time.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1392 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/finding.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1393 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/gluing_checkpoint.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1394 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1395 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/mt19937.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1396 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/seat_marginal.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1397 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/teamwork/yardstick.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1398 | `omega_woland` | `omega_engine/crates_rs/omega_woland/src/wire_json.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.1, § 5.2.1 |
| 1399 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/Cargo.toml` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1400 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/README.md` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1401 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/config/admission_rule_a.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1402 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/config/phase1_spec.json` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1403 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/answer.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1404 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/arms.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1405 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/bin/woland_bench.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1406 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/composite.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1407 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/ddc_rows.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1408 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/disguise.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1409 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/error.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1410 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/grade.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1411 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/host_solve.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1412 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/instance.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1413 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/formulary.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1414 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/mine.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1415 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/mod.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1416 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/reuse.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1417 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/transport.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1418 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/learn/warm.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1419 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/ledger.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1420 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/lib.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1421 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/manifest.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1422 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/model_port.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1423 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/replay.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1424 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/report.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1425 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/runner.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1426 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/script.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1427 | `omega_woland_bench` | `omega_engine/crates_rs/omega_woland_bench/src/seed.rs` | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.2, § 5.2.2 |
| 1428 | `pfp_immune` | `omega_engine/crates_rs/pfp_immune/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 1429 | `pfp_immune` | `omega_engine/crates_rs/pfp_immune/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 1430 | `pfp_immune` | `omega_engine/crates_rs/pfp_immune/src/main.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 1431 | `pfp_immune` | `omega_engine/crates_rs/pfp_immune/tests/parity_tests.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 1432 | `pfp_immune` | `omega_engine/crates_rs/pfp_immune/tests/wire_reader.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.2, § 5.1 |
| 1433 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/Cargo.toml` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1434 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/README.md` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1435 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/check.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1436 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/envelope.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1437 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/failure.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1438 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/family_judge.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1439 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/family_next.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1440 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/grounding.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1441 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/judge.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1442 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/laws.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1443 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/ledger_after_first_run.jsonl` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1444 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/load.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1445 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/loaded.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1446 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/mining.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1447 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/repair/request.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1448 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/repair/source/answer.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1449 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/repair/source/control.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1450 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/run.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1451 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/trial.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1452 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/witness.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1453 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/examples/witness_turn.json` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1454 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/bin/pfp_operad.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1455 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/datum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1456 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/envelope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1457 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/exact.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1458 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1459 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/attempts.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1460 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/cochain.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1461 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/domains.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1462 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/duality.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1463 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/fence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1464 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/immune.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1465 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/labelled.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1466 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/layer4.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1467 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/layer5.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1468 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/layer678.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1469 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/monic.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1470 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/pattern.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1471 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/reading.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1472 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/sealed.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1473 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf06.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1474 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf07.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1475 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf08.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1476 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf09.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1477 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf10.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1478 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf11.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1479 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf12.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1480 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf13.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1481 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf14.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1482 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf15.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1483 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf16.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1484 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf17.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1485 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf18.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1486 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf20.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1487 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf21.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1488 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf22.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1489 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf23.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1490 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf24.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1491 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf25.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1492 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf26.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1493 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf27.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1494 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf28.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1495 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf29.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1496 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf30.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1497 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf31.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1498 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf32.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1499 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf33.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1500 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf34.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1501 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf35.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1502 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf36.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1503 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf37.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1504 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf38.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1505 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf39.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1506 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf40.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1507 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf42.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1508 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf43.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1509 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf44.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1510 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf45.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1511 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf46.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1512 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf47.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1513 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf48.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1514 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/wf49.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1515 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/families/xor.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1516 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/graph.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1517 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/grounding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1518 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/host.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1519 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/judge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1520 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/laws.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1521 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/learning.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1522 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1523 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/lib.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1524 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/loading.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1525 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/mining.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1526 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/patch.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1527 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/perm.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1528 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/remaining_claim_closure.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1529 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/repair.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1530 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/running.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1531 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/term.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1532 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/turns.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1533 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/src/workshop.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1534 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/attempts.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1535 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/cochain.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1536 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/datum.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1537 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/domains.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1538 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/duality.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1539 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/envelope.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1540 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/exact.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1541 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/families.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1542 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/fence.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1543 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/graph.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1544 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/grounding.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1545 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/host.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1546 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/immune.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1547 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/judge.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1548 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/labelled.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1549 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/laws.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1550 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/layer4.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1551 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/layer5.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1552 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/layers678.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1553 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/learning.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1554 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/ledger.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1555 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/loading.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1556 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/mining.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1557 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/monic.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1558 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/patch.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1559 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/pattern.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1560 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/perm.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1561 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/repair.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1562 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/running.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1563 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/sealed.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1564 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/turns.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1565 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf06.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1566 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf07.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1567 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf08.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1568 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf09.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1569 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf10.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1570 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf11.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1571 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf12.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1572 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf13.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1573 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf14.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1574 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf16.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1575 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf17.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1576 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf18.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1577 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf20.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1578 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf21.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1579 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf23.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1580 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf24.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1581 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf25.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1582 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf26.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1583 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf27.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1584 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf29.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1585 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf30.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1586 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf31.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1587 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf32.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1588 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf33.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1589 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf35.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1590 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf36.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1591 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf38.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1592 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf39.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1593 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf40.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1594 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf42.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1595 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf43.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1596 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf44.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1597 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf45.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1598 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf46.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1599 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf47.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1600 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wf48.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1601 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/wire_reader.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1602 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/workshop.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |
| 1603 | `pfp_operads` | `omega_engine/crates_rs/pfp_operads/tests/xor.rs` | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.1, § 5.1 |

---

## 3. `omega_engine_pfp/` (`2,812 / 2,812` Manifest Files + `11,557` Total Disk Accounting)

All files under `omega_engine_pfp/` (`[MAIN_ea049b0a]`) are covered by [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md). Total disk file count is **11,557** (**1,829** in `omega_engine_pfp_core.txt` + **983** in `omega_engine_pfp_level_engine_code.txt` = **2,812** manifest files, plus **8,745** non-manifest files).

### 3.1 Complete Directory-Level Accounting (`11,557` Total Disk Files)

| Subset / Directory (`anomalon`) | Manifest Core | Manifest `level_engine` | Non-Manifest Disk | Total Disk | Covering Document & Section |
|---|---:|---:|---:|---:|---|
| `omega_engine_pfp_core.txt` distinct files (see § 3.3 verbatim table) | 1,519 | 0 | 0 | 1,519 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.1`–`§ 3.5`, `§ 5.1.1` |
| `omega_engine_pfp/infrastructure/adapters/mssn_research/checkers/` (`stage_000`–`stage_100`, § 3.2) | 101 | 0 | 0 | 101 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/` (`mss-000`–`mss-100`, § 3.2) | 101 | 0 | 0 | 101 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `omega_engine_pfp/infrastructure/reach/data/v1/receipts/` (`19L57G1/` + `19L57G1+harness/`, § 3.2) | 108 | 0 | 0 | 108 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `omega_engine_pfp_level_engine_code.txt` distinct files (see § 3.4 verbatim table) | 0 | 113 | 0 | 113 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/adapters/` (`L*` and `T*` series, § 3.2) | 0 | 108 | 0 | 108 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/v1/bindings/adapters/` (`L*` and `T*` series, § 3.2) | 0 | 108 | 0 | 108 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/payload/` (`327` manifest code/doc + `324` JSON assets, § 3.2) | 0 | 327 | 324 | 651 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/lifts/` (3 JSON files verbatim in § 3.4) | 0 | 0 | 3 | 3 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/v1/payload/` + remaining `v1/` (`327` `v1/payload/` manifest + `1,376` non-manifest across `v1/`; `108` `v1/bindings/adapters/` + `53` distinct `v1/` files accounted in rows above = `1,864` total `v1/`) | 0 | 327 | 1,376 | 1,703 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/infrastructure/level_engine/v2/` (`bindings/` 652, `bundles/` 319, `lean/` 63, `validation/` 3, `manifest.json` 1) | 0 | 0 | 1,038 | 1,038 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `omega_engine_pfp/tests/demo_004/` (`a_mechanism/` through `f_program_synthesis/`, `finite_qm_derivation_pfp/`, `harness_tests/`, root) | 0 | 0 | 6,004 | 6,004 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 5.1.2` |
| **Grand Total (`omega_engine_pfp/`)** | **1,829** | **983** | **8,745** | **11,557** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 5.1` |

### 3.2 Homogeneous Numbered / Hash / Payload Series (Explicit Prefix & Range Rules)

Per `SPEC.md` § 5.1 Gate 1.4, only the following homogeneous series use explicit unambiguous prefix/range rules with exact counts (all other manifest files are listed verbatim in § 3.3 and § 3.4):

| Series ID | Directory Prefix (`anomalon`) | Exact Inclusion Rule | Exact Count | Covering Document & Section |
|---|---|---|---:|---|
| `stage_000..100` | `omega_engine_pfp/infrastructure/adapters/mssn_research/checkers/` | `stage_000.py` through `stage_100.py` (contiguous 3-digit zero-padded indices `000`–`100`; non-numbered `.py` files in this dir are verbatim in § 3.3) | **101** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `mss-000..100` | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/` | `mss-000.json` through `mss-100.json` (contiguous 3-digit zero-padded indices `000`–`100`; non-numbered fixtures in this dir are verbatim in § 3.3) | **101** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `reach/data/v1/receipts/` | `omega_engine_pfp/infrastructure/reach/data/v1/receipts/` | All files under `omega_engine_pfp/infrastructure/reach/data/v1/receipts/19L57G1/` (**22** receipt JSON/index files) and `omega_engine_pfp/infrastructure/reach/data/v1/receipts/19L57G1+harness/` (**86** receipt JSON/index files) | **108** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.1` |
| `level_engine/adapters/` (`L*` and `T*` series) | `omega_engine_pfp/infrastructure/level_engine/adapters/` | `L000.py` through `L100.py` excluding `L012.py` and `L020.py` (**99** files) + `T023.py`, `T058.py`, `T059.py`, `T060.py`, `T061.py`, `T062.py`, `T065.py`, `T066.py`, `T072.py` (**9** files); `__init__.py` is verbatim in § 3.4 | **108** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `level_engine/v1/bindings/adapters/` (`L*` and `T*` series) | `omega_engine_pfp/infrastructure/level_engine/v1/bindings/adapters/` | `L000.py` through `L100.py` excluding `L012.py` and `L020.py` (**99** files) + `T023.py`, `T058.py`, `T059.py`, `T060.py`, `T061.py`, `T062.py`, `T065.py`, `T066.py`, `T072.py` (**9** files) | **108** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `level_engine/payload/` (manifest + non-manifest) | `omega_engine_pfp/infrastructure/level_engine/payload/` | All manifest `.py` and `RESTATEMENT.md` files (**327**: `__init__.py`, `lists.py`, `shared.py` + `108` level subdirs x 3 files `RESTATEMENT.md`, `__init__.py`, `spec.py`) + **324** non-manifest JSON/data files | **651** *(327 manifest)* | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `level_engine/v1/payload/` (manifest + non-manifest) | `omega_engine_pfp/infrastructure/level_engine/v1/payload/` | All manifest `.py` and `RESTATEMENT.md` files (**327**: `__init__.py`, `lists.py`, `shared.py` + `108` level subdirs x 3 files `RESTATEMENT.md`, `__init__.py`, `spec.py`) + **376** non-manifest JSON/data files | **703** *(327 manifest)* | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `level_engine/v1/` (non-manifest remaining subdirs) | `omega_engine_pfp/infrastructure/level_engine/v1/` | Non-manifest files in `bindings/` (**654**), `bundles/` (**319**), `engine/` (**5**), `lean/` (**2**), `lifts/` (**3**), `predictions/` (**9**), plus `HISTORY.json`, `PINS.json`, `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `pyproject.toml`, `.gitattributes`, `.gitignore` (**8**); combined with `376` non-manifest `v1/payload/` = **1,376** non-manifest (`+ 488` manifest = **1,864** total `v1/`) | **1,000** *(+376 `v1/payload/` = 1,376)* | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `level_engine/v2/` | `omega_engine_pfp/infrastructure/level_engine/v2/` | Packaged v2 generated snapshot: `bindings/` (**652**), `bundles/` (**319**), `lean/` (**63**), `validation/` (**3**), `manifest.json` (**1**) | **1,038** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 3.5`, `§ 5.1.2` |
| `tests/demo_004/` | `omega_engine_pfp/tests/demo_004/` | Relocated curriculum verification corpus: `a_mechanism/` (**59**), `b_cohomology/` (**1,436**), `c_quantum/` (**1,395**), `d_physics_mtheory/` (**1,288**), `e_formal_math/` (**1,263**), `f_program_synthesis/` (**544**), `finite_qm_derivation_pfp/` (**14**), `harness_tests/` (**2**), root (**3**) | **6,004** | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) `§ 5.1.2` |

### 3.3 `omega_engine_pfp_core.txt` Distinct Files (`1,519` Files Verbatim)

All `1,519` distinct files outside the three homogeneous series (`101 + 101 + 108 = 310`; `1,519 + 310 = 1,829`):

| # | File Path (`anomalon`) | Covering Document | Section(s) |
|---:|---|---|---|
| 1 | `omega_engine_pfp/CLEAN_ARCHITECTURE_AUDIT.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 2 | `omega_engine_pfp/CONTEXT.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 3 | `omega_engine_pfp/PILOT_CORPUS_RETIRED.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 4 | `omega_engine_pfp/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 5 | `omega_engine_pfp/RETIRED_TESTS.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 6 | `omega_engine_pfp/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 7 | `omega_engine_pfp/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 8 | `omega_engine_pfp/controllers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 9 | `omega_engine_pfp/controllers/code_change_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 10 | `omega_engine_pfp/controllers/pfp_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 11 | `omega_engine_pfp/controllers/prompt_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 12 | `omega_engine_pfp/controllers/symbol_game_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 13 | `omega_engine_pfp/controllers/symbol_game_engine.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 14 | `omega_engine_pfp/controllers/turn_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 15 | `omega_engine_pfp/controllers/turn_driver_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 16 | `omega_engine_pfp/convergence/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 17 | `omega_engine_pfp/convergence/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 18 | `omega_engine_pfp/convergence/convergence_manifest.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 19 | `omega_engine_pfp/convergence/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 20 | `omega_engine_pfp/convergence/tests/test_convergence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 21 | `omega_engine_pfp/convergence/verify.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 22 | `omega_engine_pfp/documentation/CLAUDE_HANDOVER_FINITE_COCHAIN_V8.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 23 | `omega_engine_pfp/documentation/adversary/threat_model.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 24 | `omega_engine_pfp/documentation/braid_tournament.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 25 | `omega_engine_pfp/documentation/detector_adequacy/lock_da_001.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 26 | `omega_engine_pfp/documentation/detector_adequacy/lock_da_001_stage_b.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 27 | `omega_engine_pfp/documentation/detector_adequacy/prereg_da_001.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 28 | `omega_engine_pfp/documentation/detector_adequacy/results/local_b1_2026-10-15/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 29 | `omega_engine_pfp/documentation/detector_adequacy/results/local_b1_2026-10-15/local_summary.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 30 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 31 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/SHA256SUMS` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 32 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/stage_a_rows.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 33 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/stage_a_summary.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 34 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_b_2026-10-15/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 35 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_b_2026-10-15/summary.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 36 | `omega_engine_pfp/documentation/detector_adequacy/results/stage_b_2026-10-15/traces.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 37 | `omega_engine_pfp/documentation/empirical_gate_play.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 38 | `omega_engine_pfp/documentation/empirical_observations_20261014.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 39 | `omega_engine_pfp/documentation/finite_cochain_v8_protocol.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 40 | `omega_engine_pfp/documentation/finite_cochain_v8_results.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 41 | `omega_engine_pfp/documentation/finite_cochain_v9_protocol.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 42 | `omega_engine_pfp/documentation/finite_qm_preflight_review_20261109.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 43 | `omega_engine_pfp/documentation/finite_qm_preflight_validation_20261109.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 44 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/antibodies.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 45 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/census.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 46 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/curriculum_000_006.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 47 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/curriculum_007_012.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 48 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/custody_tests.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 49 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/execution_receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 50 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/metadata_tests.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 51 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/pfp_architecture.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 52 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/pilots_mub20.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 53 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/pilots_outer.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 54 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/source_manifest.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 55 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_evidence/woland_tests.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 56 | `omega_engine_pfp/documentation/oepfp_v1_1_rc_specification.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 57 | `omega_engine_pfp/documentation/pfp_consolidation_plan.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 58 | `omega_engine_pfp/documentation/pfp_epic_closeout.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 59 | `omega_engine_pfp/documentation/pfp_migration_and_integration_plan.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 60 | `omega_engine_pfp/documentation/pfp_pilot_matrix.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 61 | `omega_engine_pfp/documentation/pfp_preflight.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 62 | `omega_engine_pfp/documentation/pfp_seed_execution.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 63 | `omega_engine_pfp/documentation/pfp_task_turn.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 64 | `omega_engine_pfp/documentation/pfp_workflows.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 65 | `omega_engine_pfp/documentation/qddc_finite_calculus.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 66 | `omega_engine_pfp/documentation/qddc_output_contract_validation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 67 | `omega_engine_pfp/documentation/qddc_validation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 68 | `omega_engine_pfp/documentation/rust_migration/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 69 | `omega_engine_pfp/documentation/rust_migration/file_map.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 70 | `omega_engine_pfp/documentation/rust_migration/validation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 71 | `omega_engine_pfp/documentation_integrity/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 72 | `omega_engine_pfp/documentation_integrity/application.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 73 | `omega_engine_pfp/documentation_integrity/archive_lock_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 74 | `omega_engine_pfp/documentation_integrity/cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 75 | `omega_engine_pfp/documentation_integrity/configuration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 76 | `omega_engine_pfp/documentation_integrity/content_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 77 | `omega_engine_pfp/documentation_integrity/domain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 78 | `omega_engine_pfp/documentation_integrity/domain_constants.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 79 | `omega_engine_pfp/documentation_integrity/drift_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 80 | `omega_engine_pfp/documentation_integrity/education_lock_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 81 | `omega_engine_pfp/documentation_integrity/frontmatter_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 82 | `omega_engine_pfp/documentation_integrity/git_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 83 | `omega_engine_pfp/documentation_integrity/inventory.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 84 | `omega_engine_pfp/documentation_integrity/ledger_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 85 | `omega_engine_pfp/documentation_integrity/markdown_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 86 | `omega_engine_pfp/documentation_integrity/runtime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 87 | `omega_engine_pfp/documentation_integrity/source_classification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 88 | `omega_engine_pfp/documentation_integrity/source_discovery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 89 | `omega_engine_pfp/domain/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 90 | `omega_engine_pfp/domain/admission.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 91 | `omega_engine_pfp/domain/aggregates/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 92 | `omega_engine_pfp/domain/aggregates/artifact_bytes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 93 | `omega_engine_pfp/domain/aggregates/base.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 94 | `omega_engine_pfp/domain/aggregates/code_change_attempt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 95 | `omega_engine_pfp/domain/aggregates/code_change_attestation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 96 | `omega_engine_pfp/domain/aggregates/code_change_bind.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 97 | `omega_engine_pfp/domain/aggregates/code_change_gate_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 98 | `omega_engine_pfp/domain/aggregates/code_change_packets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 99 | `omega_engine_pfp/domain/aggregates/code_change_patch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 100 | `omega_engine_pfp/domain/aggregates/code_change_proposal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 101 | `omega_engine_pfp/domain/aggregates/code_change_repair.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 102 | `omega_engine_pfp/domain/aggregates/code_change_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 103 | `omega_engine_pfp/domain/aggregates/code_change_run_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 104 | `omega_engine_pfp/domain/aggregates/code_change_wire.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 105 | `omega_engine_pfp/domain/aggregates/cycle_balance_aggregate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 106 | `omega_engine_pfp/domain/aggregates/learning_policy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 107 | `omega_engine_pfp/domain/aggregates/llm_turn_aggregate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 108 | `omega_engine_pfp/domain/aggregates/llm_turn_evaluate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 109 | `omega_engine_pfp/domain/aggregates/llm_turn_markdown.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 110 | `omega_engine_pfp/domain/aggregates/llm_turn_run_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 111 | `omega_engine_pfp/domain/aggregates/prompt_artifact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 112 | `omega_engine_pfp/domain/aggregates/research_run_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 113 | `omega_engine_pfp/domain/aggregates/rewriting_aggregate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 114 | `omega_engine_pfp/domain/bounded_contexts/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 115 | `omega_engine_pfp/domain/bounded_contexts/governance/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 116 | `omega_engine_pfp/domain/bounded_contexts/governance/documentation_integrity/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 117 | `omega_engine_pfp/domain/bounded_contexts/governance/documentation_integrity/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 118 | `omega_engine_pfp/domain/bounded_contexts/governance/documentation_integrity/policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 119 | `omega_engine_pfp/domain/bounded_contexts/governance/documentation_integrity/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 120 | `omega_engine_pfp/domain/bounded_contexts/governance/fixtures/negative_mutation_fixtures.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 121 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 122 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/allostery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 123 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/complement.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 124 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 125 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/mhc.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 126 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 127 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/proofreading.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 128 | `omega_engine_pfp/domain/bounded_contexts/governance/immune/turn_loop_wiring.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 129 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 130 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 131 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/authority.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 132 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/authority_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 133 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/entities.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 134 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 135 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/exact_structures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 136 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/foundational_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 137 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/lexical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 138 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/lift_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 139 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 140 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/quantification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 141 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/quantifier_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 142 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/rewriting.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 143 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/rewriting_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 144 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/spectral_geometry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 145 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/grammar/spectral_policies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 146 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 147 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/entities.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 148 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 149 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/invariants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 150 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 151 | `omega_engine_pfp/domain/bounded_contexts/governance/mssn_research/packets/value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 152 | `omega_engine_pfp/domain/bounded_contexts/governance/type_register.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 153 | `omega_engine_pfp/domain/bounded_contexts/mathematics/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 154 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 155 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/ast_cochain_extractor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 156 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/ast_dependency_complex.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 157 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/ast_metrics_evaluator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 158 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/ast_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 159 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/ast_source_parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 160 | `omega_engine_pfp/domain/bounded_contexts/mathematics/ast_cochain/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 161 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 162 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cohomology/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 163 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cohomology/certificate_checker.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 164 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cohomology/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 165 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cohomology/solver.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 166 | `omega_engine_pfp/domain/bounded_contexts/mathematics/cohomology/validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 167 | `omega_engine_pfp/domain/bounded_contexts/mathematics/exact/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 168 | `omega_engine_pfp/domain/bounded_contexts/mathematics/exact/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 169 | `omega_engine_pfp/domain/bounded_contexts/mathematics/exact/native.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 170 | `omega_engine_pfp/domain/bounded_contexts/mathematics/exact/q.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 171 | `omega_engine_pfp/domain/bounded_contexts/mathematics/finite_gauge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 172 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 173 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/carrier.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 174 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 175 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/cycle_balance.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 176 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/ddc.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 177 | `omega_engine_pfp/domain/bounded_contexts/mathematics/homology/qddc.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 178 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 179 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/bqnf_validator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 180 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 181 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/quantum_forms.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 182 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/relational.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 183 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/relational_advanced.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 184 | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/topology.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 185 | `omega_engine_pfp/domain/bounded_contexts/mathematics/quantum/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 186 | `omega_engine_pfp/domain/bounded_contexts/mathematics/quantum/certificate_checker.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 187 | `omega_engine_pfp/domain/bounded_contexts/mathematics/quantum/hamiltonian.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 188 | `omega_engine_pfp/domain/bounded_contexts/mathematics/quantum/pauli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 189 | `omega_engine_pfp/domain/bounded_contexts/mathematics/quantum/stabilizer_solver.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 190 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 191 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/finite_dpo.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 192 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/prompt_containment.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 193 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/rewrites.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 194 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/rewriting_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 195 | `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/wires.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 196 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 197 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/canon.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 198 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/cochain_gradient_hook.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 199 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/encoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 200 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 201 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/guards.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 202 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/iso.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 203 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/kinds.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 204 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/regime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 205 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/regimek.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 206 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/retraction.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 207 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 208 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/simplicial_cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 209 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/structure.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 210 | `omega_engine_pfp/domain/bounded_contexts/mathematics/solvers/tree_cochain_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 211 | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 212 | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower/grammar.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 213 | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower/level_engine.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 214 | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower/parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 215 | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower/registry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 216 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 217 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/decoding/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 218 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/decoding/antimorphism.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 219 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/decoding/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 220 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/dual_witness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 221 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 222 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/compiler.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 223 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/constants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 224 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/entity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 225 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/presenter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 226 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_artifact/value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 227 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 228 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 229 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/cochain_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 230 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/common.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 231 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/diagram_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 232 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/egraph_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 233 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/operadic_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 234 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/raw_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 235 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/relational_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 236 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/structured_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 237 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/symbolic_constraint_binding_v001.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 238 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/symbolic_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 239 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompts/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 240 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompts/compression.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 241 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompts/packets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 242 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompts/prompts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 243 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 244 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/corpus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 245 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/hypothesis.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 246 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/projection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 247 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 248 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/score.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 249 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/routing/search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 250 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/sandbox.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 251 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 252 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/demos.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 253 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/host_stages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 254 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/host_wire.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 255 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/mode_catalog.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 256 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 257 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 258 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/task_families.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 259 | `omega_engine_pfp/domain/bounded_contexts/verification/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 260 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 261 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/ast_cochain_extractor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 262 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/pharmacy_seeder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 263 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/sbe.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 264 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/sbe_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 265 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_dialogue.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 266 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_emitter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 267 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_engine.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 268 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 269 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_packet_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 270 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_packets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 271 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/symbol_game_uns_renderer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 272 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/trace_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 273 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/trace_policy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 274 | `omega_engine_pfp/domain/bounded_contexts/verification/bridge/unified_oe_trace.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 275 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 276 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 277 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/gate_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 278 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 279 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/pfp_calculations.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 280 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/pfp_runtime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 281 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/schema_register.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 282 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/schemas.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 283 | `omega_engine_pfp/domain/bounded_contexts/verification/contracts/staged_operad.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 284 | `omega_engine_pfp/domain/bounded_contexts/verification/decode_controls/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 285 | `omega_engine_pfp/domain/bounded_contexts/verification/decode_controls/checkers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 286 | `omega_engine_pfp/domain/bounded_contexts/verification/decode_controls/schemas.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 287 | `omega_engine_pfp/domain/bounded_contexts/verification/lean_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 288 | `omega_engine_pfp/domain/calculus_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 289 | `omega_engine_pfp/domain/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 290 | `omega_engine_pfp/domain/carrier_decoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 291 | `omega_engine_pfp/domain/cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 292 | `omega_engine_pfp/domain/demos.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 293 | `omega_engine_pfp/domain/diff_parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 294 | `omega_engine_pfp/domain/entities/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 295 | `omega_engine_pfp/domain/entities/airy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 296 | `omega_engine_pfp/domain/entities/airy_projector.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 297 | `omega_engine_pfp/domain/entities/base.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 298 | `omega_engine_pfp/domain/entities/candidate_artifact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 299 | `omega_engine_pfp/domain/entities/cemetery_entry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 300 | `omega_engine_pfp/domain/entities/coboundary_score.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 301 | `omega_engine_pfp/domain/entities/cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 302 | `omega_engine_pfp/domain/entities/cochain_projector.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 303 | `omega_engine_pfp/domain/entities/cycle_balance.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 304 | `omega_engine_pfp/domain/entities/gate_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 305 | `omega_engine_pfp/domain/entities/lab.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 306 | `omega_engine_pfp/domain/entities/obstruction.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 307 | `omega_engine_pfp/domain/entities/obstruction_ledger_event.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 308 | `omega_engine_pfp/domain/entities/oesos_evidence_bundle.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 309 | `omega_engine_pfp/domain/entities/packet_envelope.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 310 | `omega_engine_pfp/domain/entities/problem.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 311 | `omega_engine_pfp/domain/entities/process_event.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 312 | `omega_engine_pfp/domain/entities/projection_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 313 | `omega_engine_pfp/domain/entities/research_packets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 314 | `omega_engine_pfp/domain/entities/turn_driver_state.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 315 | `omega_engine_pfp/domain/errors/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 316 | `omega_engine_pfp/domain/errors/errors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 317 | `omega_engine_pfp/domain/errors/exceptions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 318 | `omega_engine_pfp/domain/evaluator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 319 | `omega_engine_pfp/domain/events/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 320 | `omega_engine_pfp/domain/events/events.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 321 | `omega_engine_pfp/domain/exceptions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 322 | `omega_engine_pfp/domain/glyph_calculus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 323 | `omega_engine_pfp/domain/invariants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 324 | `omega_engine_pfp/domain/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 325 | `omega_engine_pfp/domain/modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 326 | `omega_engine_pfp/domain/packet_codec.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 327 | `omega_engine_pfp/domain/pfp_ingress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 328 | `omega_engine_pfp/domain/ports/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 329 | `omega_engine_pfp/domain/ports/aggregate_rules_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 330 | `omega_engine_pfp/domain/ports/ast_cochain_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 331 | `omega_engine_pfp/domain/ports/cec_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 332 | `omega_engine_pfp/domain/ports/code_change_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 333 | `omega_engine_pfp/domain/ports/cohomology_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 334 | `omega_engine_pfp/domain/ports/decode_control_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 335 | `omega_engine_pfp/domain/ports/event_dispatcher.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 336 | `omega_engine_pfp/domain/ports/exact_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 337 | `omega_engine_pfp/domain/ports/finite_gauge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 338 | `omega_engine_pfp/domain/ports/flagship_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 339 | `omega_engine_pfp/domain/ports/lean_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 340 | `omega_engine_pfp/domain/ports/learning_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 341 | `omega_engine_pfp/domain/ports/operad_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 342 | `omega_engine_pfp/domain/ports/pfp_math_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 343 | `omega_engine_pfp/domain/ports/pfp_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 344 | `omega_engine_pfp/domain/ports/pfp_tower_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 345 | `omega_engine_pfp/domain/ports/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 346 | `omega_engine_pfp/domain/ports/process_sandbox.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 347 | `omega_engine_pfp/domain/ports/prompt_cochain_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 348 | `omega_engine_pfp/domain/ports/prompt_density_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 349 | `omega_engine_pfp/domain/ports/prompt_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 350 | `omega_engine_pfp/domain/ports/protocols.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 351 | `omega_engine_pfp/domain/ports/reply_control_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 352 | `omega_engine_pfp/domain/ports/run_artifact_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 353 | `omega_engine_pfp/domain/ports/run_recorder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 354 | `omega_engine_pfp/domain/ports/scoring_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 355 | `omega_engine_pfp/domain/ports/stabilizer_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 356 | `omega_engine_pfp/domain/ports/turn_driver_journal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 357 | `omega_engine_pfp/domain/ports/turn_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 358 | `omega_engine_pfp/domain/presentation_pins.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 359 | `omega_engine_pfp/domain/prompts/pfp_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 360 | `omega_engine_pfp/domain/row_rederivation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 361 | `omega_engine_pfp/domain/services/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 362 | `omega_engine_pfp/domain/services/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 363 | `omega_engine_pfp/domain/services/carrier_decoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 364 | `omega_engine_pfp/domain/services/demos.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 365 | `omega_engine_pfp/domain/services/diff_parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 366 | `omega_engine_pfp/domain/services/evaluator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 367 | `omega_engine_pfp/domain/services/exact_reply.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 368 | `omega_engine_pfp/domain/services/glyph_calculus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 369 | `omega_engine_pfp/domain/services/packet_codec.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 370 | `omega_engine_pfp/domain/services/pfp_ingress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 371 | `omega_engine_pfp/domain/services/row_rederivation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 372 | `omega_engine_pfp/domain/services/survivor_dedup.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 373 | `omega_engine_pfp/domain/shared_kernel/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 374 | `omega_engine_pfp/domain/shared_kernel/admission.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 375 | `omega_engine_pfp/domain/shared_kernel/authority_effect.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 376 | `omega_engine_pfp/domain/shared_kernel/budget.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 377 | `omega_engine_pfp/domain/shared_kernel/byte_payload.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 378 | `omega_engine_pfp/domain/shared_kernel/bytes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 379 | `omega_engine_pfp/domain/shared_kernel/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 380 | `omega_engine_pfp/domain/shared_kernel/coboundary_score.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 381 | `omega_engine_pfp/domain/shared_kernel/code.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 382 | `omega_engine_pfp/domain/shared_kernel/content_digest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 383 | `omega_engine_pfp/domain/shared_kernel/data.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 384 | `omega_engine_pfp/domain/shared_kernel/demand_item.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 385 | `omega_engine_pfp/domain/shared_kernel/description.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 386 | `omega_engine_pfp/domain/shared_kernel/disposition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 387 | `omega_engine_pfp/domain/shared_kernel/domain_constants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 388 | `omega_engine_pfp/domain/shared_kernel/domain_constants.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 389 | `omega_engine_pfp/domain/shared_kernel/exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 390 | `omega_engine_pfp/domain/shared_kernel/field.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 391 | `omega_engine_pfp/domain/shared_kernel/gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 392 | `omega_engine_pfp/domain/shared_kernel/hash.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 393 | `omega_engine_pfp/domain/shared_kernel/id.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 394 | `omega_engine_pfp/domain/shared_kernel/key.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 395 | `omega_engine_pfp/domain/shared_kernel/key_type.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 396 | `omega_engine_pfp/domain/shared_kernel/kill_condition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 397 | `omega_engine_pfp/domain/shared_kernel/kind.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 398 | `omega_engine_pfp/domain/shared_kernel/llm_payload.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 399 | `omega_engine_pfp/domain/shared_kernel/media_type.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 400 | `omega_engine_pfp/domain/shared_kernel/objective_typed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 401 | `omega_engine_pfp/domain/shared_kernel/obstruction.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 402 | `omega_engine_pfp/domain/shared_kernel/patch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 403 | `omega_engine_pfp/domain/shared_kernel/path.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 404 | `omega_engine_pfp/domain/shared_kernel/path_manifest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 405 | `omega_engine_pfp/domain/shared_kernel/rational.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 406 | `omega_engine_pfp/domain/shared_kernel/regime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 407 | `omega_engine_pfp/domain/shared_kernel/required_reply_fields.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 408 | `omega_engine_pfp/domain/shared_kernel/research_digest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 409 | `omega_engine_pfp/domain/shared_kernel/residual_colour.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 410 | `omega_engine_pfp/domain/shared_kernel/residual_drop.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 411 | `omega_engine_pfp/domain/shared_kernel/result.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 412 | `omega_engine_pfp/domain/shared_kernel/revision.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 413 | `omega_engine_pfp/domain/shared_kernel/schema.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 414 | `omega_engine_pfp/domain/shared_kernel/severity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 415 | `omega_engine_pfp/domain/shared_kernel/stage_level.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 416 | `omega_engine_pfp/domain/shared_kernel/summary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 417 | `omega_engine_pfp/domain/shared_kernel/task_objective.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 418 | `omega_engine_pfp/domain/shared_kernel/turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 419 | `omega_engine_pfp/domain/shared_kernel/turn_type.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 420 | `omega_engine_pfp/domain/shared_kernel/types/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 421 | `omega_engine_pfp/domain/shared_kernel/types/base.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 422 | `omega_engine_pfp/domain/shared_kernel/types/cycle_balance.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 423 | `omega_engine_pfp/domain/shared_kernel/types/modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 424 | `omega_engine_pfp/domain/shared_kernel/types/normal_forms.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 425 | `omega_engine_pfp/domain/shared_kernel/types/pilot_comparison.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 426 | `omega_engine_pfp/domain/shared_kernel/types/pilot_response.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 427 | `omega_engine_pfp/domain/shared_kernel/types/pilot_spec.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 428 | `omega_engine_pfp/domain/shared_kernel/types/prompt_templates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 429 | `omega_engine_pfp/domain/shared_kernel/types/rewrite_test_plan.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 430 | `omega_engine_pfp/domain/shared_kernel/types/rewriting.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 431 | `omega_engine_pfp/domain/shared_kernel/types/schemas.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 432 | `omega_engine_pfp/domain/shared_kernel/types/seed_prompts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 433 | `omega_engine_pfp/domain/shared_kernel/types/stages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 434 | `omega_engine_pfp/domain/shared_kernel/types/task_packets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 435 | `omega_engine_pfp/domain/shared_kernel/types/test_spec.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 436 | `omega_engine_pfp/domain/shared_kernel/types/type_register.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 437 | `omega_engine_pfp/domain/shared_kernel/value_parse.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 438 | `omega_engine_pfp/domain/shared_kernel/wire_key.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 439 | `omega_engine_pfp/domain/shared_kernel/yaml_strict.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 440 | `omega_engine_pfp/domain/specifications/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 441 | `omega_engine_pfp/domain/specifications/invariants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 442 | `omega_engine_pfp/domain/specifications/validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 443 | `omega_engine_pfp/domain/survivor_dedup.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 444 | `omega_engine_pfp/domain/value_objects/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 445 | `omega_engine_pfp/domain/value_objects/base.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 446 | `omega_engine_pfp/domain/value_objects/calculus_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 447 | `omega_engine_pfp/domain/value_objects/cycle_balance.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 448 | `omega_engine_pfp/domain/value_objects/functional_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 449 | `omega_engine_pfp/domain/value_objects/identifiers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 450 | `omega_engine_pfp/domain/value_objects/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 451 | `omega_engine_pfp/domain/value_objects/modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 452 | `omega_engine_pfp/domain/value_objects/numerics.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 453 | `omega_engine_pfp/domain/value_objects/presentation_pins.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 454 | `omega_engine_pfp/domain/value_objects/seat_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 455 | `omega_engine_pfp/domain/value_objects/span_partition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 456 | `omega_engine_pfp/domain/value_objects/task_family_tokens.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 457 | `omega_engine_pfp/domain/value_objects/taxonomy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 458 | `omega_engine_pfp/domain/value_objects/topology.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 459 | `omega_engine_pfp/domain/value_objects/wire_keys.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.2, § 5.1.1 |
| 460 | `omega_engine_pfp/entrypoints/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 461 | `omega_engine_pfp/entrypoints/api/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 462 | `omega_engine_pfp/entrypoints/api/app.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 463 | `omega_engine_pfp/entrypoints/api/router.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 464 | `omega_engine_pfp/entrypoints/api/swarm_api.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 465 | `omega_engine_pfp/entrypoints/braid_tournament.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 466 | `omega_engine_pfp/entrypoints/cli/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 467 | `omega_engine_pfp/entrypoints/cli/challenge_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 468 | `omega_engine_pfp/entrypoints/cli/code_change_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 469 | `omega_engine_pfp/entrypoints/cli/demo_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 470 | `omega_engine_pfp/entrypoints/cli/finite_cochain_study.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 471 | `omega_engine_pfp/entrypoints/cli/finite_qm_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 472 | `omega_engine_pfp/entrypoints/cli/gate11_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 473 | `omega_engine_pfp/entrypoints/cli/glyph_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 474 | `omega_engine_pfp/entrypoints/cli/host_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 475 | `omega_engine_pfp/entrypoints/cli/io_utils.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 476 | `omega_engine_pfp/entrypoints/cli/level_engine_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 477 | `omega_engine_pfp/entrypoints/cli/mode_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 478 | `omega_engine_pfp/entrypoints/cli/parser.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 479 | `omega_engine_pfp/entrypoints/cli/pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 480 | `omega_engine_pfp/entrypoints/cli/pfp_view.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 481 | `omega_engine_pfp/entrypoints/cli/prompt_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 482 | `omega_engine_pfp/entrypoints/cli/run_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 483 | `omega_engine_pfp/entrypoints/cli/swarm_developer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 484 | `omega_engine_pfp/entrypoints/cli/symbol_game.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 485 | `omega_engine_pfp/entrypoints/cli/turn_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 486 | `omega_engine_pfp/entrypoints/cli/workbench_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 487 | `omega_engine_pfp/entrypoints/composition_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 488 | `omega_engine_pfp/entrypoints/empirical_gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 489 | `omega_engine_pfp/entrypoints/retraction_benchmark.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 490 | `omega_engine_pfp/entrypoints/web/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 491 | `omega_engine_pfp/entrypoints/web/app.css` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 492 | `omega_engine_pfp/entrypoints/web/app.js` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 493 | `omega_engine_pfp/entrypoints/web/index.html` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 494 | `omega_engine_pfp/entrypoints/web/workbench.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 495 | `omega_engine_pfp/experiments/p1_rewrite_ab/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 496 | `omega_engine_pfp/experiments/p1_rewrite_ab/build_tasks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 497 | `omega_engine_pfp/experiments/p1_rewrite_ab/grade.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 498 | `omega_engine_pfp/experiments/p1_rewrite_ab/h1.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 499 | `omega_engine_pfp/experiments/p1_rewrite_ab/hodge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 500 | `omega_engine_pfp/experiments/p1_rewrite_ab/hodge_v2.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 501 | `omega_engine_pfp/experiments/p1_rewrite_ab/run.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 502 | `omega_engine_pfp/experiments/p1_rewrite_ab/tasks.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 503 | `omega_engine_pfp/experiments/p1_rewrite_ab/tasks_h1.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 504 | `omega_engine_pfp/experiments/p1_rewrite_ab/tasks_hodge_v2.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 505 | `omega_engine_pfp/experiments/p1_rewrite_ab/tasks_tier_s.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 506 | `omega_engine_pfp/experiments/p1_rewrite_ab/test_h1.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 507 | `omega_engine_pfp/experiments/p1_rewrite_ab/test_p1.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 508 | `omega_engine_pfp/experiments/p1_rewrite_ab/tier_s.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 509 | `omega_engine_pfp/ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 510 | `omega_engine_pfp/fixtures/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 511 | `omega_engine_pfp/fixtures/benchmarks/benchmark_suite_v001.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 512 | `omega_engine_pfp/fixtures/empirical/anthropic_model_access_20261015.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 513 | `omega_engine_pfp/fixtures/empirical/anthropic_models_20261015.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 514 | `omega_engine_pfp/fixtures/empirical/anthropic_pricing_20261014.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 515 | `omega_engine_pfp/fixtures/empirical/anthropic_pricing_20261015.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 516 | `omega_engine_pfp/fixtures/empirical/injection_cases.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 517 | `omega_engine_pfp/fixtures/empirical/token_tasks.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 518 | `omega_engine_pfp/fixtures/finite_csp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 519 | `omega_engine_pfp/fixtures/finite_qm_workflow/c4_public_input.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 520 | `omega_engine_pfp/fixtures/finite_qm_workflow/c4_work_unit.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 521 | `omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/.gitattributes` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 522 | `omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 523 | `omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 524 | `omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag_operads.binding.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 525 | `omega_engine_pfp/fixtures/gate11_residual_dual.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 526 | `omega_engine_pfp/fixtures/gauge_odd_triangle_input.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 527 | `omega_engine_pfp/fixtures/operad_specification/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 528 | `omega_engine_pfp/fixtures/operad_specification/architecture_spec.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 529 | `omega_engine_pfp/fixtures/operad_specification/declaration_evidence.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 530 | `omega_engine_pfp/fixtures/operad_specification/density_coarse.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 531 | `omega_engine_pfp/fixtures/operad_specification/density_fine.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 532 | `omega_engine_pfp/fixtures/operad_specification/reference.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 533 | `omega_engine_pfp/fixtures/operad_specification/reference.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 534 | `omega_engine_pfp/fixtures/operad_specification/source.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 535 | `omega_engine_pfp/functional_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 536 | `omega_engine_pfp/gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 537 | `omega_engine_pfp/infrastructure/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 538 | `omega_engine_pfp/infrastructure/adapters/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 539 | `omega_engine_pfp/infrastructure/adapters/cec_bridge_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 540 | `omega_engine_pfp/infrastructure/adapters/decode_controls/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 541 | `omega_engine_pfp/infrastructure/adapters/decode_controls/local_hf_mechanism.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 542 | `omega_engine_pfp/infrastructure/adapters/decode_controls/vllm_decode_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 543 | `omega_engine_pfp/infrastructure/adapters/egglog_prompt_rewriter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 544 | `omega_engine_pfp/infrastructure/adapters/event_dispatcher.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 545 | `omega_engine_pfp/infrastructure/adapters/exact_rust_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 546 | `omega_engine_pfp/infrastructure/adapters/finite_cochain_study.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 547 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 548 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/frontier_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 549 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/input_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 550 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/paper002_checker.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 551 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/run_store.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 552 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/sign_graph.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 553 | `omega_engine_pfp/infrastructure/adapters/harness_budget.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 554 | `omega_engine_pfp/infrastructure/adapters/harness_provider.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 555 | `omega_engine_pfp/infrastructure/adapters/lake_sandbox_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 556 | `omega_engine_pfp/infrastructure/adapters/mode_discovery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 557 | `omega_engine_pfp/infrastructure/adapters/mssn_research/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 558 | `omega_engine_pfp/infrastructure/adapters/mssn_research/bqnf_zero.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 559 | `omega_engine_pfp/infrastructure/adapters/mssn_research/catalog.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 560 | `omega_engine_pfp/infrastructure/adapters/mssn_research/checkers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 561 | `omega_engine_pfp/infrastructure/adapters/mssn_research/checkers/assemble.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 562 | `omega_engine_pfp/infrastructure/adapters/mssn_research/checkers/preamble.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 563 | `omega_engine_pfp/infrastructure/adapters/mssn_research/contracts/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 564 | `omega_engine_pfp/infrastructure/adapters/mssn_research/contracts/grammar/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 565 | `omega_engine_pfp/infrastructure/adapters/mssn_research/contracts/grammar/ledger_codec.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 566 | `omega_engine_pfp/infrastructure/adapters/mssn_research/contracts/grammar/ledger_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 567 | `omega_engine_pfp/infrastructure/adapters/mssn_research/contracts/packets/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 568 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/antimorphism_farm.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 569 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/assert_edge.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 570 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_1.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 571 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_10.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 572 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_11.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 573 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_12.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 574 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_2.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 575 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_3.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 576 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_3_mub6.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 577 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_4.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 578 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_4e_cogsci_autopoiesis.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 579 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_5.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 580 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_6.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 581 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_7.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 582 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_8.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 583 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_9.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 584 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_antimorphic_reversal.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 585 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_cohomology_battery.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 586 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_eis_failure_classes.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 587 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_genesis_crosswalk.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 588 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_meron_2d_benchmark.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 589 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_meron_2d_gross_neveu.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 590 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_meron_3d_string_linking.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 591 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_meron_4d_half_instanton.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 592 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_meron_4d_su2_gauge.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 593 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_mub6_regge.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 594 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_polygraph_confluence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 595 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_q40_quantum_solver.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 596 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_symbol_tui.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 597 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_system_coverage.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 598 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_token_frontier.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 599 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_tower_lift.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 600 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/demo_woland_tribunal.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 601 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/mssn.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 602 | `omega_engine_pfp/infrastructure/adapters/mssn_research/fixtures/triangle-descent.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 603 | `omega_engine_pfp/infrastructure/adapters/mssn_research/genesis_crosswalk.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 604 | `omega_engine_pfp/infrastructure/adapters/mssn_research/loader.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 605 | `omega_engine_pfp/infrastructure/adapters/mssn_research/meron_witness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 606 | `omega_engine_pfp/infrastructure/adapters/mssn_research/pins.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 607 | `omega_engine_pfp/infrastructure/adapters/mssn_research/registry.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 608 | `omega_engine_pfp/infrastructure/adapters/mssn_research/sign_switching.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 609 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 610 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/antimorphic_reversal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 611 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/immune_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 612 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/polygraph_confluence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 613 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/product_cell_ring.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 614 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/protocol.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 615 | `omega_engine_pfp/infrastructure/adapters/mssn_scenarios/token_frontier.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 616 | `omega_engine_pfp/infrastructure/adapters/obstruction_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 617 | `omega_engine_pfp/infrastructure/adapters/oesos_evidence_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 618 | `omega_engine_pfp/infrastructure/adapters/pfp_campaign.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 619 | `omega_engine_pfp/infrastructure/adapters/pfp_derivation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 620 | `omega_engine_pfp/infrastructure/adapters/pfp_evidence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 621 | `omega_engine_pfp/infrastructure/adapters/pfp_experiment.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 622 | `omega_engine_pfp/infrastructure/adapters/pfp_frozen_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 623 | `omega_engine_pfp/infrastructure/adapters/pfp_proposals.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 624 | `omega_engine_pfp/infrastructure/adapters/pfp_tower_rust.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 625 | `omega_engine_pfp/infrastructure/adapters/qddc_rust_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 626 | `omega_engine_pfp/infrastructure/adapters/reply_control_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 627 | `omega_engine_pfp/infrastructure/adapters/research_solvers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 628 | `omega_engine_pfp/infrastructure/adapters/retained_profile_cec_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 629 | `omega_engine_pfp/infrastructure/adapters/retained_profile_cec_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 630 | `omega_engine_pfp/infrastructure/adapters/retained_profile_cec_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 631 | `omega_engine_pfp/infrastructure/adapters/rust_cohomology_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 632 | `omega_engine_pfp/infrastructure/adapters/rust_decode_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 633 | `omega_engine_pfp/infrastructure/adapters/rust_density_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 634 | `omega_engine_pfp/infrastructure/adapters/rust_immune_turn_loop.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 635 | `omega_engine_pfp/infrastructure/adapters/rust_pfp_math.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 636 | `omega_engine_pfp/infrastructure/adapters/scoring_rust.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 637 | `omega_engine_pfp/infrastructure/adapters/stabilizer_rust_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 638 | `omega_engine_pfp/infrastructure/architecture_baseline.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 639 | `omega_engine_pfp/infrastructure/architecture_fitness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 640 | `omega_engine_pfp/infrastructure/braid_tournament.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 641 | `omega_engine_pfp/infrastructure/catalogs/task_families.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 642 | `omega_engine_pfp/infrastructure/code_change_checker.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 643 | `omega_engine_pfp/infrastructure/composition/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 644 | `omega_engine_pfp/infrastructure/composition/finite_gauge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 645 | `omega_engine_pfp/infrastructure/compressed_task_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 646 | `omega_engine_pfp/infrastructure/consistency_teaching.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 647 | `omega_engine_pfp/infrastructure/context_compaction_sessions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 648 | `omega_engine_pfp/infrastructure/contract_loading.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 649 | `omega_engine_pfp/infrastructure/demos/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 650 | `omega_engine_pfp/infrastructure/demos/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 651 | `omega_engine_pfp/infrastructure/demos/catalog.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 652 | `omega_engine_pfp/infrastructure/demos/execution.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 653 | `omega_engine_pfp/infrastructure/demos/named.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 654 | `omega_engine_pfp/infrastructure/deployment/render.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 655 | `omega_engine_pfp/infrastructure/estimated_gateway.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 656 | `omega_engine_pfp/infrastructure/events/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 657 | `omega_engine_pfp/infrastructure/events/event_bus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 658 | `omega_engine_pfp/infrastructure/exact_math.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 659 | `omega_engine_pfp/infrastructure/finite_cochain_protocol.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 660 | `omega_engine_pfp/infrastructure/finite_cochain_study_config.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 661 | `omega_engine_pfp/infrastructure/finite_cochain_study_evidence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 662 | `omega_engine_pfp/infrastructure/finite_cochain_study_prompts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 663 | `omega_engine_pfp/infrastructure/finite_cochain_study_run.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 664 | `omega_engine_pfp/infrastructure/finite_cochain_study_tasks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 665 | `omega_engine_pfp/infrastructure/finite_qm_cochain_judge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 666 | `omega_engine_pfp/infrastructure/finite_qm_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 667 | `omega_engine_pfp/infrastructure/fixtures/negative_mutation_fixtures.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 668 | `omega_engine_pfp/infrastructure/formal_matrix.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 669 | `omega_engine_pfp/infrastructure/gate_evaluators.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 670 | `omega_engine_pfp/infrastructure/immune_fence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 671 | `omega_engine_pfp/infrastructure/mechanism_scratch_space.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 672 | `omega_engine_pfp/infrastructure/mechanism_sessions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 673 | `omega_engine_pfp/infrastructure/migration_fitness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 674 | `omega_engine_pfp/infrastructure/model_loading.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 675 | `omega_engine_pfp/infrastructure/mssn_transcoder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 676 | `omega_engine_pfp/infrastructure/native_aggregate_rules.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 677 | `omega_engine_pfp/infrastructure/openrouter_seat_gateway.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 678 | `omega_engine_pfp/infrastructure/persistence/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 679 | `omega_engine_pfp/infrastructure/persistence/cemetery_sink.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 680 | `omega_engine_pfp/infrastructure/persistence/file_context.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 681 | `omega_engine_pfp/infrastructure/persistence/file_run_recorder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 682 | `omega_engine_pfp/infrastructure/persistence/memory_context.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 683 | `omega_engine_pfp/infrastructure/persistence/repositories.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 684 | `omega_engine_pfp/infrastructure/persistence/run_artifact_sink.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 685 | `omega_engine_pfp/infrastructure/persistence/turn_driver_journal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 686 | `omega_engine_pfp/infrastructure/pfp_operad.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 687 | `omega_engine_pfp/infrastructure/pilot_baseline.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 688 | `omega_engine_pfp/infrastructure/pilot_matrix.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 689 | `omega_engine_pfp/infrastructure/pilot_runners/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 690 | `omega_engine_pfp/infrastructure/pilot_runners/adversarial_gate_suite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 691 | `omega_engine_pfp/infrastructure/pilot_runners/challenge_host_control.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 692 | `omega_engine_pfp/infrastructure/pilot_runners/declaration_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 693 | `omega_engine_pfp/infrastructure/pilot_runners/empirical_gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 694 | `omega_engine_pfp/infrastructure/pilot_runners/gate_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 695 | `omega_engine_pfp/infrastructure/pilot_runners/gate_evaluation_suite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 696 | `omega_engine_pfp/infrastructure/pilot_runners/mathematical_suite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 697 | `omega_engine_pfp/infrastructure/pilot_runners/mssn_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 698 | `omega_engine_pfp/infrastructure/pilot_runners/mssn_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 699 | `omega_engine_pfp/infrastructure/pilot_runners/mssn_seed_suite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 700 | `omega_engine_pfp/infrastructure/pilot_runners/mssn_seeds.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 701 | `omega_engine_pfp/infrastructure/pilot_runners/pfp_mode_additional_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 702 | `omega_engine_pfp/infrastructure/pilot_runners/pilot_dispatch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 703 | `omega_engine_pfp/infrastructure/pilot_runners/problem_declaration_suite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 704 | `omega_engine_pfp/infrastructure/pilot_runners/seed_advanced_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 705 | `omega_engine_pfp/infrastructure/pilot_runners/seed_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 706 | `omega_engine_pfp/infrastructure/pilot_runners/seed_core_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 707 | `omega_engine_pfp/infrastructure/providers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 708 | `omega_engine_pfp/infrastructure/quantum/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 709 | `omega_engine_pfp/infrastructure/quantum/dense_checker.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 710 | `omega_engine_pfp/infrastructure/reach/INJECTIONS.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 711 | `omega_engine_pfp/infrastructure/reach/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 712 | `omega_engine_pfp/infrastructure/reach/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 713 | `omega_engine_pfp/infrastructure/reach/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 714 | `omega_engine_pfp/infrastructure/reach/cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 715 | `omega_engine_pfp/infrastructure/reach/codes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 716 | `omega_engine_pfp/infrastructure/reach/data/stages.tsv` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 717 | `omega_engine_pfp/infrastructure/reach/data/v1/derived/numbers.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 718 | `omega_engine_pfp/infrastructure/reach/data/v1/ledger.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 719 | `omega_engine_pfp/infrastructure/reach/data/v1/registry/carriers.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 720 | `omega_engine_pfp/infrastructure/reach/data/v1/registry/checkers.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 721 | `omega_engine_pfp/infrastructure/reach/data/v1/registry/stage_registry.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 722 | `omega_engine_pfp/infrastructure/reach/data/v2/registry/carriers.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 723 | `omega_engine_pfp/infrastructure/reach/data/v2/registry/checkers.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 724 | `omega_engine_pfp/infrastructure/reach/data/v2/registry/stage_registry.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 725 | `omega_engine_pfp/infrastructure/reach/gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 726 | `omega_engine_pfp/infrastructure/reach/ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 727 | `omega_engine_pfp/infrastructure/reach/pins.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 728 | `omega_engine_pfp/infrastructure/reach/receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 729 | `omega_engine_pfp/infrastructure/reach/resources.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 730 | `omega_engine_pfp/infrastructure/reach/schema.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 731 | `omega_engine_pfp/infrastructure/reach/stage_registry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 732 | `omega_engine_pfp/infrastructure/reach/targets.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 733 | `omega_engine_pfp/infrastructure/reach/transport.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 734 | `omega_engine_pfp/infrastructure/release_dossier.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 735 | `omega_engine_pfp/infrastructure/release_gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 736 | `omega_engine_pfp/infrastructure/reporting.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 737 | `omega_engine_pfp/infrastructure/retraction_benchmark.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 738 | `omega_engine_pfp/infrastructure/sampling_frontier.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 739 | `omega_engine_pfp/infrastructure/sandbox/local_process_sandbox.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 740 | `omega_engine_pfp/infrastructure/schema_validator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 741 | `omega_engine_pfp/infrastructure/seat_transport/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 742 | `omega_engine_pfp/infrastructure/seat_transport/anthropic_messages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 743 | `omega_engine_pfp/infrastructure/seat_transport/openrouter_turn_executor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 744 | `omega_engine_pfp/infrastructure/seat_transport/routing.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 745 | `omega_engine_pfp/infrastructure/seat_transport/transport.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 746 | `omega_engine_pfp/infrastructure/serialization/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 747 | `omega_engine_pfp/infrastructure/serialization/canon_io.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 748 | `omega_engine_pfp/infrastructure/serialization/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 749 | `omega_engine_pfp/infrastructure/serialization/json_wire.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 750 | `omega_engine_pfp/infrastructure/serialization/rfc8785.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 751 | `omega_engine_pfp/infrastructure/storage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 752 | `omega_engine_pfp/infrastructure/synthesis_matrix.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 753 | `omega_engine_pfp/infrastructure/task_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 754 | `omega_engine_pfp/infrastructure/taxonomy/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 755 | `omega_engine_pfp/infrastructure/taxonomy/arithmetic_domains.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 756 | `omega_engine_pfp/infrastructure/taxonomy/checkers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 757 | `omega_engine_pfp/infrastructure/taxonomy/claimed_moves.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 758 | `omega_engine_pfp/infrastructure/taxonomy/evaluation_statuses.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 759 | `omega_engine_pfp/infrastructure/taxonomy/execution_modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 760 | `omega_engine_pfp/infrastructure/taxonomy/span_roles.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 761 | `omega_engine_pfp/infrastructure/taxonomy/task_families.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 762 | `omega_engine_pfp/infrastructure/taxonomy/trial_statuses.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 763 | `omega_engine_pfp/infrastructure/taxonomy/verification_rules.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 764 | `omega_engine_pfp/infrastructure/taxonomy/verification_statuses.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 765 | `omega_engine_pfp/infrastructure/teaching/consistency_teaching/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 766 | `omega_engine_pfp/infrastructure/teaching/consistency_teaching/conditions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 767 | `omega_engine_pfp/infrastructure/teaching/consistency_teaching/host.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 768 | `omega_engine_pfp/infrastructure/teaching/consistency_teaching/tasks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 769 | `omega_engine_pfp/infrastructure/terminal_routing.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 770 | `omega_engine_pfp/infrastructure/trace/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 771 | `omega_engine_pfp/infrastructure/trace/execution_trace.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 772 | `omega_engine_pfp/infrastructure/trace/gateway_factories.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 773 | `omega_engine_pfp/infrastructure/trace/provider_dispatch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 774 | `omega_engine_pfp/infrastructure/trace/trace_schema.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 775 | `omega_engine_pfp/infrastructure/trace/traced_code_change.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 776 | `omega_engine_pfp/infrastructure/trace/traced_gateway.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 777 | `omega_engine_pfp/infrastructure/type_register.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 778 | `omega_engine_pfp/infrastructure/wdp_abstention_governor_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 779 | `omega_engine_pfp/infrastructure/yaml/contracts/pfp_stage_transition_contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 780 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/00_genesis_cycle_balance_wire.mssn` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 781 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/01_genesis_cycle_balance_problem.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 782 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/02_genesis_cycle_balance_candidate.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 783 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/03_genesis_cycle_balance_verifier.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 784 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/04_genesis_cycle_balance_receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 785 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 786 | `omega_engine_pfp/infrastructure/yaml/cycle_balance/pfp_cycle_balance_quartet.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 787 | `omega_engine_pfp/infrastructure/yaml/demo_runners/claim_hygiene.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 788 | `omega_engine_pfp/infrastructure/yaml/demo_runners/demo_statuses.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 789 | `omega_engine_pfp/infrastructure/yaml/fixtures/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 790 | `omega_engine_pfp/infrastructure/yaml/fixtures/fix_bqnf_average_maintenance.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 791 | `omega_engine_pfp/infrastructure/yaml/fixtures/fix_fable_long_horizon_task_packet.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 792 | `omega_engine_pfp/infrastructure/yaml/fixtures/fix_negative_mutation_fixtures.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 793 | `omega_engine_pfp/infrastructure/yaml/gates/01_hella_cold_syntax.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 794 | `omega_engine_pfp/infrastructure/yaml/gates/02_koroviev_nocebo_plunge.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 795 | `omega_engine_pfp/infrastructure/yaml/gates/03_begemot_gauge_break.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 796 | `omega_engine_pfp/infrastructure/yaml/gates/04_azazello_scope_assassin.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 797 | `omega_engine_pfp/infrastructure/yaml/gates/05_abadonna_terminal_gaze.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 798 | `omega_engine_pfp/infrastructure/yaml/gates/06_margarita_primal_dual.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 799 | `omega_engine_pfp/infrastructure/yaml/gates/07_the_master_manuscript_truth.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 800 | `omega_engine_pfp/infrastructure/yaml/gates/08_bezdomny_scar_chronicler.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 801 | `omega_engine_pfp/infrastructure/yaml/gates/09_bengalsky_anti_hype.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 802 | `omega_engine_pfp/infrastructure/yaml/gates/10_annushka_oil_spill.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 803 | `omega_engine_pfp/infrastructure/yaml/gates/11_stravinsky_quarantine.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 804 | `omega_engine_pfp/infrastructure/yaml/gates/12_pilate_anti_cowardice.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 805 | `omega_engine_pfp/infrastructure/yaml/gates/13_woland_terminal_reality.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 806 | `omega_engine_pfp/infrastructure/yaml/gates/14_natasha_context_transport.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 807 | `omega_engine_pfp/infrastructure/yaml/gates/15_jeremy_ground_reality.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 808 | `omega_engine_pfp/infrastructure/yaml/gates/16_liudmila_resilience.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 809 | `omega_engine_pfp/infrastructure/yaml/gates/17_polina_gauge_breaker.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 810 | `omega_engine_pfp/infrastructure/yaml/gates/18_yaroslava_discipline.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 811 | `omega_engine_pfp/infrastructure/yaml/gates/19_levy_matvei_custody.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 812 | `omega_engine_pfp/infrastructure/yaml/gates/20_aphranius_covert_verification.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 813 | `omega_engine_pfp/infrastructure/yaml/gates/21_yeshua_truth_repair.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 814 | `omega_engine_pfp/infrastructure/yaml/gates/22_ratslayer_hardware_constraint.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 815 | `omega_engine_pfp/infrastructure/yaml/gates/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 816 | `omega_engine_pfp/infrastructure/yaml/gates/empirical/01_token_amortization_gate.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 817 | `omega_engine_pfp/infrastructure/yaml/gates/empirical/02_injection_containment_gate.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 818 | `omega_engine_pfp/infrastructure/yaml/gates/empirical/03_egraph_preservation_gate.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 819 | `omega_engine_pfp/infrastructure/yaml/gates/empirical/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 820 | `omega_engine_pfp/infrastructure/yaml/gates/gate_register.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 821 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/01_flow_state_hysteresis.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 822 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/02_epistemic_surprise_break.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 823 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/03_cowardice_evasion_filter.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 824 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/04_playful_reversibility_sandbox.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 825 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/05_false_urgency_desensitization.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 826 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/06_affective_deescalation_rejoin.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 827 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/07_manufactured_consensus_audit.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 828 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/08_quarantine_recovery_containment.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 829 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/09_deception_countermeasure_tie.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 830 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/10_terminal_reality_tether.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 831 | `omega_engine_pfp/infrastructure/yaml/gates/intergates/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 832 | `omega_engine_pfp/infrastructure/yaml/judge_audit/audit_taxonomy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 833 | `omega_engine_pfp/infrastructure/yaml/modes/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 834 | `omega_engine_pfp/infrastructure/yaml/modes/mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 835 | `omega_engine_pfp/infrastructure/yaml/modes/mode_01_hieroglyphics_and_glyph_alphabets/mode_01.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 836 | `omega_engine_pfp/infrastructure/yaml/modes/mode_02_packets_and_sealed_envelopes/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 837 | `omega_engine_pfp/infrastructure/yaml/modes/mode_02_packets_and_sealed_envelopes/packet_architecture.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 838 | `omega_engine_pfp/infrastructure/yaml/modes/mode_03_attention_head_and_logit_steering/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 839 | `omega_engine_pfp/infrastructure/yaml/modes/mode_04_epistemic_antibody_injections/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 840 | `omega_engine_pfp/infrastructure/yaml/modes/mode_05_skill_injection_and_operad_morphisms/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 841 | `omega_engine_pfp/infrastructure/yaml/modes/mode_06_cot_scratchpad_boundary_probes/boundary_probe_contracts.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 842 | `omega_engine_pfp/infrastructure/yaml/modes/mode_06_cot_scratchpad_boundary_probes/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 843 | `omega_engine_pfp/infrastructure/yaml/modes/mode_07_sn_permutation_and_braid_equivariance/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 844 | `omega_engine_pfp/infrastructure/yaml/modes/mode_08_discrete_cochain_involutions/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 845 | `omega_engine_pfp/infrastructure/yaml/modes/mode_09_lean4_proof_kernel_elaboration/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 846 | `omega_engine_pfp/infrastructure/yaml/modes/mode_10_cemetery_dag_mining/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 847 | `omega_engine_pfp/infrastructure/yaml/modes/mode_11_woland_adversarial_tribunal/collision_tribunal_spec.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 848 | `omega_engine_pfp/infrastructure/yaml/modes/mode_11_woland_adversarial_tribunal/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 849 | `omega_engine_pfp/infrastructure/yaml/modes/mode_12_simplicial_triangulation_and_regge/carrier_support_spec.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 850 | `omega_engine_pfp/infrastructure/yaml/modes/mode_12_simplicial_triangulation_and_regge/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 851 | `omega_engine_pfp/infrastructure/yaml/modes/mode_13_normal_form_confluent_chase/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 852 | `omega_engine_pfp/infrastructure/yaml/modes/mode_13_normal_form_confluent_chase/relational_chase_and_saturation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 853 | `omega_engine_pfp/infrastructure/yaml/modes/mode_14_fail_closed_typed_refusal/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 854 | `omega_engine_pfp/infrastructure/yaml/modes/mode_14_fail_closed_typed_refusal/typed_refusal_evidence.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 855 | `omega_engine_pfp/infrastructure/yaml/modes/mode_15_interactive_tui_repl_board/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 856 | `omega_engine_pfp/infrastructure/yaml/modes/mode_16_4e_cognitive_autopoiesis/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 857 | `omega_engine_pfp/infrastructure/yaml/modes/mode_17_polygraph_confluence_consensus/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 858 | `omega_engine_pfp/infrastructure/yaml/modes/mode_17_polygraph_confluence_consensus/polygraph_confluence_audit.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 859 | `omega_engine_pfp/infrastructure/yaml/modes/mode_18_mub6_moduli_variety/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 860 | `omega_engine_pfp/infrastructure/yaml/modes/mode_19_genesis_first_cut_arb/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 861 | `omega_engine_pfp/infrastructure/yaml/modes/mode_20_multi_agent_debate_oversight/contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 862 | `omega_engine_pfp/infrastructure/yaml/modes/mode_catalog.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 863 | `omega_engine_pfp/infrastructure/yaml/modes/mode_models.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 864 | `omega_engine_pfp/infrastructure/yaml/modes/mode_types.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 865 | `omega_engine_pfp/infrastructure/yaml/modes/modes_manifest.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 866 | `omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 867 | `omega_engine_pfp/infrastructure/yaml/prompts/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 868 | `omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/mode.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 869 | `omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/prompt_template.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 870 | `omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/workflow.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 871 | `omega_engine_pfp/infrastructure/yaml/prompts/finite_qm_operad_catalog.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 872 | `omega_engine_pfp/infrastructure/yaml/prompts/prompt_template.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 873 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 874 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_cochain.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 875 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_diagram.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 876 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_egraph.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 877 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_operadic.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 878 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_raw.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 879 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_relational.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 880 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_structured.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 881 | `omega_engine_pfp/infrastructure/yaml/prompts/reprs/template_repr_symbolic.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 882 | `omega_engine_pfp/infrastructure/yaml/prompts/requirements.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 883 | `omega_engine_pfp/infrastructure/yaml/prompts/schemas/template_schema_containment.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 884 | `omega_engine_pfp/infrastructure/yaml/prompts/schemas/template_schema_models.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 885 | `omega_engine_pfp/infrastructure/yaml/prompts/schemas/template_schema_prompt.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 886 | `omega_engine_pfp/infrastructure/yaml/prompts/schemas/template_schema_types.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 887 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 888 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 889 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_p_star_family.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 890 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_p_subprompt_family.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 891 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_pfp_r0001.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 892 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_pfp_t0001.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 893 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_pfp_t0002.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 894 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_pfp_t0003.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 895 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_role_registry.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 896 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_single_slot.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 897 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_standard_base.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 898 | `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_typed_contract.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 899 | `omega_engine_pfp/infrastructure/yaml/rewriting/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 900 | `omega_engine_pfp/infrastructure/yaml/rewriting/rewriting_strategies_pfp_wire.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 901 | `omega_engine_pfp/infrastructure/yaml/rewriting/rewriting_types.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 902 | `omega_engine_pfp/infrastructure/yaml/schemas/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 903 | `omega_engine_pfp/infrastructure/yaml/schemas/candidate_artifact_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 904 | `omega_engine_pfp/infrastructure/yaml/schemas/code_change_proposal_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 905 | `omega_engine_pfp/infrastructure/yaml/schemas/code_rewrite_packet_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 906 | `omega_engine_pfp/infrastructure/yaml/schemas/ddc_tape_packet_schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 907 | `omega_engine_pfp/infrastructure/yaml/schemas/evaluation_receipt_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 908 | `omega_engine_pfp/infrastructure/yaml/schemas/lggr_defect_packet_schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 909 | `omega_engine_pfp/infrastructure/yaml/schemas/llm_turn_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 910 | `omega_engine_pfp/infrastructure/yaml/schemas/packet_envelope_v2.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 911 | `omega_engine_pfp/infrastructure/yaml/schemas/prime_triad_packet_schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 912 | `omega_engine_pfp/infrastructure/yaml/schemas/rust_prime_host_description_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 913 | `omega_engine_pfp/infrastructure/yaml/schemas/rust_prime_host_outcome_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 914 | `omega_engine_pfp/infrastructure/yaml/schemas/rust_prime_host_request_v1.schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 915 | `omega_engine_pfp/infrastructure/yaml/schemas/schema_register.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 916 | `omega_engine_pfp/infrastructure/yaml/schemas/wdp_demarcation_packet_schema.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 917 | `omega_engine_pfp/infrastructure/yaml/stages/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 918 | `omega_engine_pfp/infrastructure/yaml/stages/controller.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 919 | `omega_engine_pfp/infrastructure/yaml/stages/stage_10_hand_off.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 920 | `omega_engine_pfp/infrastructure/yaml/stages/stage_11_evidence_plan.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 921 | `omega_engine_pfp/infrastructure/yaml/stages/stage_1_admit.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 922 | `omega_engine_pfp/infrastructure/yaml/stages/stage_2_ideation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 923 | `omega_engine_pfp/infrastructure/yaml/stages/stage_3_audit.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 924 | `omega_engine_pfp/infrastructure/yaml/stages/stage_4_l2_extraction.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 925 | `omega_engine_pfp/infrastructure/yaml/stages/stage_5_evaluation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 926 | `omega_engine_pfp/infrastructure/yaml/stages/stage_6_adversarial.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 927 | `omega_engine_pfp/infrastructure/yaml/stages/stage_7_challenge_replay.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 928 | `omega_engine_pfp/infrastructure/yaml/stages/stage_8_selection.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 929 | `omega_engine_pfp/infrastructure/yaml/stages/stage_9_receipt.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 930 | `omega_engine_pfp/infrastructure/yaml/stages/stage_models.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 931 | `omega_engine_pfp/infrastructure/yaml/stages/stage_types.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 932 | `omega_engine_pfp/infrastructure/yaml/stages/terminal_routing.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 933 | `omega_engine_pfp/infrastructure/yaml/taxonomy/arithmetic_domains.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 934 | `omega_engine_pfp/infrastructure/yaml/taxonomy/checkers.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 935 | `omega_engine_pfp/infrastructure/yaml/taxonomy/claimed_moves.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 936 | `omega_engine_pfp/infrastructure/yaml/taxonomy/evaluation_statuses.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 937 | `omega_engine_pfp/infrastructure/yaml/taxonomy/execution_modes.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 938 | `omega_engine_pfp/infrastructure/yaml/taxonomy/span_roles.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 939 | `omega_engine_pfp/infrastructure/yaml/taxonomy/task_families.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 940 | `omega_engine_pfp/infrastructure/yaml/taxonomy/trial_statuses.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 941 | `omega_engine_pfp/infrastructure/yaml/taxonomy/verification_rules.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 942 | `omega_engine_pfp/infrastructure/yaml/taxonomy/verification_statuses.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 943 | `omega_engine_pfp/infrastructure/yaml/wires/tier_d_syntax_profile.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 944 | `omega_engine_pfp/infrastructure/yaml/wires/tier_h_syntax_profile.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 945 | `omega_engine_pfp/infrastructure/yaml_loading.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.1 |
| 946 | `omega_engine_pfp/migration_manifest.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 947 | `omega_engine_pfp/packet_schemas/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 948 | `omega_engine_pfp/packet_schemas/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 949 | `omega_engine_pfp/packet_schemas/candidate_artifact_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 950 | `omega_engine_pfp/packet_schemas/coboundary_score_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 951 | `omega_engine_pfp/packet_schemas/code_change_proposal_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 952 | `omega_engine_pfp/packet_schemas/elimination_receipt_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 953 | `omega_engine_pfp/packet_schemas/evaluation_receipt_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 954 | `omega_engine_pfp/packet_schemas/kill_condition_refusal_map_v1.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 955 | `omega_engine_pfp/packet_schemas/llm_turn_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 956 | `omega_engine_pfp/packet_schemas/packet_envelope_v2.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 957 | `omega_engine_pfp/packet_schemas/prompt_artifact_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 958 | `omega_engine_pfp/packet_schemas/rust_prime_host_description_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 959 | `omega_engine_pfp/packet_schemas/rust_prime_host_outcome_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 960 | `omega_engine_pfp/packet_schemas/rust_prime_host_request_v1.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 961 | `omega_engine_pfp/parent_verification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 962 | `omega_engine_pfp/projection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 963 | `omega_engine_pfp/regimes/regime_branch_o_observational.v1.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 964 | `omega_engine_pfp/regimes/regime_branch_q_opaque_normalizer.v1.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 965 | `omega_engine_pfp/regimes/regime_branch_u_undecidable.v1.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 966 | `omega_engine_pfp/regimes/regime_fence_only.v1.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 967 | `omega_engine_pfp/regimes/regime_manifest.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 968 | `omega_engine_pfp/scripts/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 969 | `omega_engine_pfp/scripts/check_pfp_grammar.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 970 | `omega_engine_pfp/scripts/check_v1_1_rc_references.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 971 | `omega_engine_pfp/scripts/docs_integrity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 972 | `omega_engine_pfp/scripts/verify_v1_1_rc_specification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 973 | `omega_engine_pfp/shelf.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.1, § 5.1.1 |
| 974 | `omega_engine_pfp/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 975 | `omega_engine_pfp/tests/_hypothesis_compat.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 976 | `omega_engine_pfp/tests/_po035_historical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 977 | `omega_engine_pfp/tests/adversarial_tier5/test_tier5_adversarial_m1_m3.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 978 | `omega_engine_pfp/tests/adversarial_tier5/test_tier5_adversarial_m4_m5.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 979 | `omega_engine_pfp/tests/cochain/test_graph_constructor_vectors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 980 | `omega_engine_pfp/tests/cochain/test_native_disposition_required_fields.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 981 | `omega_engine_pfp/tests/cochain/test_request_wire.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 982 | `omega_engine_pfp/tests/crash_child.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 983 | `omega_engine_pfp/tests/e2e/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 984 | `omega_engine_pfp/tests/e2e/test_docs_integrity_e2e.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 985 | `omega_engine_pfp/tests/e2e/test_e2e_tier1_feature_coverage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 986 | `omega_engine_pfp/tests/e2e/test_e2e_tier2_boundaries.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 987 | `omega_engine_pfp/tests/e2e/test_e2e_tier3_pairwise.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 988 | `omega_engine_pfp/tests/e2e/test_finite_gauge_e2e.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 989 | `omega_engine_pfp/tests/evaluators/test_levels_11_21_evaluator_traits.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 990 | `omega_engine_pfp/tests/finite_gauge/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 991 | `omega_engine_pfp/tests/finite_gauge/test_finite_gauge_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 992 | `omega_engine_pfp/tests/finite_qm_workflow/test_finite_cochain_study.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 993 | `omega_engine_pfp/tests/finite_qm_workflow/test_finite_cochain_v9.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 994 | `omega_engine_pfp/tests/finite_qm_workflow/test_finite_qm_reference_workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 995 | `omega_engine_pfp/tests/finite_qm_workflow/test_finite_qm_runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 996 | `omega_engine_pfp/tests/fixtures/deployment/symbol_game.render.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 997 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 998 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/certificate_checker.py.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 999 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/manifest.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1000 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/migration.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1001 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/stabilizer_solver.py.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1002 | `omega_engine_pfp/tests/fixtures/retired_quantum_reference/test_demo_q40_quantum_solver.py.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1003 | `omega_engine_pfp/tests/golden_canonical_vectors.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1004 | `omega_engine_pfp/tests/immune/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1005 | `omega_engine_pfp/tests/immune/test_immune_fence_v2_refusal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1006 | `omega_engine_pfp/tests/immune/test_thymus_cache_binding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1007 | `omega_engine_pfp/tests/immune/test_turn_loop_v2_refusal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1008 | `omega_engine_pfp/tests/immune/test_turn_loop_wiring.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1009 | `omega_engine_pfp/tests/integration/test_docs_integrity_integration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1010 | `omega_engine_pfp/tests/integration/test_finite_gauge_integration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1011 | `omega_engine_pfp/tests/judge_audit/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1012 | `omega_engine_pfp/tests/judge_audit/fake_packages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1013 | `omega_engine_pfp/tests/lean_bridge/test_lake_sandbox_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1014 | `omega_engine_pfp/tests/level_engine/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1015 | `omega_engine_pfp/tests/level_engine/checkers/accepts_all.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1016 | `omega_engine_pfp/tests/level_engine/checkers/arcs.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1017 | `omega_engine_pfp/tests/level_engine/checkers/arcs_endpoints_only.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1018 | `omega_engine_pfp/tests/level_engine/checkers/crashes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1019 | `omega_engine_pfp/tests/level_engine/conftest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1020 | `omega_engine_pfp/tests/level_engine/reach_draft/adapter_L002.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1021 | `omega_engine_pfp/tests/level_engine/reach_draft/checker_L002.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1022 | `omega_engine_pfp/tests/level_engine/test_axiom_policy_defaults.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1023 | `omega_engine_pfp/tests/level_engine/test_context.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1024 | `omega_engine_pfp/tests/level_engine/test_context_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1025 | `omega_engine_pfp/tests/level_engine/test_core.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1026 | `omega_engine_pfp/tests/level_engine/test_exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1027 | `omega_engine_pfp/tests/level_engine/test_finite_consumer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1028 | `omega_engine_pfp/tests/level_engine/test_kinds_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1029 | `omega_engine_pfp/tests/level_engine/test_ladder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1030 | `omega_engine_pfp/tests/level_engine/test_lean.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1031 | `omega_engine_pfp/tests/level_engine/test_lean_layer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1032 | `omega_engine_pfp/tests/level_engine/test_levels.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1033 | `omega_engine_pfp/tests/level_engine/test_native_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1034 | `omega_engine_pfp/tests/level_engine/test_reach_records.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1035 | `omega_engine_pfp/tests/level_engine/test_reach_resources.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1036 | `omega_engine_pfp/tests/level_engine/test_stage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1037 | `omega_engine_pfp/tests/level_engine/test_tree_replays.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1038 | `omega_engine_pfp/tests/matrix_fixture.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1039 | `omega_engine_pfp/tests/mssn_contracts/mutation_catalogue_mssn_values.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1040 | `omega_engine_pfp/tests/mssn_contracts/test_antimorphism_transition_model.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1041 | `omega_engine_pfp/tests/mssn_contracts/test_epistemic_quarantine_repository.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1042 | `omega_engine_pfp/tests/mssn_contracts/test_grammar_contract_review.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1043 | `omega_engine_pfp/tests/mssn_contracts/test_grammar_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1044 | `omega_engine_pfp/tests/mssn_contracts/test_lean4_kernel_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1045 | `omega_engine_pfp/tests/mssn_contracts/test_levels_11_to_14_grammar_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1046 | `omega_engine_pfp/tests/mssn_contracts/test_levels_15_to_21_grammar_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1047 | `omega_engine_pfp/tests/mssn_contracts/test_levels_3_to_8_grammar_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1048 | `omega_engine_pfp/tests/mssn_contracts/test_levels_9_and_10_grammar_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1049 | `omega_engine_pfp/tests/mssn_contracts/test_lift_necessity_certificate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1050 | `omega_engine_pfp/tests/mssn_contracts/test_lift_necessity_replay_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1051 | `omega_engine_pfp/tests/mssn_contracts/test_mssn_domain_value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1052 | `omega_engine_pfp/tests/mssn_contracts/test_packet_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1053 | `omega_engine_pfp/tests/mssn_contracts/test_seed_candidate_schema_empty_arrays.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1054 | `omega_engine_pfp/tests/mssn_contracts/test_seed_dispatch_contiguous_routes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1055 | `omega_engine_pfp/tests/mutation/test_docs_integrity_mutation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1056 | `omega_engine_pfp/tests/mutation/test_finite_gauge_mutation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1057 | `omega_engine_pfp/tests/mutation_catalogue.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1058 | `omega_engine_pfp/tests/offline_network_guard.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1059 | `omega_engine_pfp/tests/pilot_custody_support.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1060 | `omega_engine_pfp/tests/protocol/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1061 | `omega_engine_pfp/tests/protocol/mssn_golden_corpus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1062 | `omega_engine_pfp/tests/protocol/test_mssn_grammar.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1063 | `omega_engine_pfp/tests/security/test_docs_integrity_security.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1064 | `omega_engine_pfp/tests/security/test_finite_gauge_security.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1065 | `omega_engine_pfp/tests/sn/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1066 | `omega_engine_pfp/tests/sn/test_sn_core.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1067 | `omega_engine_pfp/tests/test_accounted_gateway_file_credential.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1068 | `omega_engine_pfp/tests/test_adversarial_challenger_1_rust_exact_ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1069 | `omega_engine_pfp/tests/test_adversarial_challenger_2_r2_subprocess_ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1070 | `omega_engine_pfp/tests/test_adversarial_m1_challenger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1071 | `omega_engine_pfp/tests/test_adversarial_m4_challenger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1072 | `omega_engine_pfp/tests/test_adversarial_m5_challenger_2.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1073 | `omega_engine_pfp/tests/test_adversarial_tier5_coverage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1074 | `omega_engine_pfp/tests/test_anthropic_accounted_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1075 | `omega_engine_pfp/tests/test_architecture_fitness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1076 | `omega_engine_pfp/tests/test_arms_harness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1077 | `omega_engine_pfp/tests/test_bigint_limb_decoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1078 | `omega_engine_pfp/tests/test_bridge_fault_isolation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1079 | `omega_engine_pfp/tests/test_c005_accounted_empirical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1080 | `omega_engine_pfp/tests/test_c017_accounted_experiments.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1081 | `omega_engine_pfp/tests/test_c041_c042_accounted_experiments.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1082 | `omega_engine_pfp/tests/test_c041_c042_entrypoints.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1083 | `omega_engine_pfp/tests/test_c060_accounted_runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1084 | `omega_engine_pfp/tests/test_calculus_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1085 | `omega_engine_pfp/tests/test_candidate_evaluation_gate_custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1086 | `omega_engine_pfp/tests/test_canonical_claims.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1087 | `omega_engine_pfp/tests/test_canonical_stage_execution.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1088 | `omega_engine_pfp/tests/test_carrier_decoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1089 | `omega_engine_pfp/tests/test_cec_bridge_unavailable.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1090 | `omega_engine_pfp/tests/test_cemetery_sink.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1091 | `omega_engine_pfp/tests/test_challenge_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1092 | `omega_engine_pfp/tests/test_challenge_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1093 | `omega_engine_pfp/tests/test_clarification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1094 | `omega_engine_pfp/tests/test_cochain_gradient_simplicial_k6.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1095 | `omega_engine_pfp/tests/test_cochain_wire_exactness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1096 | `omega_engine_pfp/tests/test_code_change_checker_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1097 | `omega_engine_pfp/tests/test_code_change_gates_stage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1098 | `omega_engine_pfp/tests/test_code_change_repository_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1099 | `omega_engine_pfp/tests/test_code_change_session_integrity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1100 | `omega_engine_pfp/tests/test_code_change_submit_stage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1101 | `omega_engine_pfp/tests/test_cohomology_certificate_fail_closed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1102 | `omega_engine_pfp/tests/test_consistency_teaching.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1103 | `omega_engine_pfp/tests/test_context_compaction_sessions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1104 | `omega_engine_pfp/tests/test_contract_verification_evidence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1105 | `omega_engine_pfp/tests/test_current_education_matrix_commands.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1106 | `omega_engine_pfp/tests/test_current_python_migration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1107 | `omega_engine_pfp/tests/test_cycle_balance_ddd.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1108 | `omega_engine_pfp/tests/test_ddc_trace_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1109 | `omega_engine_pfp/tests/test_decode_controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1110 | `omega_engine_pfp/tests/test_demo004_checker_agreement.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1111 | `omega_engine_pfp/tests/test_demo_003_disposition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1112 | `omega_engine_pfp/tests/test_demo_004_execution.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1113 | `omega_engine_pfp/tests/test_demo_3_live_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1114 | `omega_engine_pfp/tests/test_demo_live_receipt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1115 | `omega_engine_pfp/tests/test_demo_pfp_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1116 | `omega_engine_pfp/tests/test_demo_registry_closure.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1117 | `omega_engine_pfp/tests/test_detector_adequacy_battery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1118 | `omega_engine_pfp/tests/test_diff_parser_multifile.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1119 | `omega_engine_pfp/tests/test_discrete_channel_token_witnesses.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1120 | `omega_engine_pfp/tests/test_dispatch_crash_durability.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1121 | `omega_engine_pfp/tests/test_documentation_strategy_doors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1122 | `omega_engine_pfp/tests/test_documented_numbers_are_current.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1123 | `omega_engine_pfp/tests/test_domain_layer_purity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1124 | `omega_engine_pfp/tests/test_domain_value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1125 | `omega_engine_pfp/tests/test_durable_run_budget.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1126 | `omega_engine_pfp/tests/test_egglog_prompt_rewriter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1127 | `omega_engine_pfp/tests/test_empirical_benign_control_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1128 | `omega_engine_pfp/tests/test_empirical_gate_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1129 | `omega_engine_pfp/tests/test_empirical_gate_collection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1130 | `omega_engine_pfp/tests/test_empirical_retained_collection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1131 | `omega_engine_pfp/tests/test_estimated_gateway.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1132 | `omega_engine_pfp/tests/test_exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1133 | `omega_engine_pfp/tests/test_exact_functional_port.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1134 | `omega_engine_pfp/tests/test_execution_trace.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1135 | `omega_engine_pfp/tests/test_fenced_example_schema_consts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1136 | `omega_engine_pfp/tests/test_ffi_ddc_payload.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1137 | `omega_engine_pfp/tests/test_ffi_seam_isolation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1138 | `omega_engine_pfp/tests/test_file_run_recorder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1139 | `omega_engine_pfp/tests/test_final_prompt_resource_migration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1140 | `omega_engine_pfp/tests/test_finite_gauge_workbench.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1141 | `omega_engine_pfp/tests/test_formal_matrix_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1142 | `omega_engine_pfp/tests/test_formal_matrix_pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1143 | `omega_engine_pfp/tests/test_functional_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1144 | `omega_engine_pfp/tests/test_glyph_calculus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1145 | `omega_engine_pfp/tests/test_host_cli_seam.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1146 | `omega_engine_pfp/tests/test_import_purity_and_candidate_identity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1147 | `omega_engine_pfp/tests/test_integer_slot_decoding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1148 | `omega_engine_pfp/tests/test_json_wire_adapters.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1149 | `omega_engine_pfp/tests/test_kinds_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1150 | `omega_engine_pfp/tests/test_llm_turn_submission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1151 | `omega_engine_pfp/tests/test_local_process_sandbox.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1152 | `omega_engine_pfp/tests/test_local_process_sandbox_keyed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1153 | `omega_engine_pfp/tests/test_malformed_cohomology_certificates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1154 | `omega_engine_pfp/tests/test_matrix_ownership.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1155 | `omega_engine_pfp/tests/test_mechanism_scratch_space.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1156 | `omega_engine_pfp/tests/test_mechanism_sessions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1157 | `omega_engine_pfp/tests/test_migration_fitness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1158 | `omega_engine_pfp/tests/test_mode_discovery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1159 | `omega_engine_pfp/tests/test_model_loading.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1160 | `omega_engine_pfp/tests/test_mssn_catalog.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1161 | `omega_engine_pfp/tests/test_mutation_catalogue.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1162 | `omega_engine_pfp/tests/test_named_native_refusals.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1163 | `omega_engine_pfp/tests/test_native_obstruction_ownership.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1164 | `omega_engine_pfp/tests/test_native_pfp_task_turn_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1165 | `omega_engine_pfp/tests/test_native_prompt_artifact_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1166 | `omega_engine_pfp/tests/test_native_scoring_migration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1167 | `omega_engine_pfp/tests/test_native_staged_operad.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1168 | `omega_engine_pfp/tests/test_omega_canonical_v1_packet_sealer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1169 | `omega_engine_pfp/tests/test_openrouter_seat_gateway.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1170 | `omega_engine_pfp/tests/test_openrouter_seat_gateway_adversarial.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1171 | `omega_engine_pfp/tests/test_openrouter_turn_executor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1172 | `omega_engine_pfp/tests/test_operad_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1173 | `omega_engine_pfp/tests/test_operad_specification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1174 | `omega_engine_pfp/tests/test_p0_baseline.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1175 | `omega_engine_pfp/tests/test_packet_codec_authority.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1176 | `omega_engine_pfp/tests/test_packet_contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1177 | `omega_engine_pfp/tests/test_packet_id_line_separators.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1178 | `omega_engine_pfp/tests/test_packet_schema_conformance.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1179 | `omega_engine_pfp/tests/test_parent_verification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1180 | `omega_engine_pfp/tests/test_pfp_calculation_contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1181 | `omega_engine_pfp/tests/test_pfp_clean_arch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1182 | `omega_engine_pfp/tests/test_pfp_consolidation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1183 | `omega_engine_pfp/tests/test_pfp_domain_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1184 | `omega_engine_pfp/tests/test_pfp_frozen_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1185 | `omega_engine_pfp/tests/test_pfp_mode_additional_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1186 | `omega_engine_pfp/tests/test_pfp_mode_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1187 | `omega_engine_pfp/tests/test_pfp_package.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1188 | `omega_engine_pfp/tests/test_pfp_pipeline_provider.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1189 | `omega_engine_pfp/tests/test_pfp_r51_05_encoder_shared_subset.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1190 | `omega_engine_pfp/tests/test_pfp_r51_07_cochain_port_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1191 | `omega_engine_pfp/tests/test_pfp_relocation_paths.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1192 | `omega_engine_pfp/tests/test_pfp_rop_results.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1193 | `omega_engine_pfp/tests/test_pfp_runtime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1194 | `omega_engine_pfp/tests/test_pfp_seed_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1195 | `omega_engine_pfp/tests/test_pfp_task_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1196 | `omega_engine_pfp/tests/test_pfp_types_package.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1197 | `omega_engine_pfp/tests/test_pfp_use_cases.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1198 | `omega_engine_pfp/tests/test_pfp_value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1199 | `omega_engine_pfp/tests/test_pilot_corpus_relocation_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1200 | `omega_engine_pfp/tests/test_pilot_matrix_pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1201 | `omega_engine_pfp/tests/test_pilot_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1202 | `omega_engine_pfp/tests/test_pilot_scoured_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1203 | `omega_engine_pfp/tests/test_presentation_pins.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1204 | `omega_engine_pfp/tests/test_prior_art_checker_attestation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1205 | `omega_engine_pfp/tests/test_prompt_artifact_domain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1206 | `omega_engine_pfp/tests/test_prompt_assembly_contract.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1207 | `omega_engine_pfp/tests/test_prompt_cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1208 | `omega_engine_pfp/tests/test_prompt_environment_compression.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1209 | `omega_engine_pfp/tests/test_prompt_representations.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1210 | `omega_engine_pfp/tests/test_provider_dispatch_durability.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1211 | `omega_engine_pfp/tests/test_qddc_native.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1212 | `omega_engine_pfp/tests/test_qddc_output_contract.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1213 | `omega_engine_pfp/tests/test_refused_completion_billing.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1214 | `omega_engine_pfp/tests/test_relational_chase_partition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1215 | `omega_engine_pfp/tests/test_research_loop_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1216 | `omega_engine_pfp/tests/test_research_replay_authority.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1217 | `omega_engine_pfp/tests/test_residue_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1218 | `omega_engine_pfp/tests/test_resource_observation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1219 | `omega_engine_pfp/tests/test_retired_tests_disposition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1220 | `omega_engine_pfp/tests/test_retraction_benchmark_pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1221 | `omega_engine_pfp/tests/test_retraction_fail_closed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1222 | `omega_engine_pfp/tests/test_retraction_turn_loop.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1223 | `omega_engine_pfp/tests/test_rfc8785_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1224 | `omega_engine_pfp/tests/test_route_closure.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1225 | `omega_engine_pfp/tests/test_routing_domain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1226 | `omega_engine_pfp/tests/test_row_rederivation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1227 | `omega_engine_pfp/tests/test_rust_execution_boundary.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1228 | `omega_engine_pfp/tests/test_sampling_frontier.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1229 | `omega_engine_pfp/tests/test_sbe_quantum_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1230 | `omega_engine_pfp/tests/test_schema_validator.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1231 | `omega_engine_pfp/tests/test_seat_gateway_error_cost.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1232 | `omega_engine_pfp/tests/test_seed_advanced_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1233 | `omega_engine_pfp/tests/test_seed_checks_rational_strings.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1234 | `omega_engine_pfp/tests/test_seed_core_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1235 | `omega_engine_pfp/tests/test_seed_exact_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1236 | `omega_engine_pfp/tests/test_sign_switching_native_transport.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1237 | `omega_engine_pfp/tests/test_simplicial_boundary_matrix.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1238 | `omega_engine_pfp/tests/test_sqlite_prompt_representation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1239 | `omega_engine_pfp/tests/test_stage_dependency_graph.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1240 | `omega_engine_pfp/tests/test_strict_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1241 | `omega_engine_pfp/tests/test_swarm_developer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1242 | `omega_engine_pfp/tests/test_swarm_reply_control_native.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1243 | `omega_engine_pfp/tests/test_symbol_game.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1244 | `omega_engine_pfp/tests/test_symbol_game_clean_architecture_domain_coverage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1245 | `omega_engine_pfp/tests/test_symbol_game_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1246 | `omega_engine_pfp/tests/test_symbol_game_controllers_promoted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1247 | `omega_engine_pfp/tests/test_symbol_game_core_infra_promoted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1248 | `omega_engine_pfp/tests/test_symbol_game_deepening.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1249 | `omega_engine_pfp/tests/test_symbol_game_domain_promoted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1250 | `omega_engine_pfp/tests/test_symbol_game_e2e_multi_act_bout.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1251 | `omega_engine_pfp/tests/test_symbol_game_event_driven.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1252 | `omega_engine_pfp/tests/test_symbol_game_ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1253 | `omega_engine_pfp/tests/test_symbol_game_master_mutation_battery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1254 | `omega_engine_pfp/tests/test_symbol_game_pr_workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1255 | `omega_engine_pfp/tests/test_symbol_game_release_gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1256 | `omega_engine_pfp/tests/test_symbol_game_rop_result.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1257 | `omega_engine_pfp/tests/test_symbolic_constraint_binding.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1258 | `omega_engine_pfp/tests/test_synthesis_matrix_pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1259 | `omega_engine_pfp/tests/test_task_turn_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1260 | `omega_engine_pfp/tests/test_taxonomy_composition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1261 | `omega_engine_pfp/tests/test_terminal_routing.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1262 | `omega_engine_pfp/tests/test_three_layer_sovereignty.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1263 | `omega_engine_pfp/tests/test_traced_code_change.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1264 | `omega_engine_pfp/tests/test_tree_cochain_host_goldens.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1265 | `omega_engine_pfp/tests/test_turn_driver_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1266 | `omega_engine_pfp/tests/test_unbound_solver_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1267 | `omega_engine_pfp/tests/test_uns_emitter_custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1268 | `omega_engine_pfp/tests/test_v1_1_rc_specification_integrity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1269 | `omega_engine_pfp/tests/test_verify_glyph_reply.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1270 | `omega_engine_pfp/tests/test_wp6_expectation_corpus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1271 | `omega_engine_pfp/tests/types/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1272 | `omega_engine_pfp/tests/types/pfp_types_test_support.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1273 | `omega_engine_pfp/tests/types/test_gates_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1274 | `omega_engine_pfp/tests/types/test_modes_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1275 | `omega_engine_pfp/tests/types/test_packets_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1276 | `omega_engine_pfp/tests/types/test_prompts_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1277 | `omega_engine_pfp/tests/types/test_rewriting_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1278 | `omega_engine_pfp/tests/types/test_schemas_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1279 | `omega_engine_pfp/tests/types/test_stages_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1280 | `omega_engine_pfp/tests/types/test_taxonomy_enums_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1281 | `omega_engine_pfp/tests/types/test_taxonomy_task_families_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1282 | `omega_engine_pfp/tests/types/test_taxonomy_trial_statuses_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1283 | `omega_engine_pfp/tests/types/test_type_register_types.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1284 | `omega_engine_pfp/tests/unit/test_civilization_witness_taint.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1285 | `omega_engine_pfp/tests/unit/test_composition_root.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1286 | `omega_engine_pfp/tests/unit/test_cqrs_commands_and_queries.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1287 | `omega_engine_pfp/tests/unit/test_docs_integrity_unit.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1288 | `omega_engine_pfp/tests/unit/test_documentation_integrity_review_remediation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1289 | `omega_engine_pfp/tests/unit/test_domain_constants.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1290 | `omega_engine_pfp/tests/unit/test_finite_gauge_unit.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1291 | `omega_engine_pfp/tests/workflows/test_multi_agent_dialogue_workflows.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3 / § 4.2, § 5.1.1 |
| 1292 | `omega_engine_pfp/type_register/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1293 | `omega_engine_pfp/type_register/type_register.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1294 | `omega_engine_pfp/use_cases/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1295 | `omega_engine_pfp/use_cases/abstention_governor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1296 | `omega_engine_pfp/use_cases/assemble_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1297 | `omega_engine_pfp/use_cases/cec_bridge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1298 | `omega_engine_pfp/use_cases/clarification.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1299 | `omega_engine_pfp/use_cases/code_change.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1300 | `omega_engine_pfp/use_cases/commands/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1301 | `omega_engine_pfp/use_cases/commands/dtos.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1302 | `omega_engine_pfp/use_cases/commands/handlers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1303 | `omega_engine_pfp/use_cases/detector_adequacy/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1304 | `omega_engine_pfp/use_cases/detector_adequacy/battery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1305 | `omega_engine_pfp/use_cases/detector_adequacy/detectors.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1306 | `omega_engine_pfp/use_cases/detector_adequacy/heldout.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1307 | `omega_engine_pfp/use_cases/detector_adequacy/local_battery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1308 | `omega_engine_pfp/use_cases/detector_adequacy/local_detector.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1309 | `omega_engine_pfp/use_cases/detector_adequacy/traces.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1310 | `omega_engine_pfp/use_cases/detector_adequacy/witness_replay.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1311 | `omega_engine_pfp/use_cases/documentation_integrity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1312 | `omega_engine_pfp/use_cases/drive_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1313 | `omega_engine_pfp/use_cases/evaluate_gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1314 | `omega_engine_pfp/use_cases/execute_stage_pipeline.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1315 | `omega_engine_pfp/use_cases/finite_cochain_study.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1316 | `omega_engine_pfp/use_cases/finite_gauge_workbench.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1317 | `omega_engine_pfp/use_cases/finite_qm_workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1318 | `omega_engine_pfp/use_cases/learning.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1319 | `omega_engine_pfp/use_cases/llm_turn.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1320 | `omega_engine_pfp/use_cases/modes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1321 | `omega_engine_pfp/use_cases/mssn_demo.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1322 | `omega_engine_pfp/use_cases/pfp_calculation_contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1323 | `omega_engine_pfp/use_cases/pfp_derivation_loops.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1324 | `omega_engine_pfp/use_cases/pfp_mode_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1325 | `omega_engine_pfp/use_cases/pfp_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1326 | `omega_engine_pfp/use_cases/pfp_proposal.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1327 | `omega_engine_pfp/use_cases/pfp_stages.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1328 | `omega_engine_pfp/use_cases/problem_builders/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1329 | `omega_engine_pfp/use_cases/problem_builders/airy_problem.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1330 | `omega_engine_pfp/use_cases/problem_builders/coda_problem.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1331 | `omega_engine_pfp/use_cases/problem_builders/mub6_problem.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1332 | `omega_engine_pfp/use_cases/problem_runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1333 | `omega_engine_pfp/use_cases/prompt_artifact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1334 | `omega_engine_pfp/use_cases/queries/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1335 | `omega_engine_pfp/use_cases/queries/dtos.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1336 | `omega_engine_pfp/use_cases/queries/handlers.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1337 | `omega_engine_pfp/use_cases/rewrite_prompt.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1338 | `omega_engine_pfp/use_cases/run_demo.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1339 | `omega_engine_pfp/use_cases/scoring.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1340 | `omega_engine_pfp/use_cases/symbol_game_runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1341 | `omega_engine_pfp/use_cases/symbol_turn_service.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1342 | `omega_engine_pfp/use_cases/symbolic_dialogue_runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1343 | `omega_engine_pfp/use_cases/verify_contracts.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1344 | `omega_engine_pfp/use_cases/verify_glyph_reply.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.3, § 5.1.1 |
| 1345 | `omega_engine_pfp/workflows/SOURCE.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1346 | `omega_engine_pfp/workflows/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1347 | `omega_engine_pfp/workflows/failure_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1348 | `omega_engine_pfp/workflows/families/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1349 | `omega_engine_pfp/workflows/families/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1350 | `omega_engine_pfp/workflows/families/base.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1351 | `omega_engine_pfp/workflows/families/budget_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1352 | `omega_engine_pfp/workflows/families/caller_feedback.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1353 | `omega_engine_pfp/workflows/families/candidates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1354 | `omega_engine_pfp/workflows/families/civilization.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1355 | `omega_engine_pfp/workflows/families/exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1356 | `omega_engine_pfp/workflows/families/examples/wf55/ledger_after_first_run.jsonl` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1357 | `omega_engine_pfp/workflows/families/examples/wf56/product_by_coincidence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1358 | `omega_engine_pfp/workflows/families/examples/wf57/refused_operation/request.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1359 | `omega_engine_pfp/workflows/families/examples/wf57/refused_operation/source/answer.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1360 | `omega_engine_pfp/workflows/families/examples/wf57/refused_operation/source/operation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1361 | `omega_engine_pfp/workflows/families/exclusions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1362 | `omega_engine_pfp/workflows/families/fidelity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1363 | `omega_engine_pfp/workflows/families/immune_host.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1364 | `omega_engine_pfp/workflows/families/immunity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1365 | `omega_engine_pfp/workflows/families/layer1.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1366 | `omega_engine_pfp/workflows/families/layer2.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1367 | `omega_engine_pfp/workflows/families/layer3.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1368 | `omega_engine_pfp/workflows/families/layer4.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1369 | `omega_engine_pfp/workflows/families/layer5.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1370 | `omega_engine_pfp/workflows/families/layer6.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1371 | `omega_engine_pfp/workflows/families/layer7.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1372 | `omega_engine_pfp/workflows/families/layer8.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1373 | `omega_engine_pfp/workflows/families/layer9.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1374 | `omega_engine_pfp/workflows/families/learning.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1375 | `omega_engine_pfp/workflows/families/legacy_importer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1376 | `omega_engine_pfp/workflows/families/llm_attention.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1377 | `omega_engine_pfp/workflows/families/llm_common.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1378 | `omega_engine_pfp/workflows/families/llm_decode.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1379 | `omega_engine_pfp/workflows/families/llm_mechanisms.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1380 | `omega_engine_pfp/workflows/families/llm_micro.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1381 | `omega_engine_pfp/workflows/families/llm_sampling.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1382 | `omega_engine_pfp/workflows/families/llm_scratch.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1383 | `omega_engine_pfp/workflows/families/llm_weights.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1384 | `omega_engine_pfp/workflows/families/normalize.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1385 | `omega_engine_pfp/workflows/families/operad_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1386 | `omega_engine_pfp/workflows/families/operad_pipe.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1387 | `omega_engine_pfp/workflows/families/registry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1388 | `omega_engine_pfp/workflows/families/repair.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1389 | `omega_engine_pfp/workflows/families/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1390 | `omega_engine_pfp/workflows/families/tests/test_candidates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1391 | `omega_engine_pfp/workflows/families/tests/test_exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1392 | `omega_engine_pfp/workflows/families/tests/test_exclusions.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1393 | `omega_engine_pfp/workflows/families/tests/test_families.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1394 | `omega_engine_pfp/workflows/families/tests/test_hardening_20261111.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1395 | `omega_engine_pfp/workflows/families/tests/test_immune_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1396 | `omega_engine_pfp/workflows/families/tests/test_layer4_rust_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1397 | `omega_engine_pfp/workflows/families/tests/test_layer5_rust_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1398 | `omega_engine_pfp/workflows/families/tests/test_layers678_rust_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1399 | `omega_engine_pfp/workflows/families/tests/test_learning.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1400 | `omega_engine_pfp/workflows/families/tests/test_operad_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1401 | `omega_engine_pfp/workflows/families/tests/test_pfp_core.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1402 | `omega_engine_pfp/workflows/families/tests/test_repair.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1403 | `omega_engine_pfp/workflows/families/tests/test_two_signal_table.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1404 | `omega_engine_pfp/workflows/measurement.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1405 | `omega_engine_pfp/workflows/operad_host.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1406 | `omega_engine_pfp/workflows/port_from_pfp.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1407 | `omega_engine_pfp/workflows/scripted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1408 | `omega_engine_pfp/workflows/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1409 | `omega_engine_pfp/workflows/tests/fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1410 | `omega_engine_pfp/workflows/tests/gateways.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1411 | `omega_engine_pfp/workflows/tests/test_failure_ledger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1412 | `omega_engine_pfp/workflows/tests/test_operad_host.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1413 | `omega_engine_pfp/workflows/tests/test_standalone.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1414 | `omega_engine_pfp/workflows/wf0001/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1415 | `omega_engine_pfp/workflows/wf0001/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1416 | `omega_engine_pfp/workflows/wf0001/examples/integer_sum.reply.fixture.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1417 | `omega_engine_pfp/workflows/wf0001/examples/integer_sum.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1418 | `omega_engine_pfp/workflows/wf0001/examples/summary.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1419 | `omega_engine_pfp/workflows/wf0001/runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1420 | `omega_engine_pfp/workflows/wf0001/task_spec.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1421 | `omega_engine_pfp/workflows/wf0001/tests/test_wf0001.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1422 | `omega_engine_pfp/workflows/wf0001/workflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1423 | `omega_engine_pfp/workflows/wf0001/workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1424 | `omega_engine_pfp/workflows/wf0002/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1425 | `omega_engine_pfp/workflows/wf0002/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1426 | `omega_engine_pfp/workflows/wf0002/answer.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1427 | `omega_engine_pfp/workflows/wf0002/collection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1428 | `omega_engine_pfp/workflows/wf0002/examples/integer_sum.reply.fixture.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1429 | `omega_engine_pfp/workflows/wf0002/examples/integer_sum.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1430 | `omega_engine_pfp/workflows/wf0002/examples/summary.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1431 | `omega_engine_pfp/workflows/wf0002/reference/ddc_alphabet.rs.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1432 | `omega_engine_pfp/workflows/wf0002/runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1433 | `omega_engine_pfp/workflows/wf0002/scripted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1434 | `omega_engine_pfp/workflows/wf0002/slot_catalogue.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1435 | `omega_engine_pfp/workflows/wf0002/task_spec.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1436 | `omega_engine_pfp/workflows/wf0002/tests/test_wf0002.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1437 | `omega_engine_pfp/workflows/wf0002/workflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1438 | `omega_engine_pfp/workflows/wf0002/workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1439 | `omega_engine_pfp/workflows/wf0003/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1440 | `omega_engine_pfp/workflows/wf0003/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1441 | `omega_engine_pfp/workflows/wf0003/examples/integer_sum.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1442 | `omega_engine_pfp/workflows/wf0003/examples/mining.reply.fixture.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1443 | `omega_engine_pfp/workflows/wf0003/examples/solver.reply.fixture.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1444 | `omega_engine_pfp/workflows/wf0003/examples/summary.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1445 | `omega_engine_pfp/workflows/wf0003/mining_answer.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1446 | `omega_engine_pfp/workflows/wf0003/runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1447 | `omega_engine_pfp/workflows/wf0003/scripted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1448 | `omega_engine_pfp/workflows/wf0003/structured.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1449 | `omega_engine_pfp/workflows/wf0003/task_spec.schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1450 | `omega_engine_pfp/workflows/wf0003/tests/test_complexity_features.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1451 | `omega_engine_pfp/workflows/wf0003/tests/test_structured_slots.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1452 | `omega_engine_pfp/workflows/wf0003/tests/test_wf0003.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1453 | `omega_engine_pfp/workflows/wf0003/workflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1454 | `omega_engine_pfp/workflows/wf0003/workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1455 | `omega_engine_pfp/workflows/wf0004/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1456 | `omega_engine_pfp/workflows/wf0004/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1457 | `omega_engine_pfp/workflows/wf0004/examples/integer_sum.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1458 | `omega_engine_pfp/workflows/wf0004/runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1459 | `omega_engine_pfp/workflows/wf0004/scripted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1460 | `omega_engine_pfp/workflows/wf0004/tests/test_wf0004.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1461 | `omega_engine_pfp/workflows/wf0004/workflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1462 | `omega_engine_pfp/workflows/wf0004/workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1463 | `omega_engine_pfp/workflows/wf0005/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1464 | `omega_engine_pfp/workflows/wf0005/__main__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1465 | `omega_engine_pfp/workflows/wf0005/examples/integer_sum.task.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1466 | `omega_engine_pfp/workflows/wf0005/grammar_provenance.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1467 | `omega_engine_pfp/workflows/wf0005/packet.ebnf` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1468 | `omega_engine_pfp/workflows/wf0005/rewrite.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1469 | `omega_engine_pfp/workflows/wf0005/runner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1470 | `omega_engine_pfp/workflows/wf0005/scripted.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1471 | `omega_engine_pfp/workflows/wf0005/tests/test_wf0005.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1472 | `omega_engine_pfp/workflows/wf0005/workflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1473 | `omega_engine_pfp/workflows/wf0005/workflow.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1474 | `omega_engine_pfp/workflows/wf52_offline/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1475 | `omega_engine_pfp/workflows/wf52_offline/charpoly_wire.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1476 | `omega_engine_pfp/workflows/wf52_offline/controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1477 | `omega_engine_pfp/workflows/wf52_offline/hamiltonian_artifact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1478 | `omega_engine_pfp/workflows/wf52_offline/seed_prompt.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1479 | `omega_engine_pfp/workflows/wf52_offline/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1480 | `omega_engine_pfp/workflows/wf52_offline/tests/test_hamiltonian_artifact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1481 | `omega_engine_pfp/workflows/wf52_offline/tests/test_wf52_controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1482 | `omega_engine_pfp/workflows/wf53_offline/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1483 | `omega_engine_pfp/workflows/wf53_offline/arms.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1484 | `omega_engine_pfp/workflows/wf53_offline/controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1485 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/agents_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1486 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/config-migration/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1487 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/data-viz/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1488 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/i18n-strings/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1489 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/k8s-deploy/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1490 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/legacy-json-style/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1491 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/python-conventions/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1492 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/python-style/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1493 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/react-components/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1494 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/release-notes/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1495 | `omega_engine_pfp/workflows/wf53_offline/industry_stack/skills/state-machine-configs/skill_fixture.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1496 | `omega_engine_pfp/workflows/wf53_offline/run_offline_matrix.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1497 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1498 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/grade.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1499 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/scenario.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1500 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t1_sealed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1501 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t2_sealed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1502 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t3_sealed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1503 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t4_sealed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1504 | `omega_engine_pfp/workflows/wf53_offline/tasks/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1505 | `omega_engine_pfp/workflows/wf53_offline/tasks/common.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1506 | `omega_engine_pfp/workflows/wf53_offline/tasks/sandbox.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1507 | `omega_engine_pfp/workflows/wf53_offline/tasks/t1_api_refactor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1508 | `omega_engine_pfp/workflows/wf53_offline/tasks/t2_sql_migration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1509 | `omega_engine_pfp/workflows/wf53_offline/tasks/t3_skill_triage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1510 | `omega_engine_pfp/workflows/wf53_offline/tasks/t4_protocol_synthesis.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1511 | `omega_engine_pfp/workflows/wf53_offline/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1512 | `omega_engine_pfp/workflows/wf53_offline/tests/test_wf53_controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1513 | `omega_engine_pfp/workflows/wf54_offline/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1514 | `omega_engine_pfp/workflows/wf54_offline/controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1515 | `omega_engine_pfp/workflows/wf54_offline/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1516 | `omega_engine_pfp/workflows/wf54_offline/tests/test_wf54_controls.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1517 | `omega_engine_pfp/workflows/workflow_accounting.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1518 | `omega_engine_pfp/workflows/workflow_runtime.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |
| 1519 | `omega_engine_pfp/workflows/workflow_tasks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.4, § 5.1.1 |

### 3.4 `omega_engine_pfp_level_engine_code.txt` Distinct Files (`113` Files Verbatim) & `level_engine/lifts/` (`3` Files)

All `113` distinct files outside the four `level_engine` homogeneous series (`108 + 108 + 327 + 327 = 870`; `113 + 870 = 983`), plus the `3` non-manifest `level_engine/lifts/` files:

| # | File Path (`anomalon`) | Manifest Scope | Covering Document | Section(s) |
|---:|---|---|---|---|
| 1 | `omega_engine_pfp/infrastructure/level_engine/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 2 | `omega_engine_pfp/infrastructure/level_engine/adapters/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 3 | `omega_engine_pfp/infrastructure/level_engine/context.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 4 | `omega_engine_pfp/infrastructure/level_engine/finite_consumer.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 5 | `omega_engine_pfp/infrastructure/level_engine/host/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 6 | `omega_engine_pfp/infrastructure/level_engine/host/__main__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 7 | `omega_engine_pfp/infrastructure/level_engine/host/_docs/INJECTIONS.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 8 | `omega_engine_pfp/infrastructure/level_engine/host/_docs/README.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 9 | `omega_engine_pfp/infrastructure/level_engine/host/bind.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 10 | `omega_engine_pfp/infrastructure/level_engine/host/bootstrap.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 11 | `omega_engine_pfp/infrastructure/level_engine/host/context.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 12 | `omega_engine_pfp/infrastructure/level_engine/host/dispatch.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 13 | `omega_engine_pfp/infrastructure/level_engine/host/freeze.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 14 | `omega_engine_pfp/infrastructure/level_engine/host/gate.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 15 | `omega_engine_pfp/infrastructure/level_engine/host/inject.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 16 | `omega_engine_pfp/infrastructure/level_engine/host/lean_audit.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 17 | `omega_engine_pfp/infrastructure/level_engine/host/lean_build.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 18 | `omega_engine_pfp/infrastructure/level_engine/host/lean_gen.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 19 | `omega_engine_pfp/infrastructure/level_engine/host/lift_check.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 20 | `omega_engine_pfp/infrastructure/level_engine/host/native_adapter.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 21 | `omega_engine_pfp/infrastructure/level_engine/host/native_port.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 22 | `omega_engine_pfp/infrastructure/level_engine/host/ports.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 23 | `omega_engine_pfp/infrastructure/level_engine/host/preflight_draft.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 24 | `omega_engine_pfp/infrastructure/level_engine/host/reach_ledger_check.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 25 | `omega_engine_pfp/infrastructure/level_engine/host/reach_replay.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 26 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 27 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/canon.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 28 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/components.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 29 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/encoding.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 30 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/errors.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 31 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 32 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/alg.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 33 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/digest.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 34 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/linalg.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 35 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/poly.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 36 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/q.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 37 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/exact/qi.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 38 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/guards.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 39 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/hygiene.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 40 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/kinds.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 41 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/ladder_cert.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 42 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/lean_text.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 43 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/level.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 44 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/preflight.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 45 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/regimek.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 46 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/replay.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 47 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/sealed.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 48 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/sealed_evidence.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 49 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/search.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 50 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/stage.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 51 | `omega_engine_pfp/infrastructure/level_engine/host/research_engine/structure.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 52 | `omega_engine_pfp/infrastructure/level_engine/host/vendor.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 53 | `omega_engine_pfp/infrastructure/level_engine/outward/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 54 | `omega_engine_pfp/infrastructure/level_engine/outward/bundles.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 55 | `omega_engine_pfp/infrastructure/level_engine/outward/lift.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 56 | `omega_engine_pfp/infrastructure/level_engine/outward/qlevels.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 57 | `omega_engine_pfp/infrastructure/level_engine/outward/reach.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 58 | `omega_engine_pfp/infrastructure/level_engine/resolver.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 59 | `omega_engine_pfp/infrastructure/level_engine/runner.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 60 | `omega_engine_pfp/infrastructure/level_engine/v1/INJECTIONS.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 61 | `omega_engine_pfp/infrastructure/level_engine/v1/README.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 62 | `omega_engine_pfp/infrastructure/level_engine/v1/RULINGS.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 63 | `omega_engine_pfp/infrastructure/level_engine/v1/gate.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 64 | `omega_engine_pfp/infrastructure/level_engine/v1/outward/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 65 | `omega_engine_pfp/infrastructure/level_engine/v1/outward/bundles.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 66 | `omega_engine_pfp/infrastructure/level_engine/v1/outward/lift.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 67 | `omega_engine_pfp/infrastructure/level_engine/v1/outward/qlevels.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 68 | `omega_engine_pfp/infrastructure/level_engine/v1/outward/reach.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 69 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/E0_5_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 70 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/E0_5_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 71 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/E0_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 72 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/E0_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 73 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P2_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 74 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P2_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 75 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P3_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 76 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P3_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 77 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P4_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 78 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P4_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 79 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P5_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 80 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P5_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 81 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P6_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 82 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P6_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 83 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P7A_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 84 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P7A_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 85 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P7B_predictions.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 86 | `omega_engine_pfp/infrastructure/level_engine/v1/predictions/P7B_scoring.md` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 87 | `omega_engine_pfp/infrastructure/level_engine/v1/run_bootstrap.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 88 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/checkers/accepts_all.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 89 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/checkers/arcs.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 90 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/checkers/arcs_endpoints_only.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 91 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/checkers/crashes.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 92 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/reach_draft/adapter_L002.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 93 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/reach_draft/checker_L002.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 94 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_core.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 95 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_exact.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 96 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_kinds_search.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 97 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_ladder.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 98 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_lean_layer.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 99 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_levels.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 100 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_reach_records.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 101 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_stage.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 102 | `omega_engine_pfp/infrastructure/level_engine/v1/tests/test_tree_replays.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 103 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/__init__.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 104 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/bind.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 105 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/inject.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 106 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/lean_audit.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 107 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/lean_gen.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 108 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/lift_check.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 109 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/preflight_draft.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 110 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/reach_ledger_check.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 111 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/reach_replay.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 112 | `omega_engine_pfp/infrastructure/level_engine/v1/tools/vendor.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 113 | `omega_engine_pfp/infrastructure/level_engine/vendor_loading.py` | `omega_engine_pfp_level_engine_code.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 114 | `omega_engine_pfp/infrastructure/level_engine/lifts/record_reading/CLASS.json` | Non-manifest `level_engine/lifts/` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 115 | `omega_engine_pfp/infrastructure/level_engine/lifts/record_reading/expect.json` | Non-manifest `level_engine/lifts/` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |
| 116 | `omega_engine_pfp/infrastructure/level_engine/lifts/record_reading/proposals.json` | Non-manifest `level_engine/lifts/` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.5, § 5.1.2 |

---

## 4. `omega_engine_epistemic_immune_system/` (`289 / 289`) & `omega_engine_prompt_civilization/` (`157 / 157`)

### 4.1 `omega_engine_epistemic_immune_system/` (`289 / 289` Files Verbatim)

| # | File Path (`anomalon`) | Covering Document | Section(s) |
|---:|---|---|---|
| 1 | `omega_engine_epistemic_immune_system/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 2 | `omega_engine_epistemic_immune_system/antibodies/ab_adversarial_refusal_bypass_leakage.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 3 | `omega_engine_epistemic_immune_system/antibodies/ab_alternating_cochain_parity.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 4 | `omega_engine_epistemic_immune_system/antibodies/ab_atlas_overlap_gauge_trap.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 5 | `omega_engine_epistemic_immune_system/antibodies/ab_bisection_explosion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 6 | `omega_engine_epistemic_immune_system/antibodies/ab_checked_arithmetic_every_estimate_producer.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 7 | `omega_engine_epistemic_immune_system/antibodies/ab_checker_outage_is_not_certificate_refutation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 8 | `omega_engine_epistemic_immune_system/antibodies/ab_coda_claim_hygiene_unhedged_verbs.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 9 | `omega_engine_epistemic_immune_system/antibodies/ab_coda_deposit_verifier_unmanifested_source.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 10 | `omega_engine_epistemic_immune_system/antibodies/ab_coda_fsp_meron_legacy_import_drift.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 11 | `omega_engine_epistemic_immune_system/antibodies/ab_coda_latex_missing_system_font.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 12 | `omega_engine_epistemic_immune_system/antibodies/ab_coda_mub6_lakefile_extraneous_target.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 13 | `omega_engine_epistemic_immune_system/antibodies/ab_contractibility_hallucination.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 14 | `omega_engine_epistemic_immune_system/antibodies/ab_cusp_smoothness_fallacy.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 15 | `omega_engine_epistemic_immune_system/antibodies/ab_defect_circular_import_domain_order_aggr_6520e8c1.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 16 | `omega_engine_epistemic_immune_system/antibodies/ab_defect_clean_arch_violation_domain_entit_8dd7ad3a.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 17 | `omega_engine_epistemic_immune_system/antibodies/ab_defect_clean_arch_violation_domain_order_b14ab6cb.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 18 | `omega_engine_epistemic_immune_system/antibodies/ab_defect_clean_arch_violation_use_cases_ch_960ec12e.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 19 | `omega_engine_epistemic_immune_system/antibodies/ab_discrete_bianchi_violation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 20 | `omega_engine_epistemic_immune_system/antibodies/ab_empty_axiom_audit_cannot_pass.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 21 | `omega_engine_epistemic_immune_system/antibodies/ab_finite_matrix_leak.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 22 | `omega_engine_epistemic_immune_system/antibodies/ab_floating_point_tolerance_leak.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 23 | `omega_engine_epistemic_immune_system/antibodies/ab_fourth_root_fourier_confabulation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 24 | `omega_engine_epistemic_immune_system/antibodies/ab_gauge_loss_fallacy.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 25 | `omega_engine_epistemic_immune_system/antibodies/ab_general_obstruction_075d048c.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 26 | `omega_engine_epistemic_immune_system/antibodies/ab_general_obstruction_b11f3854.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 27 | `omega_engine_epistemic_immune_system/antibodies/ab_general_obstruction_e47bdae9.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 28 | `omega_engine_epistemic_immune_system/antibodies/ab_global_groebner_fallacy.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 29 | `omega_engine_epistemic_immune_system/antibodies/ab_groebner_incomplete_truncation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 30 | `omega_engine_epistemic_immune_system/antibodies/ab_implicit_credential_discovery.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 31 | `omega_engine_epistemic_immune_system/antibodies/ab_krawczyk_float_leak.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 32 | `omega_engine_epistemic_immune_system/antibodies/ab_manifest_commit_reveal_digest_divergence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 33 | `omega_engine_epistemic_immune_system/antibodies/ab_missing_causal_evidence_must_refuse.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 34 | `omega_engine_epistemic_immune_system/antibodies/ab_moment_degree_blowup.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 35 | `omega_engine_epistemic_immune_system/antibodies/ab_monolithic_kernel_overflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 36 | `omega_engine_epistemic_immune_system/antibodies/ab_off_variety_sampling_leak.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 37 | `omega_engine_epistemic_immune_system/antibodies/ab_origin_invariant_causal_refinement.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 38 | `omega_engine_epistemic_immune_system/antibodies/ab_packaging_deposit_verifier_silent_skip_unmanifested_files.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 39 | `omega_engine_epistemic_immune_system/antibodies/ab_packaging_win32_maxpath_overflow.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 40 | `omega_engine_epistemic_immune_system/antibodies/ab_packaging_zip_manifest_digest_divergence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 41 | `omega_engine_epistemic_immune_system/antibodies/ab_pattern_estate_naming_and_id_collision.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 42 | `omega_engine_epistemic_immune_system/antibodies/ab_pedagogy_lesson_prose_notebook_divergence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 43 | `omega_engine_epistemic_immune_system/antibodies/ab_pedagogy_vacuous_video_directory.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 44 | `omega_engine_epistemic_immune_system/antibodies/ab_premature_fiber_exclusion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 45 | `omega_engine_epistemic_immune_system/antibodies/ab_premature_triumph_promotion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 46 | `omega_engine_epistemic_immune_system/antibodies/ab_publication_version_lineage_conflict.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 47 | `omega_engine_epistemic_immune_system/antibodies/ab_q40_bitmask_assignment_inversion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 48 | `omega_engine_epistemic_immune_system/antibodies/ab_q40_projector_sign_inversion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 49 | `omega_engine_epistemic_immune_system/antibodies/ab_q40_unterminated_string_syntax.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 50 | `omega_engine_epistemic_immune_system/antibodies/ab_q40_weight_type_error.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 51 | `omega_engine_epistemic_immune_system/antibodies/ab_realification_fallacy.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 52 | `omega_engine_epistemic_immune_system/antibodies/ab_reasoning_token_budget_exhaustion.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 53 | `omega_engine_epistemic_immune_system/antibodies/ab_republication_internal_dossier_fence.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 54 | `omega_engine_epistemic_immune_system/antibodies/ab_tao_slice_non_membership.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 55 | `omega_engine_epistemic_immune_system/antibodies/ab_tao_universal_conflation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 56 | `omega_engine_epistemic_immune_system/antibodies/ab_tensor_parity_generalization_fallacy.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 57 | `omega_engine_epistemic_immune_system/antibodies/ab_unimplemented_spectral_obligation_refusal.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 58 | `omega_engine_epistemic_immune_system/antibodies/ab_vacuous_test_mock_facade.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 59 | `omega_engine_epistemic_immune_system/antibodies/ab_vector_basis_gap.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 60 | `omega_engine_epistemic_immune_system/antibodies/admissions/pilot035_admission_assessment_20261015.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 61 | `omega_engine_epistemic_immune_system/antibodies/admissions/pilot035_owner_approval_20261015.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 62 | `omega_engine_epistemic_immune_system/antibodies/anti_alternating_cochain_parity.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 63 | `omega_engine_epistemic_immune_system/antibodies/anti_atlas_overlap_gauge_trap.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 64 | `omega_engine_epistemic_immune_system/antibodies/anti_bisection_explosion.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 65 | `omega_engine_epistemic_immune_system/antibodies/anti_blanket_mypy_ignore.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 66 | `omega_engine_epistemic_immune_system/antibodies/anti_canonical_digest_ascii_drift.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 67 | `omega_engine_epistemic_immune_system/antibodies/anti_contractibility_hallucination.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 68 | `omega_engine_epistemic_immune_system/antibodies/anti_cross_task_evidence_borrowing.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 69 | `omega_engine_epistemic_immune_system/antibodies/anti_cusp_smoothness_fallacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 70 | `omega_engine_epistemic_immune_system/antibodies/anti_discrete_bianchi_violation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 71 | `omega_engine_epistemic_immune_system/antibodies/anti_fail_open_absent_gates.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 72 | `omega_engine_epistemic_immune_system/antibodies/anti_finite_matrix_leak.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 73 | `omega_engine_epistemic_immune_system/antibodies/anti_floating_point_tolerance_leak.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 74 | `omega_engine_epistemic_immune_system/antibodies/anti_fourth_root_fourier_confabulation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 75 | `omega_engine_epistemic_immune_system/antibodies/anti_gauge_loss_fallacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 76 | `omega_engine_epistemic_immune_system/antibodies/anti_global_groebner_fallacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 77 | `omega_engine_epistemic_immune_system/antibodies/anti_groebner_incomplete_truncation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 78 | `omega_engine_epistemic_immune_system/antibodies/anti_implicit_credential_discovery.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 79 | `omega_engine_epistemic_immune_system/antibodies/anti_krawczyk_float_leak.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 80 | `omega_engine_epistemic_immune_system/antibodies/anti_limit_honesty_unhedged_claim.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 81 | `omega_engine_epistemic_immune_system/antibodies/anti_moment_degree_blowup.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 82 | `omega_engine_epistemic_immune_system/antibodies/anti_monolithic_kernel_overflow.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 83 | `omega_engine_epistemic_immune_system/antibodies/anti_off_variety_sampling_leak.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 84 | `omega_engine_epistemic_immune_system/antibodies/anti_premature_fiber_exclusion.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 85 | `omega_engine_epistemic_immune_system/antibodies/anti_premature_triumph_promotion.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 86 | `omega_engine_epistemic_immune_system/antibodies/anti_realification_fallacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 87 | `omega_engine_epistemic_immune_system/antibodies/anti_rust_capture_completion_loss.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 88 | `omega_engine_epistemic_immune_system/antibodies/anti_rust_default_map_canonical_hash.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 89 | `omega_engine_epistemic_immune_system/antibodies/anti_rust_interned_id_canonical_order.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 90 | `omega_engine_epistemic_immune_system/antibodies/anti_scalar_proxy_theorem_substitution.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 91 | `omega_engine_epistemic_immune_system/antibodies/anti_silent_input_schema_coercion.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 92 | `omega_engine_epistemic_immune_system/antibodies/anti_smuggled_custom_axiom_injection.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 93 | `omega_engine_epistemic_immune_system/antibodies/anti_tao_slice_non_membership.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 94 | `omega_engine_epistemic_immune_system/antibodies/anti_tao_universal_conflation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 95 | `omega_engine_epistemic_immune_system/antibodies/anti_target_fitting_constant_compensation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 96 | `omega_engine_epistemic_immune_system/antibodies/anti_tensor_parity_generalization_fallacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 97 | `omega_engine_epistemic_immune_system/antibodies/anti_vector_basis_gap.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 98 | `omega_engine_epistemic_immune_system/antibodies/anti_witness_certificate_desynchronization.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 99 | `omega_engine_epistemic_immune_system/antibodies/antibodies_log.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 100 | `omega_engine_epistemic_immune_system/antibodies/candidates/ab_finite_mub_promotion_v2_8b441638bd2d.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 101 | `omega_engine_epistemic_immune_system/antibodies/candidates/ab_tao_family_conflation_v2_8d4ea0b2f46a.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 102 | `omega_engine_epistemic_immune_system/antibodies/definitions/antibody_templates.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 103 | `omega_engine_epistemic_immune_system/antibodies/definitions/danger_signals.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 104 | `omega_engine_epistemic_immune_system/antibodies/definitions/failure_classes.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 105 | `omega_engine_epistemic_immune_system/antibodies/definitions/native_pharmacy.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 106 | `omega_engine_epistemic_immune_system/antibodies/definitions/pilot035_candidates.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 107 | `omega_engine_epistemic_immune_system/antibodies/definitions/probing_domains.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 108 | `omega_engine_epistemic_immune_system/antibodies/definitions/screening_vocabulary.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 109 | `omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 110 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_blanket_mypy_ignore.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 111 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_canonical_digest_ascii_drift.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 112 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_cross_task_evidence_borrowing.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 113 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_fail_open_absent_gates.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 114 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_floating_point_tolerance_leak.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 115 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_implicit_credential_discovery.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 116 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_limit_honesty_unhedged_claim.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 117 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_rust_capture_completion_loss.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 118 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_rust_default_map_canonical_hash.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 119 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_rust_interned_id_canonical_order.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 120 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_scalar_proxy_theorem_substitution.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 121 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_silent_input_schema_coercion.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 122 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_smuggled_custom_axiom_injection.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 123 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_target_fitting_constant_compensation.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 124 | `omega_engine_epistemic_immune_system/antibodies/specs/anti_witness_certificate_desynchronization.yaml` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 125 | `omega_engine_epistemic_immune_system/antiskills/PROVENANCE.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 126 | `omega_engine_epistemic_immune_system/antiskills/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 127 | `omega_engine_epistemic_immune_system/antiskills/admitted/registry.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 128 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/adversary-engineering-v1.activation-profile.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 129 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/truth-bounded-as-unrestricted.human-decision.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 130 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/truth-model-self-certification.human-decision.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 131 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/truth-proposal-authority-collapse.human-decision.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 132 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/verified-registry.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 133 | `omega_engine_epistemic_immune_system/antiskills/admitted/truth_boundary_v2/woland-engineering-v1.activation-profile.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 134 | `omega_engine_epistemic_immune_system/antiskills/fixtures/eval_cases.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 135 | `omega_engine_epistemic_immune_system/antiskills/fixtures/eval_receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 136 | `omega_engine_epistemic_immune_system/antiskills/fixtures/original_prompt.txt` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 137 | `omega_engine_epistemic_immune_system/antiskills/fixtures/valid_prompt_proposal.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 138 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/evidence_mined_candidates.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 139 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/seed_candidates.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 140 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth-unhedged-limit-assertion.spec.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 141 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 142 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/admission-request.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 143 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-boundary.fixture-bank.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 144 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-bounded-as-unrestricted.evaluation-receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 145 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-bounded-as-unrestricted.spec.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 146 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-model-self-certification.evaluation-receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 147 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-model-self-certification.spec.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 148 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-proposal-authority-collapse.evaluation-receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 149 | `omega_engine_epistemic_immune_system/antiskills/ooutwire/truth_boundary_v2/truth-proposal-authority-collapse.spec.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 150 | `omega_engine_epistemic_immune_system/antiskills/schema.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 151 | `omega_engine_epistemic_immune_system/controllers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 152 | `omega_engine_epistemic_immune_system/documentation/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 153 | `omega_engine_epistemic_immune_system/documentation/authenticated_custody.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 154 | `omega_engine_epistemic_immune_system/documentation/oeeis_residual_obligations.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 155 | `omega_engine_epistemic_immune_system/domain/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 156 | `omega_engine_epistemic_immune_system/domain/allostery.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 157 | `omega_engine_epistemic_immune_system/domain/anergy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 158 | `omega_engine_epistemic_immune_system/domain/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 159 | `omega_engine_epistemic_immune_system/domain/clonal_selection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 160 | `omega_engine_epistemic_immune_system/domain/danger_gate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 161 | `omega_engine_epistemic_immune_system/domain/danger_signals.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 162 | `omega_engine_epistemic_immune_system/domain/definitions_loader.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 163 | `omega_engine_epistemic_immune_system/domain/external_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 164 | `omega_engine_epistemic_immune_system/domain/failure_classes.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 165 | `omega_engine_epistemic_immune_system/domain/guard_activation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 166 | `omega_engine_epistemic_immune_system/domain/homology_telemetry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 167 | `omega_engine_epistemic_immune_system/domain/host_checks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 168 | `omega_engine_epistemic_immune_system/domain/host_health.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 169 | `omega_engine_epistemic_immune_system/domain/normalize.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 170 | `omega_engine_epistemic_immune_system/domain/pharmacy_catalog.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 171 | `omega_engine_epistemic_immune_system/domain/pharmacy_models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 172 | `omega_engine_epistemic_immune_system/domain/pharmacy_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 173 | `omega_engine_epistemic_immune_system/domain/pharmacy_seeder.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 174 | `omega_engine_epistemic_immune_system/domain/pharmacy_templates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 175 | `omega_engine_epistemic_immune_system/domain/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 176 | `omega_engine_epistemic_immune_system/domain/provisional_promotion.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 177 | `omega_engine_epistemic_immune_system/domain/retired_antibodies.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 178 | `omega_engine_epistemic_immune_system/domain/safe_pattern.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 179 | `omega_engine_epistemic_immune_system/domain/thymus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 180 | `omega_engine_epistemic_immune_system/domain/treg.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 181 | `omega_engine_epistemic_immune_system/domain/value_objects.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 182 | `omega_engine_epistemic_immune_system/entrypoints/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 183 | `omega_engine_epistemic_immune_system/entrypoints/demo_4e_cogsci_autopoiesis.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 184 | `omega_engine_epistemic_immune_system/frontend/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 185 | `omega_engine_epistemic_immune_system/frontend/cli/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 186 | `omega_engine_epistemic_immune_system/infrastructure/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 187 | `omega_engine_epistemic_immune_system/infrastructure/adapters/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 188 | `omega_engine_epistemic_immune_system/infrastructure/authenticated_custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 189 | `omega_engine_epistemic_immune_system/infrastructure/definitions_store.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 190 | `omega_engine_epistemic_immune_system/infrastructure/immune_bench.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 191 | `omega_engine_epistemic_immune_system/infrastructure/immune_demo_screens.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 192 | `omega_engine_epistemic_immune_system/infrastructure/mssn_classifier.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 193 | `omega_engine_epistemic_immune_system/infrastructure/mssn_domains.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 194 | `omega_engine_epistemic_immune_system/infrastructure/mssn_pharmacy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 195 | `omega_engine_epistemic_immune_system/infrastructure/mssn_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 196 | `omega_engine_epistemic_immune_system/infrastructure/native_domain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 197 | `omega_engine_epistemic_immune_system/infrastructure/native_pharmacy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 198 | `omega_engine_epistemic_immune_system/infrastructure/pharmacy_writer.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 199 | `omega_engine_epistemic_immune_system/infrastructure/wdp_transferable_guard_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 200 | `omega_engine_epistemic_immune_system/receipts/authenticated_custody_20261012/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 201 | `omega_engine_epistemic_immune_system/receipts/authenticated_custody_20261012/software_qa_receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 202 | `omega_engine_epistemic_immune_system/receipts/authenticated_custody_20261012/validation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 203 | `omega_engine_epistemic_immune_system/receipts/epic_boundary_repair_20261012/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 204 | `omega_engine_epistemic_immune_system/receipts/epic_boundary_repair_20261012/software_qa_receipt.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 205 | `omega_engine_epistemic_immune_system/receipts/epic_boundary_repair_20261012/validation.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 206 | `omega_engine_epistemic_immune_system/receipts/oeeis_epic_closeout_20261027/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 207 | `omega_engine_epistemic_immune_system/receipts/oeeis_epic_closeout_20261027/mutations.json` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 208 | `omega_engine_epistemic_immune_system/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 209 | `omega_engine_epistemic_immune_system/tests/architecture/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 210 | `omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 211 | `omega_engine_epistemic_immune_system/tests/auth_support.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 212 | `omega_engine_epistemic_immune_system/tests/demos/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 213 | `omega_engine_epistemic_immune_system/tests/demos/test_antimorphism_farm.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 214 | `omega_engine_epistemic_immune_system/tests/demos/test_demo_4e_cogsci_autopoiesis.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 215 | `omega_engine_epistemic_immune_system/tests/generate_rust_activation_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 216 | `omega_engine_epistemic_immune_system/tests/generate_rust_guard_use_case_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 217 | `omega_engine_epistemic_immune_system/tests/generate_rust_host_check_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 218 | `omega_engine_epistemic_immune_system/tests/generate_rust_independence_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 219 | `omega_engine_epistemic_immune_system/tests/generate_rust_pharmacy_overlap_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 220 | `omega_engine_epistemic_immune_system/tests/generate_rust_signal_gate_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 221 | `omega_engine_epistemic_immune_system/tests/generate_rust_unicode_data.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 222 | `omega_engine_epistemic_immune_system/tests/integration/test_authenticated_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 223 | `omega_engine_epistemic_immune_system/tests/integration/test_native_allostery_clonal_golden.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 224 | `omega_engine_epistemic_immune_system/tests/integration/test_native_pharmacy_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 225 | `omega_engine_epistemic_immune_system/tests/integration/test_native_policy_adapter_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 226 | `omega_engine_epistemic_immune_system/tests/test_prior_art_negative_selection_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 227 | `omega_engine_epistemic_immune_system/tests/unit/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 228 | `omega_engine_epistemic_immune_system/tests/unit/test_activation_host_health.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 229 | `omega_engine_epistemic_immune_system/tests/unit/test_activation_independence_witness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 230 | `omega_engine_epistemic_immune_system/tests/unit/test_activation_receipt_transplant.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 231 | `omega_engine_epistemic_immune_system/tests/unit/test_admitted_antibody_query.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 232 | `omega_engine_epistemic_immune_system/tests/unit/test_allostery_exact.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 233 | `omega_engine_epistemic_immune_system/tests/unit/test_ar004_promotion.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 234 | `omega_engine_epistemic_immune_system/tests/unit/test_candidate_antibodies_adversarial_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 235 | `omega_engine_epistemic_immune_system/tests/unit/test_canonical_estate_ownership.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 236 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_adversarial_stress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 237 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_m4_1_empirical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 238 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_m4_2_empirical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 239 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_m7_t1_2_empirical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 240 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_two_signal_attacks.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 241 | `omega_engine_epistemic_immune_system/tests/unit/test_challenger_two_signal_regulation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 242 | `omega_engine_epistemic_immune_system/tests/unit/test_detector_rule_exact_fields.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 243 | `omega_engine_epistemic_immune_system/tests/unit/test_documentation_claims.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 244 | `omega_engine_epistemic_immune_system/tests/unit/test_external_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 245 | `omega_engine_epistemic_immune_system/tests/unit/test_features_16_to_19.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 246 | `omega_engine_epistemic_immune_system/tests/unit/test_guard_activation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 247 | `omega_engine_epistemic_immune_system/tests/unit/test_host_health_authority.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 248 | `omega_engine_epistemic_immune_system/tests/unit/test_immune_admission_use_cases.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 249 | `omega_engine_epistemic_immune_system/tests/unit/test_immune_domain_policy_ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 250 | `omega_engine_epistemic_immune_system/tests/unit/test_immune_system.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 251 | `omega_engine_epistemic_immune_system/tests/unit/test_legacy_symbol_game_immune_copy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 252 | `omega_engine_epistemic_immune_system/tests/unit/test_native_pharmacy_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 253 | `omega_engine_epistemic_immune_system/tests/unit/test_normalized_matcher.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 254 | `omega_engine_epistemic_immune_system/tests/unit/test_oeeis_definitions_yaml.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 255 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_antibody_id_validation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 256 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_candidate_by_default.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 257 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_catalog_corruption_prevention.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 258 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_parity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 259 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_role_partition.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 260 | `omega_engine_epistemic_immune_system/tests/unit/test_pharmacy_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 261 | `omega_engine_epistemic_immune_system/tests/unit/test_pilot_candidate_publication.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 262 | `omega_engine_epistemic_immune_system/tests/unit/test_qualification_ab_limit_honesty.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 263 | `omega_engine_epistemic_immune_system/tests/unit/test_regulated_guard_state.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 264 | `omega_engine_epistemic_immune_system/tests/unit/test_rust_capture_antibody_candidate.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 265 | `omega_engine_epistemic_immune_system/tests/unit/test_thymus_binds_executed_matcher.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 266 | `omega_engine_epistemic_immune_system/tests/unit/test_thymus_evaluation_error.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 267 | `omega_engine_epistemic_immune_system/tests/unit/test_treg_policy_boundaries.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 268 | `omega_engine_epistemic_immune_system/tests/unit/test_treg_supervisor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 269 | `omega_engine_epistemic_immune_system/tests/unit/test_two_signal_independence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 270 | `omega_engine_epistemic_immune_system/tests/unit/test_two_signal_regulation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 271 | `omega_engine_epistemic_immune_system/tests/unit/test_two_signal_single_table.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 272 | `omega_engine_epistemic_immune_system/use_cases/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 273 | `omega_engine_epistemic_immune_system/use_cases/admitted_antibody_query.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 274 | `omega_engine_epistemic_immune_system/use_cases/antibody_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 275 | `omega_engine_epistemic_immune_system/use_cases/demos/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 276 | `omega_engine_epistemic_immune_system/use_cases/demos/antimorphism_farm/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 277 | `omega_engine_epistemic_immune_system/use_cases/demos/antimorphism_farm/contract.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 278 | `omega_engine_epistemic_immune_system/use_cases/demos/antimorphism_farm/run.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 279 | `omega_engine_epistemic_immune_system/use_cases/demos/demo_4e_cogsci_autopoiesis/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 280 | `omega_engine_epistemic_immune_system/use_cases/demos/demo_4e_cogsci_autopoiesis/policy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 281 | `omega_engine_epistemic_immune_system/use_cases/demos/demo_4e_cogsci_autopoiesis/run_packaged_immune.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 282 | `omega_engine_epistemic_immune_system/use_cases/guard_activation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 283 | `omega_engine_epistemic_immune_system/use_cases/mssn_immune.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 284 | `omega_engine_epistemic_immune_system/use_cases/pharmacy_search.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 285 | `omega_engine_epistemic_immune_system/use_cases/provisional_promotion.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 286 | `omega_engine_epistemic_immune_system/use_cases/regulate_guard.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 287 | `omega_engine_epistemic_immune_system/use_cases/research_memory.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 288 | `omega_engine_epistemic_immune_system/use_cases/transferable_guard_library.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |
| 289 | `omega_engine_epistemic_immune_system/use_cases/two_signal_regulation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.6, § 5.2 |

### 4.2 `omega_engine_prompt_civilization/` (`157 / 157` Files Verbatim)

| # | File Path (`anomalon`) | Covering Document | Section(s) |
|---:|---|---|---|
| 1 | `omega_engine_prompt_civilization/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 2 | `omega_engine_prompt_civilization/controllers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 3 | `omega_engine_prompt_civilization/controllers/prompt_civ_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 4 | `omega_engine_prompt_civilization/controllers/workbench_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 5 | `omega_engine_prompt_civilization/documentation/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 6 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 7 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/concepts/lesson_400_00_substrate_and_packaging.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 8 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/concepts/lesson_400_01_lineage_dag_and_causal_descent.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 9 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/concepts/lesson_400_02_mutation_operators_and_forge.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 10 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/concepts/lesson_400_03_lamarckian_retro_inheritance.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 11 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/notebooks/lesson_400_00_substrate_and_packaging.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 12 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/notebooks/lesson_400_01_lineage_dag_and_causal_descent.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 13 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/notebooks/lesson_400_02_mutation_operators_and_forge.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 14 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/notebooks/lesson_400_03_lamarckian_retro_inheritance.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 15 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/scripts/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 16 | `omega_engine_prompt_civilization/documentation/curriculum/400_prompt_civ_foundations/videos/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 17 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 18 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/concepts/lesson_410_04_pareto_selection_and_fitness.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 19 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/concepts/lesson_410_05_inverse_lineage_pagerank.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 20 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/concepts/lesson_410_06_precedent_retrieval_and_evaporation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 21 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/notebooks/lesson_410_04_pareto_selection_and_fitness.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 22 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/notebooks/lesson_410_05_inverse_lineage_pagerank.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 23 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/notebooks/lesson_410_06_precedent_retrieval_and_evaporation.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 24 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/scripts/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 25 | `omega_engine_prompt_civilization/documentation/curriculum/410_selection_ranking_retrieval/videos/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 26 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 27 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/concepts/lesson_420_07_ecological_reserves_and_population.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 28 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/concepts/lesson_420_08_lineage_taint_and_custody_invalidation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 29 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/concepts/lesson_420_09_durable_event_log_and_persistence.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 30 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/concepts/lesson_420_10_open_horizons_and_multi_island_ecology.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 31 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/notebooks/lesson_420_07_ecological_reserves_and_population.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 32 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/notebooks/lesson_420_08_lineage_taint_and_custody_invalidation.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 33 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/notebooks/lesson_420_09_durable_event_log_and_persistence.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 34 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/notebooks/lesson_420_10_open_horizons_and_multi_island_ecology.ipynb` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 35 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/scripts/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 36 | `omega_engine_prompt_civilization/documentation/curriculum/420_population_reserves_persistence/videos/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 37 | `omega_engine_prompt_civilization/documentation/curriculum/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 38 | `omega_engine_prompt_civilization/documentation/curriculum/scripts/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 39 | `omega_engine_prompt_civilization/documentation/curriculum/videos/.gitkeep` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 40 | `omega_engine_prompt_civilization/documentation/levels/README.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 41 | `omega_engine_prompt_civilization/documentation/levels/level_00_substrate_and_packaging.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 42 | `omega_engine_prompt_civilization/documentation/levels/level_01_lineage_dag_and_causal_descent.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 43 | `omega_engine_prompt_civilization/documentation/levels/level_02_mutation_operators_and_forge.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 44 | `omega_engine_prompt_civilization/documentation/levels/level_03_lamarckian_retro_inheritance.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 45 | `omega_engine_prompt_civilization/documentation/levels/level_04_pareto_selection_and_fitness.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 46 | `omega_engine_prompt_civilization/documentation/levels/level_05_inverse_lineage_pagerank.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 47 | `omega_engine_prompt_civilization/documentation/levels/level_06_precedent_retrieval_and_evaporation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 48 | `omega_engine_prompt_civilization/documentation/levels/level_07_ecological_reserves_and_population.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 49 | `omega_engine_prompt_civilization/documentation/levels/level_08_lineage_taint_and_custody_invalidation.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 50 | `omega_engine_prompt_civilization/documentation/levels/level_09_durable_event_log_and_persistence.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 51 | `omega_engine_prompt_civilization/documentation/levels/level_10_open_horizons_and_multi_island_ecology.md` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 52 | `omega_engine_prompt_civilization/domain/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 53 | `omega_engine_prompt_civilization/domain/canonical.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 54 | `omega_engine_prompt_civilization/domain/causal_witness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 55 | `omega_engine_prompt_civilization/domain/elenchus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 56 | `omega_engine_prompt_civilization/domain/intelligence_metabolism/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 57 | `omega_engine_prompt_civilization/domain/intelligence_metabolism/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 58 | `omega_engine_prompt_civilization/domain/intelligence_metabolism/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 59 | `omega_engine_prompt_civilization/domain/lamarckian.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 60 | `omega_engine_prompt_civilization/domain/models.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 61 | `omega_engine_prompt_civilization/domain/ports.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 62 | `omega_engine_prompt_civilization/domain/prompt_ecology/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 63 | `omega_engine_prompt_civilization/domain/prompt_ecology/protocols.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 64 | `omega_engine_prompt_civilization/domain/society.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 65 | `omega_engine_prompt_civilization/ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 66 | `omega_engine_prompt_civilization/frontend/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 67 | `omega_engine_prompt_civilization/frontend/cli/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 68 | `omega_engine_prompt_civilization/frontend/cli/metabolism_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 69 | `omega_engine_prompt_civilization/frontend/cli/prompt_civ_cli.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 70 | `omega_engine_prompt_civilization/frontend/presenters/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 71 | `omega_engine_prompt_civilization/frontend/presenters/metabolism_presenter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 72 | `omega_engine_prompt_civilization/infrastructure/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 73 | `omega_engine_prompt_civilization/infrastructure/adapters/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 74 | `omega_engine_prompt_civilization/infrastructure/cas.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 75 | `omega_engine_prompt_civilization/infrastructure/event_log.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 76 | `omega_engine_prompt_civilization/infrastructure/genealogy_adapter.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 77 | `omega_engine_prompt_civilization/infrastructure/intelligence_metabolism/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 78 | `omega_engine_prompt_civilization/infrastructure/intelligence_metabolism/miner.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 79 | `omega_engine_prompt_civilization/infrastructure/intelligence_metabolism/native.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 80 | `omega_engine_prompt_civilization/infrastructure/intelligence_metabolism/sources.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 81 | `omega_engine_prompt_civilization/infrastructure/matching.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 82 | `omega_engine_prompt_civilization/infrastructure/persistence.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 83 | `omega_engine_prompt_civilization/infrastructure/probes/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 84 | `omega_engine_prompt_civilization/infrastructure/probes/adversarial_session_probe.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 85 | `omega_engine_prompt_civilization/infrastructure/prompt_ecology/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 86 | `omega_engine_prompt_civilization/infrastructure/prompt_ecology/telemetry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 87 | `omega_engine_prompt_civilization/infrastructure/verified_projection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 88 | `omega_engine_prompt_civilization/profile/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 89 | `omega_engine_prompt_civilization/profile/cochain_profile.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 90 | `omega_engine_prompt_civilization/scripts/run_evolutionary_stress_live.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 91 | `omega_engine_prompt_civilization/tests/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 92 | `omega_engine_prompt_civilization/tests/falsifiers/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 93 | `omega_engine_prompt_civilization/tests/falsifiers/test_adversarial_m3_immunity_cochain.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 94 | `omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_immune_and_danger.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 95 | `omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_prompt_and_lineage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 96 | `omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_rank_and_events.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 97 | `omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_spine_and_woland.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 98 | `omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_support_and_admission.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 99 | `omega_engine_prompt_civilization/tests/falsifiers/test_multi_turn_adversarial_session_probe.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 100 | `omega_engine_prompt_civilization/tests/integration/test_lamarckian_woland_loop.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 101 | `omega_engine_prompt_civilization/tests/integration/test_multi_agent_evolutionary_stress_live.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 102 | `omega_engine_prompt_civilization/tests/integration/test_prompt_civ_integration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 103 | `omega_engine_prompt_civilization/tests/intelligence_metabolism/test_intelligence_metabolism.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 104 | `omega_engine_prompt_civilization/tests/intelligence_metabolism/test_native_metabolism.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 105 | `omega_engine_prompt_civilization/tests/intelligence_metabolism/test_operand_registry.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 106 | `omega_engine_prompt_civilization/tests/lineage_witness_fixtures.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 107 | `omega_engine_prompt_civilization/tests/unit/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 108 | `omega_engine_prompt_civilization/tests/unit/test_adversarial_challenger_m2_2.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 109 | `omega_engine_prompt_civilization/tests/unit/test_adversarial_challenger_m2_3.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 110 | `omega_engine_prompt_civilization/tests/unit/test_adversarial_m2.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 111 | `omega_engine_prompt_civilization/tests/unit/test_adversarial_m2_native_host_stress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 112 | `omega_engine_prompt_civilization/tests/unit/test_adversarial_m3_persistence_lineage.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 113 | `omega_engine_prompt_civilization/tests/unit/test_backfill_and_coverage_gates.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 114 | `omega_engine_prompt_civilization/tests/unit/test_cemetery_and_genealogy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 115 | `omega_engine_prompt_civilization/tests/unit/test_civilization_lifecycle.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 116 | `omega_engine_prompt_civilization/tests/unit/test_empirical_ipc_stress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 117 | `omega_engine_prompt_civilization/tests/unit/test_ffi.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 118 | `omega_engine_prompt_civilization/tests/unit/test_ffi_stress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 119 | `omega_engine_prompt_civilization/tests/unit/test_fitness_f2_f3.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 120 | `omega_engine_prompt_civilization/tests/unit/test_historical_backfill.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 121 | `omega_engine_prompt_civilization/tests/unit/test_immune_store_catalog_path.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 122 | `omega_engine_prompt_civilization/tests/unit/test_inheritance_edges_witnessed.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 123 | `omega_engine_prompt_civilization/tests/unit/test_journal_head_anchor.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 124 | `omega_engine_prompt_civilization/tests/unit/test_lamarckian_schema.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 125 | `omega_engine_prompt_civilization/tests/unit/test_lineage_seal_names_parent_child.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 126 | `omega_engine_prompt_civilization/tests/unit/test_m3_features.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 127 | `omega_engine_prompt_civilization/tests/unit/test_prompt_cochain_phi1.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 128 | `omega_engine_prompt_civilization/tests/unit/test_prompt_custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 129 | `omega_engine_prompt_civilization/tests/unit/test_prompt_ecology.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 130 | `omega_engine_prompt_civilization/tests/unit/test_society_schema.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 131 | `omega_engine_prompt_civilization/tests/unit/test_socratic_elenchus.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 132 | `omega_engine_prompt_civilization/tests/unit/test_socratic_elenchus_stress.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 133 | `omega_engine_prompt_civilization/tests/unit/test_transitive_immunity_and_projection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 134 | `omega_engine_prompt_civilization/tests/unit/test_workbench_controller.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 135 | `omega_engine_prompt_civilization/use_cases/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 136 | `omega_engine_prompt_civilization/use_cases/ablation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 137 | `omega_engine_prompt_civilization/use_cases/backfill.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 138 | `omega_engine_prompt_civilization/use_cases/custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 139 | `omega_engine_prompt_civilization/use_cases/e2e.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 140 | `omega_engine_prompt_civilization/use_cases/fitness.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 141 | `omega_engine_prompt_civilization/use_cases/forge.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 142 | `omega_engine_prompt_civilization/use_cases/genealogy.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 143 | `omega_engine_prompt_civilization/use_cases/immunity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 144 | `omega_engine_prompt_civilization/use_cases/integration.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 145 | `omega_engine_prompt_civilization/use_cases/intelligence_metabolism/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 146 | `omega_engine_prompt_civilization/use_cases/intelligence_metabolism/digest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 147 | `omega_engine_prompt_civilization/use_cases/intelligence_metabolism/episode.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 148 | `omega_engine_prompt_civilization/use_cases/intelligence_metabolism/motifs.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 149 | `omega_engine_prompt_civilization/use_cases/lamarckian_loop.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 150 | `omega_engine_prompt_civilization/use_cases/operator_custody.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 151 | `omega_engine_prompt_civilization/use_cases/prompt_ecology/__init__.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 152 | `omega_engine_prompt_civilization/use_cases/prompt_ecology/ingest.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 153 | `omega_engine_prompt_civilization/use_cases/rank.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 154 | `omega_engine_prompt_civilization/use_cases/research_mutation.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 155 | `omega_engine_prompt_civilization/use_cases/research_selection.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 156 | `omega_engine_prompt_civilization/use_cases/transitive_immunity.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |
| 157 | `omega_engine_prompt_civilization/use_cases/view_engine.py` | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 3.7, § 5.3 |

---

## 5. `experiments/pfp/` (`[CODEX_d8260ceb]`: `wf01`–`wf57`, `22` Subdirs & `13` Root Files = `35,956` Files)

All subsystems under [experiments/pfp/](../pfp/README.md) (`d8260ceb`) are covered in [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md).

### 5.1 Workflows `wf01`–`wf57` & Supporting `workflows/` Subdirectories

| Subdirectory (`omega_codex`) | File Count | Covering Document | Section(s) |
|---|---:|---|---|
| [experiments/pfp/workflows/dag/](../pfp/workflows/dag/) | 5 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| [experiments/pfp/workflows/experiments/](../pfp/workflows/experiments/) | 8 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 6, § 8.2 |
| [experiments/pfp/workflows/library/](../pfp/workflows/library/) | 179 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 6, § 8.2 |
| [experiments/pfp/workflows/tasks/](../pfp/workflows/tasks/) | 6543 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 6, § 8.2 |
| [experiments/pfp/workflows/wf01_typed_answer/](../pfp/workflows/wf01_typed_answer/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf02_full_slots/](../pfp/workflows/wf02_full_slots/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf03_mine_then_solve/](../pfp/workflows/wf03_mine_then_solve/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf04_five_agents_lggr/](../pfp/workflows/wf04_five_agents_lggr/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf05_checked_rewrite/](../pfp/workflows/wf05_checked_rewrite/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf06_dialect_sweep/](../pfp/workflows/wf06_dialect_sweep/) | 1449 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf07_typed_refusal/](../pfp/workflows/wf07_typed_refusal/) | 348 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf08_staged_sealed_packets/](../pfp/workflows/wf08_staged_sealed_packets/) | 12 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf09_bounded_check_and_repair/](../pfp/workflows/wf09_bounded_check_and_repair/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf10_local_to_global_obstruction_certificate/](../pfp/workflows/wf10_local_to_global_obstruction_certificate/) | 55 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf11_dual_certificate_synthesis/](../pfp/workflows/wf11_dual_certificate_synthesis/) | 911 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf12_mechanism_control_arms/](../pfp/workflows/wf12_mechanism_control_arms/) | 70 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf13_exact_domain_capsule_battery/](../pfp/workflows/wf13_exact_domain_capsule_battery/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf14_immune_failure_classification/](../pfp/workflows/wf14_immune_failure_classification/) | 5 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf15_adversary_tribunal/](../pfp/workflows/wf15_adversary_tribunal/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf16_substrate_crosswalk/](../pfp/workflows/wf16_substrate_crosswalk/) | 22 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf17_witnessed_difference_programme/](../pfp/workflows/wf17_witnessed_difference_programme/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf18_dossier_replay_campaign/](../pfp/workflows/wf18_dossier_replay_campaign/) | 803 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf19_failure_derived_rule_transfer/](../pfp/workflows/wf19_failure_derived_rule_transfer/) | 483 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf20_derivation_loop_with_lift_grants/](../pfp/workflows/wf20_derivation_loop_with_lift_grants/) | 1432 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf21_structural_prompt_rewriting/](../pfp/workflows/wf21_structural_prompt_rewriting/) | 20 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf22_certified_cost_ladder/](../pfp/workflows/wf22_certified_cost_ladder/) | 119 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf23_judge_packet_custody_audit/](../pfp/workflows/wf23_judge_packet_custody_audit/) | 18 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf24_pinned_token_operational_scratchpad/](../pfp/workflows/wf24_pinned_token_operational_scratchpad/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf25_hierarchical_decimation/](../pfp/workflows/wf25_hierarchical_decimation/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf26_multi_round_antibody_dialogue/](../pfp/workflows/wf26_multi_round_antibody_dialogue/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf27_hinted_retraction_with_a_stationary_loop_detector/](../pfp/workflows/wf27_hinted_retraction_with_a_stationary_loop_detector/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf28_eight_role_audit_dialogue/](../pfp/workflows/wf28_eight_role_audit_dialogue/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf29_checker_synthesis_scored_by_mutation_kill_rate/](../pfp/workflows/wf29_checker_synthesis_scored_by_mutation_kill_rate/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf30_constraint_forcing_anti_recitation/](../pfp/workflows/wf30_constraint_forcing_anti_recitation/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf31_multi_agent_tournament_with_held_out_cross_validation/](../pfp/workflows/wf31_multi_agent_tournament_with_held_out_cross_validation/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf32_claim_scoped_receipt/](../pfp/workflows/wf32_claim_scoped_receipt/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf33_recursive_re_entry_with_shared_fuel/](../pfp/workflows/wf33_recursive_re_entry_with_shared_fuel/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf34_future_faithful_compression_and_bounded_context/](../pfp/workflows/wf34_future_faithful_compression_and_bounded_context/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf35_proposal_channel_comparison/](../pfp/workflows/wf35_proposal_channel_comparison/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf36_guarded_staged_slot_materialisation/](../pfp/workflows/wf36_guarded_staged_slot_materialisation/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf37_evidence_bound_harness_evolution/](../pfp/workflows/wf37_evidence_bound_harness_evolution/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf38_diagnostic_trace_proposal_selection/](../pfp/workflows/wf38_diagnostic_trace_proposal_selection/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf39_authority_firewall_gate/](../pfp/workflows/wf39_authority_firewall_gate/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf40_restart_boundary_after_exhausted_repair/](../pfp/workflows/wf40_restart_boundary_after_exhausted_repair/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf41_detector_adequacy_and_two_signal_admission/](../pfp/workflows/wf41_detector_adequacy_and_two_signal_admission/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf42_reasoning_trace_validation/](../pfp/workflows/wf42_reasoning_trace_validation/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf43_gate_honesty_and_answer_free_leak_audit/](../pfp/workflows/wf43_gate_honesty_and_answer_free_leak_audit/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf44_exact_certificate_presets/](../pfp/workflows/wf44_exact_certificate_presets/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf45_finite_terminal_selector_and_plenitude_test/](../pfp/workflows/wf45_finite_terminal_selector_and_plenitude_test/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf46_boundary_sufficiency_and_gluing_diagnostic/](../pfp/workflows/wf46_boundary_sufficiency_and_gluing_diagnostic/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf47_resumable_bounded_frontier_search/](../pfp/workflows/wf47_resumable_bounded_frontier_search/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf48_commit_reveal_with_a_hostile_mutation_gate/](../pfp/workflows/wf48_commit_reveal_with_a_hostile_mutation_gate/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf49_query_preservation_stage_and_mode_campaign/](../pfp/workflows/wf49_query_preservation_stage_and_mode_campaign/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf50_repo_hygiene/](../pfp/workflows/wf50_repo_hygiene/) | 6 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf51_exclusion_hypotheses_with_cheapest_falsifiers/](../pfp/workflows/wf51_exclusion_hypotheses_with_cheapest_falsifiers/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf52_finite_qm_benchmark/](../pfp/workflows/wf52_finite_qm_benchmark/) | 571 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf53_industry_replacement_benchmark/](../pfp/workflows/wf53_industry_replacement_benchmark/) | 45 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf54_five_seam_mechanism_showcase/](../pfp/workflows/wf54_five_seam_mechanism_showcase/) | 5 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf55_failure_ledger_with_trial_gated_rules/](../pfp/workflows/wf55_failure_ledger_with_trial_gated_rules/) | 2 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf56_host_run_operad_candidates/](../pfp/workflows/wf56_host_run_operad_candidates/) | 2 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| [experiments/pfp/workflows/wf57_host_tested_patch_repair/](../pfp/workflows/wf57_host_tested_patch_repair/) | 4 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1 |
| Root files under `experiments/pfp/workflows/` (e.g., [README.md](../pfp/workflows/README.md)) | 2 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 8.1–§ 8.2 |

### 5.2 All `13` Root Files (Verbatim) & `22` Top-Level Subdirectories (`35,956` Total Files)

#### Root Files (13 Files Verbatim)

| # | File Path (`omega_codex`) | Covering Document | Section(s) |
|---:|---|---|---|
| 1 | [experiments/pfp/.gitattributes](../pfp/.gitattributes) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 2 | [experiments/pfp/.gitignore](../pfp/.gitignore) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 3 | [experiments/pfp/AGENTS.md](../pfp/AGENTS.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 4 | [experiments/pfp/CLAUDE.md](../pfp/CLAUDE.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 5 | [experiments/pfp/GEMINI.md](../pfp/GEMINI.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 6 | [experiments/pfp/IMPORT.md](../pfp/IMPORT.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 7 | [experiments/pfp/LICENSE](../pfp/LICENSE) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 8 | [experiments/pfp/README.md](../pfp/README.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 9 | [experiments/pfp/SCORING.md](../pfp/SCORING.md) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 10 | [experiments/pfp/SHA256SUMS](../pfp/SHA256SUMS) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 11 | [experiments/pfp/conftest.py](../pfp/conftest.py) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 12 | [experiments/pfp/pyproject.toml](../pfp/pyproject.toml) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |
| 13 | [experiments/pfp/report.json](../pfp/report.json) | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.3, § 8.2 |

#### Top-Level Subdirectories (22 Directories = `35,943` Files; `+ 13` Root = `35,956`)

| # | Subdirectory (`omega_codex`) | File Count | Covering Document | Section(s) |
|---:|---|---:|---|---|
| 1 | [experiments/pfp/actors/](../pfp/actors/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 5.3, § 7, § 8.2 |
| 2 | [experiments/pfp/atlas/](../pfp/atlas/) | 4803 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 3 | [experiments/pfp/code/](../pfp/code/) | 4352 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 2, § 6, § 8.2 |
| 4 | [experiments/pfp/contracts/](../pfp/contracts/) | 2 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 5 | [experiments/pfp/dag/](../pfp/dag/) | 3715 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 6 | [experiments/pfp/docs/](../pfp/docs/) | 9 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.2, § 6, § 8.2 |
| 7 | [experiments/pfp/eis/](../pfp/eis/) | 282 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.1–§ 4.2, § 8.2 |
| 8 | [experiments/pfp/experiments/](../pfp/experiments/) | 15 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 9 | [experiments/pfp/governance/](../pfp/governance/) | 371 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 10 | [experiments/pfp/institutions/](../pfp/institutions/) | 1 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 5.3, § 7, § 8.2 |
| 11 | [experiments/pfp/lean4/](../pfp/lean4/) | 20 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 12 | [experiments/pfp/operads/](../pfp/operads/) | 2190 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 5.3, § 8.2 |
| 13 | [experiments/pfp/ops/](../pfp/ops/) | 851 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3.4, § 6, § 8.2 |
| 14 | [experiments/pfp/pciv/](../pfp/pciv/) | 144 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 5.1–§ 5.2, § 8.2 |
| 15 | [experiments/pfp/pfp/](../pfp/pfp/) | 5790 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3.1–§ 3.2, § 4.2, § 8.2 |
| 16 | [experiments/pfp/pfp_core/](../pfp/pfp_core/) | 61 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3.5, § 4.2, § 8.1–§ 8.2 |
| 17 | [experiments/pfp/pfp_data/](../pfp/pfp_data/) | 35 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3.2, § 8.2 |
| 18 | [experiments/pfp/pfp_lab/](../pfp/pfp_lab/) | 68 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 19 | [experiments/pfp/plans/](../pfp/plans/) | 8 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6, § 8.2 |
| 20 | [experiments/pfp/prior_omega_reconstruction/](../pfp/prior_omega_reconstruction/) | 13 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 6–§ 7, § 8.2 |
| 21 | [experiments/pfp/tests/](../pfp/tests/) | 57 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 4.2, § 6, § 8.2 |
| 22 | [experiments/pfp/workflows/](../pfp/workflows/) | 13155 | [07](./07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md) | § 3, § 8.1–§ 8.2 |

---

## 6. `[LOCAL_WIP]` Deltas & `[FROZEN_V0.0RC]` `experiments/woland/_archive/`

### 6.1 Local `anomalon` WIP Deltas (`ac437050` + Dirty Working Tree)

The local `anomalon` checkout sits at `HEAD` `ac4370501c60a8c1dc61d41063eaecc88799a4b1` (`#1777`, 11 commits behind `[MAIN_ea049b0a]`) with **69** `git status --porcelain` items (**64** modified + **5** untracked). Of these, **33** items (**32** tracked diffs in `local_anomalon_wip_diff.txt` + **1** untracked test file `omega_engine_pfp/tests/level_engine/test_pinned_checker_execution.py`) belong to the reviewed estates and are mapped below; the remaining **36** items live outside the review scope (`.agents/`, `.claude/`, `.codex/`, `.github/`, `omega_engine_governance/`, `omega_engine_operads/`, `omega_engine_operations/`, `omega_engine_ppo/`, `tools/audit/`).

| # | File Path (Local `anomalon`) | Scope | Covering Document | Section(s) |
|---:|---|---|---|---|
| 1 | `omega_engine_woland/domain/intergates/intergate_loader.py` | M1 | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 3 (`[LOCAL_WIP]`) |
| 2 | `omega_engine_woland/infrastructure/teamwork_retinue.py` | M1 | [02](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) | § 3 (`[LOCAL_WIP]`) |
| 3 | `omega_engine_woland/profile/operating_profile.py` | M1 | [01](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) | § 3 (`[LOCAL_WIP]`) |
| 4 | `omega_engine_woland/experiments/kcsa_binding_v1/requirements.txt` | M2 | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 4.1 (`[LOCAL_WIP]`) |
| 5 | `omega_engine_woland/infrastructure/research/snapshot.py` | M2 | [03](./03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md) | § 4.1 (`[LOCAL_WIP]`) |
| 6 | `omega_engine/crates_rs/Cargo.lock` | M3/M4 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 4.3 (`[LOCAL_WIP]`) |
| 7 | `omega_engine/crates_rs/omega_sandbox/src/windows.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.5, § 4.3 |
| 8 | `omega_engine/crates_rs/omega_symbol_game/src/challenge.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 4.3 |
| 9 | `omega_engine/crates_rs/omega_symbol_game/src/invoke/tests.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 4.3 |
| 10 | `omega_engine/crates_rs/omega_symbol_game/src/invoke/workflow.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 4.3 |
| 11 | `omega_engine/crates_rs/omega_symbol_game/src/report_operation.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.3, § 4.3 |
| 12 | `omega_engine/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 4.3 |
| 13 | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/peak.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 4.3 |
| 14 | `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/reduction.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.4, § 4.3 |
| 15 | `omega_engine/crates_rs/tests/omega_symbol_game/challenge_commit_reveal.rs` | M3 | [05](./05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md) | § 2.8, § 4.3 |
| 16 | `omega_engine/crates_rs/omega_contracts/src/authorization_basis.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 4.2 |
| 17 | `omega_engine/crates_rs/omega_engines/src/licensed_commit.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.5, § 4.2 |
| 18 | `omega_engine/crates_rs/omega_policy/Cargo.toml` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 4.2 |
| 19 | `omega_engine/crates_rs/omega_policy/src/custody_manifest.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 4.2 |
| 20 | `omega_engine/crates_rs/omega_policy/src/lib.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 3.4, § 4.2 |
| 21 | `omega_engine/crates_rs/tests/omega_policy/custody_manifest_falsification.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 4.2, § 5.1 |
| 22 | `omega_engine/crates_rs/tests/omega_policy/licensing_boundary_holes.rs` | M4 | [06](./06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) | § 4.2, § 5.1 |
| 23 | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/relational_prompt_representation.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 24 | `omega_engine_pfp/domain/bounded_contexts/verification/lean_bridge.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 25 | `omega_engine_pfp/domain/shared_kernel/yaml_strict.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 26 | `omega_engine_pfp/entrypoints/cli/challenge_commands.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 27 | `omega_engine_pfp/infrastructure/adapters/finite_gauge/input_yaml.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 28 | `omega_engine_pfp/infrastructure/adapters/lake_sandbox_adapter.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 29 | `omega_engine_pfp/infrastructure/reach/targets.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 30 | `omega_engine_pfp/tests/lean_bridge/test_lake_sandbox_adapter.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 31 | `omega_engine_pfp/tests/test_challenge_cli.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 32 | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t2_sealed.py` | M6 | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |
| 33 | `omega_engine_pfp/tests/level_engine/test_pinned_checker_execution.py` | M6 (untracked) | [08](./08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) | § 4.2 (`[LOCAL_WIP]`) |

### 6.2 Frozen V0.0RC Reference Archive (`./_archive/`: `15` Files, `364,086` Bytes)

Preserved unmodified and read-only; referenced for historical V0.0RC provenance only in [00_INDEX.md](./00_INDEX.md) and [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md):

| # | Frozen File (`experiments/woland/_archive/`) | Bytes | Covering Document(s) |
|---:|---|---:|---|
| 1 | [./_archive/_textbooks/000_grounding_analysis.md](./_archive/_textbooks/000_grounding_analysis.md) | 5,242 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 2 | [./_archive/_textbooks/001_the_omega_engine.md](./_archive/_textbooks/001_the_omega_engine.md) | 103,202 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 3 | [./_archive/_textbooks/002_the_forge.md](./_archive/_textbooks/002_the_forge.md) | 22,686 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 4 | [./_archive/_textbooks/003_the_sieve.md](./_archive/_textbooks/003_the_sieve.md) | 25,445 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 5 | [./_archive/_textbooks/004_the_tower.md](./_archive/_textbooks/004_the_tower.md) | 26,663 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 6 | [./_archive/_textbooks/equations.tex](./_archive/_textbooks/equations.tex) | 5,576 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 7 | [./_archive/_textbooks/textbook.md](./_archive/_textbooks/textbook.md) | 118,449 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 8 | [./_archive/_textbooks/textbook_everettian_branching.md](./_archive/_textbooks/textbook_everettian_branching.md) | 5,766 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 9 | [./_archive/_textbooks/textbook_failure_patterns_motif_mining.md](./_archive/_textbooks/textbook_failure_patterns_motif_mining.md) | 3,187 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 10 | [./_archive/_textbooks/textbook_geodesic_prm.md](./_archive/_textbooks/textbook_geodesic_prm.md) | 4,618 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 11 | [./_archive/_textbooks/textbook_ring_3_geo_ablation_rotation_thimble.md](./_archive/_textbooks/textbook_ring_3_geo_ablation_rotation_thimble.md) | 5,121 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 12 | [./_archive/_textbooks/textbook_sbe_density_matrix.md](./_archive/_textbooks/textbook_sbe_density_matrix.md) | 17,908 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 13 | [./_archive/_textbooks/textbook_sbe_density_matrix_demo_worked_example.py](./_archive/_textbooks/textbook_sbe_density_matrix_demo_worked_example.py) | 8,288 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 14 | [./_archive/unified_narrative_system.md](./_archive/unified_narrative_system.md) | 7,058 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| 15 | [./_archive/unified_trace_system.md](./_archive/unified_trace_system.md) | 4,877 | [00_INDEX.md](./00_INDEX.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](./90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) |
| **Total** | **15 frozen files** | **364,086** | |
