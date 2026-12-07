# 08 — Anomalon `omega_engine_pfp`, `omega_engine_epistemic_immune_system`, `omega_engine_prompt_civilization` & Cross-Repo Evolution

**AuthorityEffect:** None.
**Milestone:** M6
**Source Baselines (Verified on Disk):**
- `[MAIN_ea049b0a]`: `dbccpage/anomalon` `main` @ `ea049b0a` (`anomalon_remote/` sparse checkout)
  - `omega_engine_pfp/`: **11,557** total files (**1,829** in `omega_engine_pfp_core.txt` + **983** in `omega_engine_pfp_level_engine_code.txt` = **2,812** manifest files; remainder in `omega_engine_pfp/tests/demo_004/` [**6,004**], non-code `omega_engine_pfp/infrastructure/level_engine/payload/` [**324**], `omega_engine_pfp/infrastructure/level_engine/lifts/` [**3**], non-manifest `omega_engine_pfp/infrastructure/level_engine/v1/` [**1,376** of **1,864**], and `omega_engine_pfp/infrastructure/level_engine/v2/` [**1,038**]).
  - `omega_engine_epistemic_immune_system/`: **289** total files.
  - `omega_engine_prompt_civilization/`: **157** total files.
- `[LOCAL_WIP]`: Local `anomalon` checkout (`ac4370501c60a8c1dc61d41063eaecc88799a4b1`, `#1777`, **11 commits behind** `main` `ea049b0a` `#1788`) + **10** tracked modified files and **1** untracked file (`omega_engine_pfp/tests/level_engine/test_pinned_checker_execution.py`) within M6 scope.
- `experiments/pfp/` (`[CODEX_d8260ceb]`): Deposited in `omega_codex` from `dbccpage/proposal_fidelity_protocol_pfp` @ `d8260ceb4013fd299fda11d4f4e5e809a658fde1` (see [experiments/pfp/README.md](../pfp/README.md) and [experiments/pfp/IMPORT.md](../pfp/IMPORT.md)).

---

## 1. Executive Summary & Evidence Scope

This document reviews the three interdependent Python/YAML/JSON estates in `anomalon` that implement and govern Proposal Fidelity Protocol (PFP), the Epistemic Immune System (EIS), and Prompt Civilization (PCIV), and compares them against their sibling/upstream evolution in `omega_codex` (`experiments/pfp/`, `@ d8260ceb`) and their native Rust crate counterparts (`omega_engine/crates_rs/`).

- **What inspected source and focused receipts support:**
  - `omega_engine_pfp/` is the combined application created by merging the former educational PFP package (`omega_engine_education/pfp`) into Symbol Game (`omega_engine_symbol_game`) and retiring the former pilot corpus (`PILOT_CORPUS_RETIRED.md`, `RETIRED_TESTS.json`) back to `dbccpage/proposal_fidelity_protocol_pfp`.
  - Clean Architecture layering is explicitly structured (`domain/` -> `use_cases/` -> `controllers/` / `entrypoints/composition_root.py` <- `infrastructure/`), with an AST dependency audit (`omega_engine_pfp/CLEAN_ARCHITECTURE_AUDIT.md`) and EIS AST boundary test (`omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py`).
  - Native Rust delegation routes through one OEOS process seam (`omega_engine_operating_system.adapters.rust_host.ffi.RustSymbolGameHost` targeting `omega_symbol_game`, plus `pfp_operad` in `omega_engine_pfp/workflows/operad_host.py`).
  - Cross-repo byte/normalized parity is tracked offline by `omega_engine_pfp/convergence/verify.py` and `omega_engine_pfp/workflows/SOURCE.json`.
- **What remains `OPEN_RESIDUAL`, `RESEARCH_FIXTURE_REPLAY`, or unverified:**
  - Per `omega_engine_pfp/migration_manifest.json`, `migration_complete` is `false`: seven migration areas remain open in Python (`prompt_identity_and_turn_lifecycle_parity`, `durable_provider_budget_and_custody`, `native_repository_and_event_transactions`, `research_pin_lean_and_reach_replay`, `installed_demo_resource_and_receipt_packaging`, `native_web_sessions`, `posix_process_isolation`).
  - Per `omega_engine_pfp/documentation/oepfp_v1_1_rc_specification.md` (Section 15), metadata validation and trait compilation do not establish end-to-end runtime migration, general DPO confluence, semantic density calibration, or full inoculation.
  - Per `omega_engine_epistemic_immune_system/documentation/oeeis_residual_obligations.md`, `DetectorRule.affinity_score` remains float/`f64` in the non-exact `stimulate` path, and six operator/empirical obligations remain open.
  - `omega_engine_pfp/infrastructure/level_engine/runner.py` returns `RESEARCH_FIXTURE_REPLAY` (`AuthorityEffect: None`), not theorem authority.
- **Narrowest defensible claim:** Inspected code, schemas, and custody manifests implement a layered Python orchestration and contract layer with fail-closed FFI delegation to native Rust crates for exact functionals, operad families, immune gating, and prompt civilization arithmetic, while explicitly gating unmigrated, relocated, or research-only paths behind typed refusals.
- **Next verification needed:** Execute targeted `pytest` subsets per bounded context (`omega_engine_pfp/tests/`, `omega_engine_epistemic_immune_system/tests/`, `omega_engine_prompt_civilization/tests/`) against a built `omega_symbol_game` and `pfp_operad` binary, and reconcile the 11 `[LOCAL_WIP]` security patches with `main` (`ea049b0a`).

---

## 2. Architectural & Dependency Map

### 2.1 Cross-Estate Clean Architecture & Native FFI Topology

All three `anomalon` packages follow Clean Architecture with inward dependency direction, delegating exact mathematics, canonical serialization, immune consensus, and civilization arithmetic to compiled Rust crates via the OEOS process seam:

```text
+-----------------------------------------------------------------------------------+
| Presentation / Composition Roots                                                  |
| - omega_engine_pfp/entrypoints/composition_root.py, cli/, api/, web/              |
| - omega_engine_pfp/controllers/ (8 modules, zero direct infra imports)            |
| - omega_engine_epistemic_immune_system/entrypoints/demo_4e_cogsci_autopoiesis.py  |
| - omega_engine_prompt_civilization/controllers/ & frontend/cli/, presenters/      |
+-----------------------------------------+-----------------------------------------+
                                          | invokes Commands/Queries & injects Ports
                                          v
+-----------------------------------------------------------------------------------+
| Application / Use Cases                                                           |
| - omega_engine_pfp/use_cases/ (CQRS commands/ & queries/, detector_adequacy/,     |
|   problem_builders/, pfp_prompt.py, pfp_proposal.py, pfp_stages.py, etc.)         |
| - omega_engine_epistemic_immune_system/use_cases/ (guard_activation.py,           |
|   two_signal_regulation.py, antibody_admission.py, provisional_promotion.py, etc.)|
| - omega_engine_prompt_civilization/use_cases/ (lamarckian_loop.py, immunity.py,   |
|   rank.py, forge.py, fitness.py, intelligence_metabolism/, prompt_ecology/)       |
+-----------------------------------------+-----------------------------------------+
                                          | operates on pure Entities/VOs/Aggregates
                                          v
+-----------------------------------------------------------------------------------+
| Domain Core (Zero-Float Fraction/Q, Exact-Type Equality, AuthorityEffect: None)   |
| - omega_engine_pfp/domain/ (bounded_contexts/{governance,mathematics,symbol_game, |
|   verification}, aggregates/, entities/, value_objects/, events/, ports/,           |
|   shared_kernel/, specifications/)                                                |
| - omega_engine_epistemic_immune_system/domain/ (danger_gate.py, danger_signals.py,|
|   external_admission.py, guard_activation.py, pharmacy_catalog.py, thymus.py...)  |
| - omega_engine_prompt_civilization/domain/ (models.py, lamarckian.py, society.py, |
|   elenchus.py, causal_witness.py, intelligence_metabolism/, prompt_ecology/)       |
+-----------------------------------------+-----------------------------------------+
                                          ^ implements Ports (DIP)
                                          |
+-----------------------------------------+-----------------------------------------+
| Infrastructure / Adapters / Native Process Seams                                  |
| - omega_engine_pfp/ffi.py -> OEOS RustSymbolGameHost (omega_symbol_game binary)   |
| - omega_engine_pfp/workflows/operad_host.py -> pfp_operad binary (pfp_operads)    |
| - omega_engine_epistemic_immune_system/infrastructure/native_domain.py -> OEOS    |
| - omega_engine_prompt_civilization/ffi.py -> OEOS RustSymbolGameHost              |
| - omega_engine_pfp/infrastructure/level_engine/ & reach/ & adapters/mssn_research/|
+-----------------------------------------------------------------------------------+
```

### 2.2 Cross-Repo & Cross-Estate Binding Map

| Producer / Caller | Consumed Seam / Target | Mechanism / Artifact | Purpose & Authority Fence |
|---|---|---|---|
| `omega_engine_pfp/ffi.py` | `omega_engine/crates_rs/omega_symbol_game` (via OEOS `RustSymbolGameHost`) | `invoke_runtime(action, payload)` | Executes canonical wire, code change, exact math, L1 primal-dual, `functional_evaluate`, `ddc_verify_tape`, `prime_*`, `lggr_*`, `stabilizer_*`, `lean_*`, `cochain_evaluate` (`AuthorityEffect: None`). |
| `omega_engine_pfp/functional_boundary.py` | `omega_engine/crates_rs/omega_functional/src` | `RUST_FUNCTIONAL_REQUIRED` refusal | Blocks Python code from minting `Phi1`, `Gamma2`, or `Xi`. |
| `omega_engine_pfp/workflows/families/base.py` (`HostedFamily`) | `omega_engine/crates_rs/pfp_operads` (`pfp_operad`) | `omega_engine_pfp/workflows/operad_host.py` (`family next`, `family judge`) | Host constructs and leak-checks prompts (`SEALED_LEAK`), evaluates family predicates, emits ledger failures. |
| `omega_engine_epistemic_immune_system/infrastructure/native_domain.py` | `omega_engine/crates_rs/omega_epistemic_immune_system` (via OEOS) | `immune_allostery`, `immune_clonal`, `immune_admission`, `immune_activation` | Native Hill consensus, clonal mutation/boost, external admission checks, and 4-conjunct guard activation. |
| `omega_engine_epistemic_immune_system/use_cases/two_signal_regulation.py` | `omega_engine_pfp/workflows/wf52_offline/charpoly_wire.py` | Python module import | `NormalizedMatcher` normalizes characteristic polynomial wires before Signal 1 pattern matching. |
| `omega_engine_pfp/domain/bounded_contexts/governance/immune/turn_loop_wiring.py` | `omega_engine/crates_rs/omega_epistemic_immune_system` | `pfp_immune_turn_loop` action via `ports.py` | Legacy PFP-embedded 7-point turn-loop immune coordinator delegating to Rust. |
| `omega_engine_prompt_civilization/ffi.py` & `controllers/` | `omega_engine/crates_rs/omega_prompt_civilization` & `omega_prompt_workbench` | `prompt_civilization`, `prompt_rank`, `prompt_metabolism`, `learning_signals`, `prompt_workbench` | Native Socratic interrogation, demographic transitions, Pareto dominance, PageRank, attenuation `(1/2)^d`, metabolism, and workbench bundling. |
| `omega_engine_prompt_civilization/use_cases/immunity.py` | EIS + PFP (`BoundImmuneStoreV1`) | `resolve_civilization_immune_store` | Resolves `oeeis:registry:v1` to `PharmacyCatalogRepository`, `LamarckianReceiptStore`, `AntibodyRegistry`, and `GlobalCustodyRegistryV1`. |
| `omega_engine_pfp/convergence/verify.py` | `dbccpage/proposal_fidelity_protocol_pfp` (`bf3fbf73`) + `theory_of_finite_quantum_mechanics` (`e45ed2e1`) | `convergence_manifest.json`, `workflows/SOURCE.json` | Offline SHA-256 and rename-normalized parity verification across 202 `omega_quantum_physics` modules, 5 kernel crates, TFQM Lean bindings, and ported `workflows/`. |

---

## 3. Subsystem-by-Subsystem Deep Notes

### 3.1 `omega_engine_pfp/` — Root Boundaries, Custody, and Retirement (`14` root files)

- **`omega_engine_pfp/ffi.py`** (`RustSymbolGameHost`, `find_omega_symbol_game_binary`, `PathOk`): Enforces `RULE_FFI_SEAM_ISOLATION_001` by delegating binary discovery (`locate_host_binary`) and process execution to `omega_engine_operating_system.adapters.rust_host.ffi` rather than searching `target/{debug,release}` directly. Exposes 30+ typed host operations (`canonical_wire`, `parse_unified_diff`, `create_code_change_proposal`, `submit_patch_candidate`, `evaluate_patch_gates`, `intake_research_sources`, `score_discrete_proposal`, `rank_candidate_proposals`, `classify_gauge_board`, `exact_*`, `verify_l1_certificate`, `exact_solve_l1_primal_dual`, `functional_evaluate`, `functional_verify`, `ddc_verify_tape`, `prime_admit`, `prime_replay_decide`, `lggr_classify`, `lggr_soundness`, `pharmacy_detect`, `verify_phi1_form`, `stabilizer_solve`, `stabilizer_check`, `jcs_*`, `verify_decode_receipt`, `detect_stationary_attractor`, `lean_scan_sources`, `lean_audit_report`, `decompose_task`, `prime_descent`, `evaluate_prompt_cochain`).
- **`omega_engine_pfp/functional_boundary.py`**: Enforces `RUST_FUNCTIONAL_REQUIRED`, refusing any legacy Python producer attempting to mint `Phi1`, `Gamma2`, or `Xi` (sole calculator: `omega_engine/crates_rs/omega_functional/src`).
- **`omega_engine_pfp/gate.py`** (`CandidateEvaluationGateV1`, `compute_checker_closure_digest`): Implements F-BIO-02 kinetic proofreading / monotone refusal (`STAGE_REENTRY_REFUSED` once `REJECTED`; only `INCONCLUSIVE` may retry). Computes Merkle SHA-256 over `CHECKER_CLOSURE_FILES` (`gate.py`, `functional_boundary.py`, `ffi.py`, `domain/pfp_ingress.py`, `parent_verification.py`) and refuses `CHECKER_CLOSURE_INCOMPLETE` / `CHECKER_CUSTODY_MISMATCH`. When `require_parent_verification=True`, `ACCEPTED` is reachable only via `verify_and_record` backed by a `ParentVerifier`.
- **`omega_engine_pfp/parent_verification.py`** (`OutputComparisonVerifier`, `VerificationCase`, `VerificationRecord`): Treats sandboxed child stdout as untrusted; parent executes `ProcessSandboxPort` per parent-chosen case and compares captured stdout bytes against parent-computed expectations (`VERIFICATION_EXECUTION_REFUSED`, `VERIFICATION_PLAN_EMPTY`).
- **`omega_engine_pfp/projection.py`** (`CompactContextV1`, `project_compact`): Enforces `COMPACT_CHAR_BUDGET = 1300` bytes on canonical JSON, non-empty `certified_scope`, `sha256:` `receipt_sha256`, and rejects `final_answer_certified=True` if `uncertified_obligations` remain or if emitted from an intermediate context (`CONTRADICTION_FINAL_ANSWER_CLAIM`, `OVER_BUDGET_CONTEXT_REFUSED`).
- **`omega_engine_pfp/shelf.py`** (`PromptShapeShelf`, `ShapeSignature`, `ShelfEntry`): Content-addressed O(1) lookup (`contract_id:regime_id:schema_digest` -> `ShelfEntry`) plus closed monomial/sparse/cochain/grid validators (`DUPLICATE_POWERS`, `FIVE_COEFFICIENT_ARRAYS_REQUIRED`, `CLOSED_MONOMIAL_OBJECT_REQUIRED`, `THREE_EXACT_EXPONENTS_0_TO_4_REQUIRED`, `NONMONIC_LEADING_COEFFICIENT`, `JSON_INTEGER_OUT_OF_PROFILE`).
- **`omega_engine_pfp/PILOT_CORPUS_RETIRED.md` & `omega_engine_pfp/RETIRED_TESTS.json`**: Record the 2026-11-11/12/13 retirement of pilot-corpus consumers (`challenge_execution.py`, `challenge_live.py`, `numbered_prompts.py`, plus `omega_engine_woland` counterparts `challenge_play.py`, `mechanism_play.py`), removal of PREREG-DA-001 Stage B direct `urllib` Anthropic caller (`stage_b.py`, `stage_b_analysis.py`), removal of `C051` from `mssn_research/catalog.json`, and disposition of **45** test-bearing files (**376** test functions) + **1** helper file + **47** test functions from retained files (`10` `moved_and_runnable`, `30` `moved_not_green_here`, `2` `replaced_in_place`, `22` `retired_with_feature`, `0` `still_owed`). Retained entrypoints (`infrastructure/pilot_runners/challenge_host_control.py`, `pfp run-seed`, PREREG-DA-001 battery) now fail closed with `PILOT_CORPUS_RELOCATED`, `PILOT_SEED_CORPUS_UNAVAILABLE`, or `OUTCOME_JUDGE_UNAVAILABLE:PILOT_CORPUS_RELOCATED`.
- **`omega_engine_pfp/migration_manifest.json`**: Schema `omega.symbol-game.migration-manifest.v2` (`migration_complete: false`). Records `education_retirement` (relocation of `omega_engine_education/pfp` and 6,798 `omega_engine_education/pilots` files), `current_python_source_dispositions`, `driver_prompt_binding` (`omega.symbol-game.turn-driver.prompt-identity.v1`), `prompt_artifact_parity` (`omega_symbol_game_runtime/src/prompt_artifact.rs`, 1 MiB body / 12 MiB runtime envelope), 9 `implemented` items, and 7 `remaining` items.

### 3.2 `omega_engine_pfp/domain/` (`371` files)

Partitioned into `aggregates/` (`23`), `entities/` (`21`), `value_objects/` (`16`), `events/` (`2`), `ports/` (`30`), `errors/` (`3`), `prompts/` (`1`), `services/` (`12`), `shared_kernel/` (`67`), `specifications/` (`3`), `bounded_contexts/` (`174`), plus `19` top-level `domain/*.py` and `domain/admission.yaml` modules:

1. **`domain/bounded_contexts/governance/` (`38` files)**:
   - `immune/` (`9` files): Legacy PFP-embedded immune copy (`danger_gate.py`, `allostery.py`, `complement.py`, `mhc.py`, `proofreading.py`, `ports.py`, `turn_loop_wiring.py`). Explicitly documented as legacy: its `TwoSignalDangerGate` puts HIGH/CRITICAL Signal 2 alone into `DEFENSIVE_LOCKDOWN` and lacks `assert_signals_independent`, whereas `turn_loop_wiring.py` (`TurnLoopImmuneCoordinator`) delegates the 7-point turn pipeline to Rust `omega_epistemic_immune_system::pfp_turn_loop` (`pfp_immune_turn_loop`, noting Thymus was retired from turn execution).
   - `mssn_research/` (`20` files): Pure domain `grammar/` (`authority.py`, `rewriting.py`, `spectral_geometry.py`, `quantification.py`, `exact_structures.py`, policies) and `packets/` (`entities.py`, `invariants.py`, `parser.py`, `value_objects.py`).
   - `documentation_integrity/` (`4` files) + `type_register.py` + `fixtures/` (`2` files).
2. **`domain/bounded_contexts/mathematics/` (`63` files)**:
   - Covers `ast_cochain/` (AST dependency complex extraction & layer ranks), `cohomology/` (`certificate_checker.py`, `solver.py`, `validation.py`), `exact/` (`q.py`, `native.py`), `homology/` (`carrier.py`, `cochain.py`, `cycle_balance.py`, `ddc.py`, `qddc.py`), `normal_forms/` (`bqnf_validator.py`, `contracts.py`, `quantum_forms.py`, `relational.py`, `relational_advanced.py`, `topology.py`), `quantum/` (`hamiltonian.py`, `pauli.py`, `certificate_checker.py`), `rewriting/` (`finite_dpo.py` — bounded fixed-schema attributed directed-graph DPO semantics), and `tower/` (`grammar.py`, `level_engine.py`).
3. **`domain/bounded_contexts/symbol_game/` (`43` files)**:
   - `stages/` (`stages.py`, `modes.py`, `host_stages.py`, `host_wire.py`, `mode_catalog.py`, `demos.py`): Strict Pydantic v2 models for the 11 canonical stages (`admit`, `ideation`, `audit`, `l2_extraction`, `evaluation`, `adversarial`, `challenge_replay`, `selection`, `receipt`, `hand_off`, `evidence_plan`) bound to `SEAT_BY_STAGE` (`seat_begemot`, `seat_koroviev`, `seat_woland`, `seat_margarita`, `seat_the_master` from `omega_woland/src/council_layout_v1.json`) and `HOST_STAGES` (`1, 5, 7, 8, 9, 10`), enforcing `Stage10Response.authorized_by: Literal[None]` (human promotion firewall) and `ReplayOutcome` (`OPEN_OBSTRUCTION`, `CONTROL`, `DISCARDED`). Also validates the 20 modes (`ModesManifest`, Clusters I–V).
   - `prompt_representations/` (incl. `relational_prompt_representation.py`, `symbolic_prompt_representation.py`), `prompt_artifact/`, `prompt_environment/`, `prompt_turn/`, `routing/`, `obstructions/`, `operad/`.
4. **`domain/bounded_contexts/verification/` (`29` files)**:
   - `lean_bridge.py`: Pure domain models (`STANDARD_LEAN_AXIOMS = ("propext", "Quot.sound", "Classical.choice")`, `LeanProofWitness` with `Fraction`, `FormalCertificateBridge`, `LeanVerificationRequest`, `LeanVerificationReceipt`).
   - `bridge/` (`15` files): `symbol_game_emitter.py`, `symbol_game_packets.py`, `symbol_game_packet_ledger.py`, `sbe.py`, `trace_models.py`, `unified_oe_trace.py`, `pharmacy_seeder.py`, `ast_cochain_extractor.py`.
   - `contracts/` (`9` files): `pfp_calculations.py`, `pfp_runtime.py`, `gate_types.py`, `gates.py`, `schemas.py`, `staged_operad.py`.
   - `decode_controls/` (`3` files): Relocated out of `tests/demo_004/` during Clean Architecture remediation (`schemas.py`, `checkers.py`).

### 3.3 `omega_engine_pfp/` Application, Presentation, Schemas, Regimes & Governance

- **`use_cases/` (`51` files), `controllers/` (`8` files), `entrypoints/` (`35` files)**:
  - Separated into CQRS `use_cases/commands/` (`dtos.py`, `handlers.py`) and `use_cases/queries/` (`dtos.py`, `handlers.py`), plus `detector_adequacy/` (`7` files: `battery.py`, `detectors.py`, `heldout.py`, `local_battery.py`, `local_detector.py`, `traces.py`, `witness_replay.py`) and `problem_builders/` (`airy_problem.py`, `coda_problem.py`, `mub6_problem.py`).
  - `entrypoints/composition_root.py` acts as the sole dependency-injection assembly boundary so `controllers/` (`pfp_controller.py`, `symbol_game_controller.py`, `symbol_game_engine.py`, `turn_driver_controller.py`, `code_change_controller.py`, `prompt_controller.py`, `turn_controller.py`) contain zero direct infrastructure imports.
  - `entrypoints/cli/` (`20` files) exposes `pfp`, `symbol-game`, and `level-engine` commands; `entrypoints/api/` (`4`) and `entrypoints/web/` (`5`) expose workbench HTTP/UI surfaces.
- **`packet_schemas/` (`14` files)**: JSON Schemas for content-addressed wire envelopes (`packet_envelope_v2`, `llm_turn_v1`, `code_change_proposal_v1`, `prompt_artifact_v1`, `candidate_artifact_v1`, `coboundary_score_v1`, `elimination_receipt_v1`, `evaluation_receipt_v1`, `rust_prime_host_*_v1`) and `kill_condition_refusal_map_v1.json` (17 clean-spine kill conditions `F-02`..`F-20`, `T0-I1`, `T0-I5` mapped to closed host refusal codes). Renamed from `stages/` on 2026-10-17 under `RULE_PROMPT_PACKET_STAGE_MODE_001` to stop conflating packets with pipeline stages (`infrastructure/yaml/stages/`).
- **`regimes/` (`5` files)**: `regime_manifest.json` pinning SHA-256 digests of 4 v1 regime files (`branch_o_observational`, `branch_q_opaque_normalizer`, `branch_u_undecidable`, `fence_only`).
- **`type_register/` (`2` files)**: `type_register.yaml` + `README.md`, tracking **106** model/enum modules and **12** unresolved public-name collisions (e.g., `CandidateId`, `ReceiptId`, `DomainError`, `ModesManifest`) without claiming schema unification.
- **`convergence/` (`6` files)**: `verify.py` + `convergence_manifest.json` + tests, verifying SHA-256 parity across `anomalon`, `proposal_fidelity_protocol_pfp` (`bf3fbf73`), and `theory_of_finite_quantum_mechanics` (`e45ed2e1`).
- **`documentation_integrity/` (`18` files)**, **`experiments/p1_rewrite_ab/` (`14` files)**, **`fixtures/` (`25` files)**, **`scripts/` (`5` files)**: Support automated doc/frontmatter/archive-lock linting (`docs_integrity.py`), P1 Hodge/Tier-S rewrite A/B tasks, finite QM/operad-spec/empirical fixtures, and `oepfp_v1_1_rc_specification.md` custody verification (`verify_v1_1_rc_specification.py`, `check_v1_1_rc_references.py`).

### 3.4 `omega_engine_pfp/workflows/` (`175` files)

- **`workflows/SOURCE.json`** + root workflow runtime modules (`operad_host.py`, `workflow_accounting.py`, `workflow_runtime.py`, `workflow_tasks.py`): Tracks exact LF SHA-256 provenance of ported workflow code from `dbccpage/proposal_fidelity_protocol_pfp` (`b81d9270c2145d3f77cbfb7ae2444c1c623bcd80`) and maps old package names (`pfp_core.workflow_families` -> `omega_engine_pfp.workflows.families`, `eis` -> `omega_engine_epistemic_immune_system`, `pciv` -> `omega_engine_prompt_civilization`).
- **`workflows/wf0001/`–`wf0005/` (`60` files)**: Standalone automated workflow packages implementing WF1 (1-shot P* + `integer_sum_v1` check), WF2 (all operad slots + DDC emission), WF3 (2-call miner -> screen/freeze -> solver), WF4 (1 miner + 5 solvers + LGGR local/global checks), and WF5 (checked PFP grammar `packet.ebnf` rewrite `rewrite.py` + `DECODER_INSTRUCTION` before WF4).
- **`workflows/families/` (`56` files)**: Executable family implementations across 9 CODA layers (`layer1.py`–`layer9.py`), `learning.py`, `candidates.py`, `repair.py`, `civilization.py`, `immunity.py`, `immune_host.py`, `caller_feedback.py`, `llm_mechanisms.py`, `operad_pipe.py`, `operad_ledger.py`, plus `HostedFamily` in `base.py` which delegates prompt generation, `SEALED_LEAK` refusal, and predicate judging directly to Rust `pfp_operad family`.
- **`workflows/wf52_offline/` (`8`), `wf53_offline/` (`31`), `wf54_offline/` (`4`)**:
  - `wf52_offline`: Offline deterministic controls for Hamiltonian 48-coefficient verification and `charpoly_wire` rational/monomial normalization (`NONMONIC_LEADING_COEFFICIENT`, `DUPLICATE_POWERS`).
  - `wf53_offline`: Offline 4-task × 4-arm fault-injection simulation (`direct_baseline`, `industry_*`, `pfp_eis_pciv_regulated`) with PCIV genome selection, causal taint, operad trace quotienting, and two-phase `freeze_digest` -> `sealed_evaluator/` grading (`offline_policy_verification_not_live_llm_evidence`).
  - `wf54_offline`: Offline 5-seam LLM intervention & receipt-to-weight controls (Seam 1 `T=0` quotient collapse & `certificate_first`; Seam 2 token-trie masking & `DecodeControlReceipt`; Seam 3 host C006 scratchpad & AM-4/Treg stationary attractor; Seam 4 EIS two-signal attention intervention gate with `TWO_SIGNAL_COLLAPSE` on `attention_probe`; Seam 5 verified `(w1, l1)` receipt triples & 7 contamination refusals).

### 3.5 `omega_engine_pfp/infrastructure/` — `level_engine/`, `reach/`, `adapters/`, `yaml/` (`4,443` files)

- **`infrastructure/level_engine/` (`3,885` total files; `983` in `omega_engine_pfp_level_engine_code.txt`)**:
  - Root (`6` files: `__init__.py`, `context.py`, `finite_consumer.py`, `resolver.py`, `runner.py`, `vendor_loading.py`): `LevelEngineContext` enforces `_inside` path confinement, verifies `v2/lean/sources/manifest.json` (`level-engine.lean-read-resources.v2`, `build_receipt.json`, `axiom_audit_receipt.json`) before reading packaged Lean snapshots (`LEAN_SNAPSHOT_INVALID`), pins vendored `19L57G1` commit/tree (`RR-PIN`), and returns `RESEARCH_FIXTURE_REPLAY` (`AuthorityEffect: None`) from `ResearchLevelEngineRunner.run()`.
  - `host/` (`48` files), `adapters/` (`109` files: `L000`–`L100` + `T*`), `outward/` (`5` files, incl. `reach.py` building `reach-receipt/1` with `c1_identity_custody`..`c6_loss_and_authority`, `mssn.loss-ledger.v2`, and `compatibility_squares`), `lifts/` (`3` files), `payload/` (`651` total, `327` code), `v1/` (`1,864` total, `488` code), and `v2/` (`1,038` files across `bindings/`, `bundles/`, `lean/`, `validation/`).
- **`infrastructure/reach/` (`132` files)**:
  - `targets.py` loads pinned target checker Python modules from exact source bytes with restricted `ALLOWED_IMPORTS` (pure stdlib only), `VERDICT_KEY_RE` to detect flag-only payloads, and `probe_battery` (`empty_object`, `empty_list`, `null`, `lists_emptied`, `flags_for_data`, `verdict_only`, `data_plus_verdict`).
  - `data/v1/receipts/` (`108` files across `19L57G1/` [`22` files] and `19L57G1+harness/` [`86` files]) stores pre-recorded `reach-receipt/1` records.
- **`infrastructure/adapters/mssn_research/` (`254` files)**: `stage_000`–`stage_100` checkers (`104` files), `mss-000`–`mss-100` fixtures (`136` files; `C051` removed from `catalog.json` leaving 8 challenges), `contracts/` (`5` files), `bqnf_zero.py`, `meron_witness.py`, `sign_switching.py`.
- **`infrastructure/adapters/` (remaining `48` files)**: Includes `rust_pfp_math.py`, `rust_cohomology.py`, `rust_exact.py`, `rust_stabilizer.py`, `rust_scoring.py`, `rust_reply_control.py`, `rust_lggr.py`, `rust_symbolic_dialogue.py`, `lake_sandbox_adapter.py`, `pfp_frozen_replay.py`, `finite_gauge/` (`8` files), `decode_controls/`, `oewas/`.
- **`infrastructure/yaml/` (`166` files)**: Canonical stage definitions (`stages/`), 20 modes (`modes/`), schemas (`schemas/`), taxonomy (`taxonomy/`), fixtures, and prompt templates.

---

### 3.6 `omega_engine_epistemic_immune_system/` (`289` files)

Sovereign Epistemic Immune System package following Clean Architecture:

- **`domain/` (`27` files)**:
  - `danger_gate.py`: Enforces strict Matzinger Two-Signal Law (`TOLERATED`, `DIAGNOSTIC_ONLY` for Signal 1 alone **or** Signal 2 alone regardless of severity, `QUARANTINED`/`DEFENSIVE_LOCKDOWN` only when both Signal 1 and independent Signal 2 co-occur). `evaluate_independent` and `TwoSignalRegulatorV1` refuse derived/model-authored Signal 2 (`FORBIDDEN_DANGER_OBSERVERS`: `MODEL`, `LLM`, `AGENT`, `DETECTOR`, `MATCHER`, `derived_from_signal1`) with `TWO_SIGNAL_COLLAPSE`. `ImmuneEvaluationEngineV1` separates `provisional` (`FINDING`) from `human_admitted` (`REFUSE`/`FINDING`).
  - `external_admission.py`: Implements `EPIC-OE-PHARMACY-001`: (1) `farm_candidate` has no status parameter (`CANDIDATE` forced); (2) single observation cannot promote (`required_distinct >= 2`, counted by `observation_digest`); (3) requires all 5 SHA-256/producer bindings and refuses `positive_fixture_digest == negative_fixture_digest` (`FIXTURES_IDENTICAL`). `HumanAdmissionApplierV1` checks `issuer`, `scope`, `receipt_sha256`, and `rule_bytes_sha256` (`DECISION_BINDING_MISMATCH`).
  - `allostery.py`, `clonal_selection.py`, `thymus.py`, `treg.py`, `anergy.py`, `guard_activation.py`, `host_health.py`, `pharmacy_catalog.py`, `provisional_promotion.py`, `ports.py`, `value_objects.py`, `normalize.py`, `safe_pattern.py`.
- **`use_cases/` (`18` files)** & **`infrastructure/` (`14` files)**:
  - `infrastructure/native_domain.py` delegates `immune_allostery` (replaced Python after 8,739 parity cases), `immune_clonal`, `immune_admission`, and `immune_activation` to `RustSymbolGameHost` (`omega_epistemic_immune_system` crate).
  - `use_cases/guard_activation.py` (`activate_learned_guard`) constructs `DangerSignalReceiptV1` from a host `DangerSensor` over subject bytes, checks external admission & suspension via `GuardStatePort`, calls `native_activation`, and checks `HostHealthPort.require_healthy(...)`.
  - `use_cases/two_signal_regulation.py` composes `ThymusSelfPanelBuilder`, `NormalizedMatcher` (importing `omega_engine_pfp/workflows/wf52_offline/charpoly_wire.py`), `TwoSignalRegulatorV1`, and `QMInvariantAntibodySuiteV1` (10 public-invariant checks with `final_answer_certified = False` enforced).
  - `infrastructure/authenticated_custody.py` provides Ed25519 signature verification policy over admission receipts.
- **`antibodies/` (`123` files)**, **`antiskills/` (`26` files)**, **`receipts/` (`8` files)**, **`tests/` (`64` files)**, **`documentation/` (`3` files)**:
  - `antibodies/` holds `ab_*.json` (`58` files), `anti_*.yaml` (`37` files), `specs/anti_*.yaml` (`15` files), `definitions/` (`7` YAML/JSON files), `admissions/` (`2`), `candidates/` (`2`), `antibodies_log.md` (`1`), and `pharmacy_catalog.json` (`1`) (total `123`).
  - `antiskills/` holds `admitted/truth_boundary_v2/` (`6` profiles/human decisions), `admitted/registry.json`, `ooutwire/truth_boundary_v2/` (`9` candidate specs/evaluation receipts), `ooutwire/` (`3`), `fixtures/` (`4`), `PROVENANCE.md`, `README.md`, `schema.json`.
  - `tests/architecture/test_clean_architecture_ast_boundaries.py` verifies `domain/` has zero outer/framework/foreign-context imports (except `domain/definitions_loader.py` -> `yaml`) and restricts `use_cases/` outer imports to 4 explicit `ALLOWED` entries.

---

### 3.7 `omega_engine_prompt_civilization/` (`157` files)

Sovereign Prompt Civilization package following Clean Architecture:

- **`ffi.py`**: `RustPromptCivilizationHost` + `RustPromptWorkbenchHost` (`RustSymbolGameHost` subclass) routing via OEOS `RustSymbolGameHost` to `omega_symbol_game` actions `prompt_civilization`, `prompt_rank`, `prompt_metabolism`, `learning_signals`, `pharmacy_detect`, and `prompt_workbench`.
- **`domain/` (`13` files)**:
  - `models.py`: 4-population demographic tier (`WILD -> CANDIDATE -> REVIEWED -> ADMITTED`, plus `CEMETERY`). `CivilizationState.promote_to_admitted` refuses unauthenticated token-shape admission (`EXTERNAL_REVIEW_NOT_AUTHENTICATED`), forcing controller-level `PromptCustodyLedgerV1`. Also defines `PromptGenomeV1` (content-addressed `genome_<sha256>`, `ProtectedSpanV1`, `CustodyTier`), `ExecutionOccurrenceV1`, `DomainPlacementV1` (`scope_covers` dot-boundary check), and Woland-parity `CemeteryHeadstoneV1`, `AntibodyEntryV1`, `GenealogyEntryV1`.
  - `lamarckian.py`: `CochainResidualV1` (`phi1`, `gamma2`, `xi` rational strings), `LamarckianMutationReceiptV1` (calls Rust `prompt_civilization` `"calculate_attenuation_weight"` for `w(alpha, d) = (1/2)^d`, `1 <= d <= 10`), `ReproducedFailureCaseV1`, `LineageCureReceiptV1` (`RELAPSED_BURIED` vs `CURED_ADOPTED`).
  - `society.py`: `AggregateFitnessVectorV1` (Pareto conservation via Rust `pareto_replaces`), `MigrationPolicyV1` (`is_migration_allowed` via Rust), `PromptFamilyRecordV1`, `PromptSocietyV1`, `PromptCivilizationV1` (`BUDGET_OVERDRAFT_REFUSED`).
  - `elenchus.py`: `SocraticElenchusBureau` delegating `PRIME_00`–`PRIME_09` checks (30,000-char windows with 500-char overlap) to Rust `interrogate`.
  - `intelligence_metabolism/models.py`: `MinedRecordV1`, `MiningFailureV1`, `ObstructionEpisodeV1`, `MotifRecordV1` (`AuthorityEffect: None`).
- **`use_cases/` (`23` files)**, **`controllers/` (`3` files)**, **`infrastructure/` (`16` files)**, **`frontend/` (`6` files)**:
  - `use_cases/lamarckian_loop.py`: `LamarckianLoopService` (protected-span byte-invariance check + `LamarckianMutationReceiptV1`), `LamarckianReceiptStore` (JSONL ledger), `spawn_antibody_constrained_child`, `load_active_lineage_antibodies`, `verify_lineage_cure` (screens parent & child via `omega_engine_pfp.workflows.families.caller_feedback`, burying relapsed children into `CemeteryHeadstoneV1` + taint). Note `extract_cochain_from_ast` binds `omega_engine_pfp.domain.ast_cochain`, runs `PROMPT_COCHAIN_COMPLEX_PROFILE.admit`, and raises `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`) because `gamma2`/`xi` are unmeasured.
  - `use_cases/immunity.py`: `TransitiveImmunityEngineV1` (up to 5 backward hops, `HORIZON_RESET_PROHIBITED`), `FixedPointLineageTaintEngineV1` (`OR` / `QUORUM`, `CAUSAL_WITNESS_REQUIRED`), `ProtectedSpanEvolutionV1` (rejects zero-width Unicode chars), and `resolve_civilization_immune_store` bridging PCIV + EIS (`oeeis:registry:v1`) + PFP (`BoundImmuneStoreV1`).
  - `use_cases/rank.py`: Thin `Fraction`/DTO adapter over Rust `prompt_rank` (`inverse`, `community`, `matrix`, `verify`, `solve`).
  - `controllers/prompt_civ_controller.py` & `controllers/workbench_controller.py`: Thin adapters over Rust `prompt_civilization` and `prompt_workbench` (`ops_catalogue`, `prepare`, `check`, `package`, `receipt`, `choose_family`, `apply_healthy`), with `PromptCivilizationController.promote_admitted` enforcing `PromptCustodyLedgerV1` + `scope` + prompt SHA-256 equality.
  - `infrastructure/intelligence_metabolism/native.py`: `NativeMetabolismKernel` invoking `prompt_metabolism` / `prompt_metabolism_file`.
- **`documentation/` (`47` files)**, **`profile/` (`2`)**, **`scripts/` (`1`)**, **`tests/` (`44`)**: 11 level docs (`level_00`..`level_10`), 3 curriculum modules (`400`, `410`, `420`) with prose + `.ipynb` notebooks (empty `.gitkeep` in `scripts/`/`videos/`), and 44 unit/integration/falsifier/metabolism tests.

---

### 3.8 Highlighted LLM Communication, Elicitation & Adaptation Mechanisms

| Mechanism | Primary Location(s) | How It Operates |
|---|---|---|
| **Staged 11-Stage PFP Pipeline & Seat Binding** | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py`, `omega_engine_pfp/infrastructure/yaml/stages/` | Separates model turns (`2` Begemot ideation, `3` Koroviev audit, `4` Begemot L2 extraction, `6` Margarita adversarial challenge, `11` evidence plan) from deterministic host stages (`1, 5, 7, 8, 9, 10`), enforcing `Stage10Response.authorized_by: Literal[None]`. |
| **WF1–WF5 Progressive Prompt & Grammar Constraining** | `omega_engine_pfp/workflows/wf0001/`..`wf0005/` | Moves from 1-shot P* (`wf0001`) to miner->screen->freeze->solver (`wf0003`–`wf0004`) to checked PFP grammar `packet.ebnf` + `DECODER_INSTRUCTION` + `const` schema pinning (`wf0005`). |
| **Compact Context Projection (1,300-char Budget)** | `omega_engine_pfp/projection.py` | Compresses inter-turn handoffs under `COMPACT_CHAR_BUDGET = 1300` while preserving `certified_scope`, `uncertified_obligations`, and `receipt_sha256`, refusing premature `final_answer_certified: True`. |
| **O(1) Content-Addressed Prompt-Shape Shelf** | `omega_engine_pfp/shelf.py` | Maps `(contract_id, regime_id, schema_digest)` to pre-screened normalizers/verifiers and enforces strict monomial/exponent/leading-coefficient wire geometry. |
| **5-Seam LLM Intervention & `T=0` Quotient Collapse** | `omega_engine_pfp/workflows/wf54_offline/controls.py`, `omega_engine_pfp/workflows/families/llm_mechanisms.py` | Evaluates sampling (`certificate_first` vs `majority_vote`), token-trie logit masking (`DecodeControlReceipt`), host-controlled scratchpad (`HostScratchSessionV1` + Treg stationary attractor breaker), EIS two-signal attention intervention (`TWO_SIGNAL_COLLAPSE` on `attention_probe`), and verified `(w1, l1)` receipt triples. |
| **Rule-Poisoned Exposure & Two-Phase Sealed Grading** | `omega_engine_pfp/workflows/wf53_offline/run_offline_matrix.py` | Calibrates PCIV skill genomes + lineage taint + trace quotients on public smoke checks only, freezes all deliveries (`freeze_digest`), and imports `sealed_evaluator/` only post-freeze. |
| **Matzinger Two-Signal Gating & `NormalizedMatcher`** | `omega_engine_epistemic_immune_system/domain/danger_gate.py`, `use_cases/two_signal_regulation.py` | Prevents false-positive lockdown on syntactic Signal 1 variations alone (`charpoly_wire` normalization) and blocks model-authored Signal 2 collapse (`TWO_SIGNAL_COLLAPSE`). |
| **Lamarckian Retro-Inheritance & Cemetery Gold** | `omega_engine_prompt_civilization/use_cases/lamarckian_loop.py`, `use_cases/immunity.py`, `domain/elenchus.py` | Feeds host-witnessed failures backward along causal lineage edges with exact `(1/2)^d` attenuation (`1 <= d <= 10`), protects immutable byte spans (`ProtectedSpanV1`), buries relapsed children (`CemeteryHeadstoneV1`) + propagates OR/QUORUM taint, and applies Socratic `PRIME_00`–`PRIME_09` interrogation via Rust. |

---

### 3.9 Side-by-Side Cross-Repo Evolution (`experiments/pfp` `d8260ceb` -> `anomalon` `ea049b0a`)

| Axis | `omega_codex` `experiments/pfp/` (`d8260ceb`) | `anomalon` (`ea049b0a`) | Evolution / Migration Disposition |
|---|---|---|---|
| **Core PFP Runtime** | [experiments/pfp/pfp/](../pfp/pfp/) (`pfp/` + `pfp_core/`) | `omega_engine_pfp/` (`domain/`, `use_cases/`, `controllers/`, `entrypoints/`, `workflows/families/`) | Merged `education/pfp` + `symbol_game` into Clean Architecture bounded contexts + CQRS `commands/`/`queries/` + `composition_root.py`. `pfp_core/` workflow families ported and tracked via `omega_engine_pfp/workflows/SOURCE.json`. |
| **Workflow Suite** | [experiments/pfp/workflows/](../pfp/workflows/) (`wf01`–`wf57`, `tasks/certified_challenges/` C011–C060, `library/`) | `omega_engine_pfp/workflows/` (`wf0001`–`wf0005`, `families/`, `wf52_offline`–`wf54_offline`) + `tests/demo_004/` (`6,004` files) | Full 57-workflow experimental corpus (`wf01`–`wf57`) and `pilots/anomalon_woland/` live in `experiments/pfp/`; `anomalon` retains automated `wf0001`–`wf0005`, layered `families/`, offline controls `wf52`–`wf54`, and relocated pilot consumers (`PILOT_CORPUS_RETIRED.md`). |
| **Epistemic Immune System (EIS)** | [experiments/pfp/eis/](../pfp/eis/) | `omega_engine_epistemic_immune_system/` (`289` files) + legacy copy in `omega_engine_pfp/domain/bounded_contexts/governance/immune/` | Sovereign EIS package in `anomalon` gained `infrastructure/native_domain.py` (OEOS delegation to `omega_epistemic_immune_system`), `use_cases/two_signal_regulation.py`, `use_cases/guard_activation.py`, `antiskills/admitted/truth_boundary_v2/`, and AST boundary tests (`test_clean_architecture_ast_boundaries.py`). |
| **Prompt Civilization (PCIV)** | [experiments/pfp/pciv/](../pfp/pciv/) | `omega_engine_prompt_civilization/` (`157` files) | `anomalon` added `ffi.py` (`RustPromptCivilizationHost` + `RustPromptWorkbenchHost`), `controllers/workbench_controller.py`, `intelligence_metabolism/` (`domain/`, `use_cases/`, `infrastructure/`, `frontend/`, `tests/`), `use_cases/immunity.py` (`resolve_civilization_immune_store`), and `verify_lineage_cure`. |
| **Native Rust Crates** | [experiments/pfp/code/rust/](../pfp/code/rust/) (`core_*`, `pfp_operads`, `pfp_immune`, `pfp_cli`) | `omega_engine/crates_rs/` (`omega_*`, `pfp_operads`, `pfp_immune`, `omega_symbol_game`, `omega_prompt_workbench`) | Renamed `core_*` -> `omega_*`; `omega_engine_pfp/convergence/verify.py` verifies byte/normalized parity on 202 `omega_quantum_physics` modules and 5 kernel crates (`pfp_operads`, `omega_operad_canon`, `omega_epistemic_immune_system`, `omega_prompt_civilization`, `pfp_immune`). |
| **Interactive Workbench & Lean** | [experiments/pfp/pfp_lab/](../pfp/pfp_lab/), [experiments/pfp/lean4/](../pfp/lean4/) | `omega_engine_pfp/entrypoints/web/`, `omega_engine_pfp/infrastructure/level_engine/v2/lean/` | `pfp_lab/` and full `lean4/` kernel (375 non-internal theorem constants) live in `experiments/pfp/`; `anomalon` carries `omega_prompt_workbench` Rust delegation and pinned Lean snapshots/sandbox adapter (`lake_sandbox_adapter.py`). |

---

## 4. Observed Smells, Duplication, Drift & Open Residuals

### 4.1 Architectural Drift, Legacy Copies & Open Residuals

1. **Duplicate Legacy EIS Copy Inside `omega_engine_pfp`:**
   - `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py` is an acknowledged legacy copy whose `TwoSignalDangerGate` puts HIGH/CRITICAL Signal 2 alone into `DEFENSIVE_LOCKDOWN` and omits `assert_signals_independent`, diverging from the sovereign `omega_engine_epistemic_immune_system/domain/danger_gate.py` (which enforces `DIAGNOSTIC_ONLY` for Signal 2 alone and raises `TWO_SIGNAL_COLLAPSE`). Meanwhile `omega_engine_pfp/domain/bounded_contexts/governance/immune/turn_loop_wiring.py` delegates to Rust `pfp_immune_turn_loop`.
2. **Legacy Non-Parent-Verified Default in `gate.py`:**
   - `omega_engine_pfp/gate.py` (`CandidateEvaluationGateV1.__init__`) defaults `require_parent_verification: bool = False`, explicitly leaving a legacy path where callers can record `ACCEPTED` without a parent-side `VerificationRecord`.
3. **Unresolved Name Collisions & Incomplete Rust Migration:**
   - `omega_engine_pfp/type_register/README.md` records **106** model/enum modules with **12** unresolved public-name collisions (`CandidateId`, `ReceiptId`, `DomainError`, `ModesManifest`, etc.).
   - `omega_engine_pfp/migration_manifest.json` (`migration_complete: false`) lists **7** unmigrated subsystems; `omega_engine_pfp/documentation/oepfp_v1_1_rc_specification.md` (Section 15) records AC05 as `PROPOSED`. Note stale documentation drift at `oepfp_v1_1_rc_specification.md:497`: that 2026-10-16 spec claims `finite_dpo.py` has no native Rust ACSet DPO owner, whereas `omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/finite_dpo.py` (lines 7–23) already delegates graph checks, digests, and rewrite steps to Rust `ACTION = "finite_dpo_evaluate"` (`omega_solvers::cert_normal_forms::finite_dpo`, dispatched in `omega_engine/crates_rs/omega_symbol_game/src/invoke/normal_forms.rs`).
4. **Known Float Exactness Debt in EIS (`oeeis_residual_obligations.md`):**
   - `DetectorRule.affinity_score` in `omega_engine_epistemic_immune_system/domain/value_objects.py` and the `stimulate` path in `omega_epistemic_immune_system` remain float/`f64`, while `exact_boost` refuses floats.
5. **Remaining Clean-Architecture Allowlist Exceptions in EIS:**
   - `omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py` shows the earlier 14 domain-to-outer-layer violations (cited in `oepfp_v1_1_rc_specification.md`) are gone, but still permits `use_cases/demos/antimorphism_farm/run.py` -> `omega_engine_pfp.infrastructure.demos.canonical` and 3 use-case imports of `infrastructure.native_domain`.
6. **Research-Only & Relocated Refusal Seams:**
   - `omega_engine_pfp/infrastructure/level_engine/runner.py` returns `RESEARCH_FIXTURE_REPLAY`; `omega_engine_pfp/use_cases/verify_contracts.py` returns `HOST_VERIFIER_UNAVAILABLE`; retired pilot paths return `PILOT_CORPUS_RELOCATED` / `PILOT_SEED_CORPUS_UNAVAILABLE`; `omega_engine_prompt_civilization/use_cases/lamarckian_loop.py` (`extract_cochain_from_ast`) raises `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`).
7. **Dual `level_engine` Copies (`v1/` vs top-level `payload/`, `adapters/`, `outward/`):**
   - `omega_engine_pfp/infrastructure/level_engine/payload/` (`327` code files / `651` total) and `omega_engine_pfp/infrastructure/level_engine/v1/payload/` (`327` code files / `703` total) mirror payload families across active runtime and `v1/` historical custody, alongside `v2/` (`1,038` files).

### 4.2 Local `anomalon` WIP Diffs (`[LOCAL_WIP]` vs `[MAIN_ea049b0a]`)

The local `anomalon` checkout (`ac437050` `#1777`, 11 commits behind `[MAIN_ea049b0a]`) contains **10 tracked modified files** and **1 untracked file** in `omega_engine_pfp/` (zero WIP edits in `omega_engine_epistemic_immune_system/` or `omega_engine_prompt_civilization/`). All 11 items implement security and custody hardening; two of them (`relational_prompt_representation.py` and `lean_bridge.py`) have direct merge conflicts with hardening PRs that already landed on `[MAIN_ea049b0a]`:

| Tag | File Path | Observed Change, Security Effect & `[MAIN_ea049b0a]` Conflict Status |
|---|---|---|
| `[LOCAL_WIP]` (conflict with `[MAIN_ea049b0a]`) | `omega_engine_pfp/domain/bounded_contexts/symbol_game/prompt_representations/relational_prompt_representation.py` | Adds `_sql_identifier` regex check (`SQL_IDENTIFIER_REFUSED`), `table_name` Field pattern, and `_SLOT` / `_ROLES` validation (`SQL_SPAN_REFUSED`) before formatting SQL `INSERT` statements. **Direct merge conflict:** `[MAIN_ea049b0a]` (`#1782`) already added `re.match(r"^[a-zA-Z0-9_]+$", str(table_name))` (`ValueError("Invalid input")`) inside `to_sql_insert`. |
| `[LOCAL_WIP]` (conflict with `[MAIN_ea049b0a]`) | `omega_engine_pfp/domain/bounded_contexts/verification/lean_bridge.py` | Adds `"run_tac"`, `"run_elab"`, and `"run_meta"` to `LeanVerificationRequest.forbidden_set`. **Direct merge conflict:** `[MAIN_ea049b0a]` (`#1778`) already added `"run_elab"`, `"run_meta"`, `"run_tac"` at lines 104–106 in a different order. |
| `[LOCAL_WIP]` | `omega_engine_pfp/infrastructure/adapters/lake_sandbox_adapter.py` | Adds `_ELABORATION_EXECUTION_SURFACES` (`run_tac`, `run_elab`, `run_meta`) and `_refuse_elaboration_surfaces` to refuse tactic/metaprogram execution (`FORBIDDEN_CONSTRUCT_DETECTED`) before invoking `lake`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/tests/lean_bridge/test_lake_sandbox_adapter.py` | Adds parametrized `test_elaboration_surface_is_refused_before_lean_starts` and `test_elab_rules_still_starts_lake_when_forbidden_set_is_only_sorry`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/domain/shared_kernel/yaml_strict.py` | Replaces `yaml.load` / `yaml.load_all` with explicit `StrictYamlLoader(stream)` + `try/finally: loader.dispose()`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/infrastructure/adapters/finite_gauge/input_yaml.py` | Replaces `yaml.load` with explicit `StrictFiniteGaugeLoader(source)` + `try/finally: loader.dispose()`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/entrypoints/cli/challenge_commands.py` | Adds `canonical_hidden_case_manifest`, recomputes `_commitment_hash`, and verifies `judge_packet` fields and revealed hidden-case SHA-256 against `commitment["manifest_sha256"]` in `cmd_challenge_score`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/tests/test_challenge_cli.py` | Updates `challenge_workspace` canonical manifest bytes + `judge_packet` commitment fields; adds `test_score_rejects_hidden_cases_that_differ_from_the_commitment`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/infrastructure/reach/targets.py` | Strips `_REMOVED_EXECUTION_BUILTINS` (`open`, `exec`, `eval`, `compile`, `input`, `breakpoint`, `help`, `exit`, `quit`, `SystemExit`, `BaseException`, etc.) from `load_checker` module `__builtins__`. |
| `[LOCAL_WIP]` (untracked) | `omega_engine_pfp/tests/level_engine/test_pinned_checker_execution.py` | New 3-test file verifying benign pinned checker loads, `open(...)` raises `NameError`, and `import os` raises `CheckerLoadError`. |
| `[LOCAL_WIP]` | `omega_engine_pfp/workflows/wf53_offline/sealed_evaluator/t2_sealed.py` | Replaces `%` SQL formatting in `r_status` and `r_search` with `_SEARCH_COLUMNS` allowlist (`customer`, `amount_cents`, `created_at`) and parameterized queries. |

---

## 5. Explicit File & Subsystem Inventory Tables

### 5.1 `omega_engine_pfp/` Complete Inventory (`11,557` Total Files = `2,812` Manifest + `8,745` Payload/Test/Versioned Assets)

#### 5.1.1 `omega_engine_pfp_core.txt` (`1,829` Files)

| Path / Directory / Prefix Range | File Count | Layer / Role | Key Exports / Invariants / Notes |
|---|---|---|---|
| `omega_engine_pfp/__init__.py` | 1 | Root Boundary | Package exports |
| `omega_engine_pfp/__main__.py` | 1 | Root Boundary | Module CLI runner |
| `omega_engine_pfp/CLEAN_ARCHITECTURE_AUDIT.md` | 1 | Root Documentation | Exhaustive DDD/Clean Arch audit (`AuthorityEffect: None`) |
| `omega_engine_pfp/CONTEXT.md` | 1 | Root Documentation | Internal engineering glossary (`Symbol Game`, `Strict Descent`, `Result`) |
| `omega_engine_pfp/README.md` | 1 | Root Documentation | Doors 1 & 2, runtime ownership table, v1.1RC summary |
| `omega_engine_pfp/PILOT_CORPUS_RETIRED.md` | 1 | Root Custody | Decision record for pilot corpus relocation (`PILOT_CORPUS_RELOCATED`) |
| `omega_engine_pfp/RETIRED_TESTS.json` | 1 | Root Custody | Machine-readable disposition of retired tests (`omega.retired-tests.v1`) |
| `omega_engine_pfp/ffi.py` | 1 | Root / Infra Seam | `RustSymbolGameHost`, `find_omega_symbol_game_binary` via OEOS |
| `omega_engine_pfp/functional_boundary.py` | 1 | Root Boundary | `RUST_FUNCTIONAL_REQUIRED`, `require_rust_functional` |
| `omega_engine_pfp/gate.py` | 1 | Root Boundary | `CandidateEvaluationGateV1`, `STAGE_REENTRY_REFUSED`, Merkle closure |
| `omega_engine_pfp/migration_manifest.json` | 1 | Root Custody | `omega.symbol-game.migration-manifest.v2` (`migration_complete: false`) |
| `omega_engine_pfp/parent_verification.py` | 1 | Root Boundary | `OutputComparisonVerifier`, `VerificationRecord` |
| `omega_engine_pfp/projection.py` | 1 | Root Boundary | `CompactContextV1`, `project_compact` (`COMPACT_CHAR_BUDGET = 1300`) |
| `omega_engine_pfp/shelf.py` | 1 | Root Boundary | `PromptShapeShelf`, `ShapeSignature`, closed polynomial validators |
| `omega_engine_pfp/controllers/` (`__init__.py`, `code_change_controller.py`, `pfp_controller.py`, `prompt_controller.py`, `symbol_game_controller.py`, `symbol_game_engine.py`, `turn_controller.py`, `turn_driver_controller.py`) | 8 | Presentation | Pure DI controllers orchestrated via `entrypoints/composition_root.py` |
| `omega_engine_pfp/convergence/` (`__init__.py`, `__main__.py`, `convergence_manifest.json`, `verify.py`, `tests/__init__.py`, `tests/test_convergence.py`) | 6 | Cross-Repo Custody | Cross-repo parity verifier (`PFP` `bf3fbf73`, `anomalon`, `TFQM` `e45ed2e1`) |
| `omega_engine_pfp/documentation/` (incl. `oepfp_v1_1_rc_specification.md`, `oepfp_v1_1_rc_evidence/`, `rust_migration/`, `detector_adequacy/`, `adversary/`, `pfp_consolidation_plan.md`, `pfp_migration_and_integration_plan.md`, `pfp_epic_closeout.md`, `qddc_*.md/json`, etc.) | 49 | Documentation | Architecture specs, v1.1RC evidence bundles, PREREG-DA-001 locks, Rust migration map |
| `omega_engine_pfp/documentation_integrity/` (`__init__.py`, `application.py`, `archive_lock_validation.py`, `cli.py`, `configuration.py`, `content_validation.py`, `domain_constants.yaml`, `domain.py`, `drift_validation.py`, `education_lock_validation.py`, `frontmatter_validation.py`, `git_adapter.py`, `inventory.py`, `ledger_validation.py`, `markdown_validation.py`, `runtime.py`, `source_classification.py`, `source_discovery.py`) | 18 | Governance Tooling | Automated doc, frontmatter, archive-lock, and ledger validator |
| `omega_engine_pfp/domain/` (incl. `aggregates/` [23], `bounded_contexts/governance/` [38], `bounded_contexts/mathematics/` [63], `bounded_contexts/symbol_game/` [43], `bounded_contexts/verification/` [29], `bounded_contexts/__init__.py` [1], `entities/` [21], `errors/` [3], `events/` [2], `ports/` [30], `prompts/` [1], `services/` [12], `shared_kernel/` [67], `specifications/` [3], root `domain/*.py` & `admission.yaml` [19]) | 371 | Domain Core | Pure inward DDD entities, VOs, aggregates, events, ports, bounded contexts |
| `omega_engine_pfp/entrypoints/` (root [5], `api/` [4], `cli/` [20], `web/` [5], plus `composition_root.py` counted in root 5) | 35 | Presentation | `pfp`, `symbol-game`, `level-engine` CLIs, FastAPI/web workbench, DI root |
| `omega_engine_pfp/experiments/p1_rewrite_ab/` (`README.md`, `build_tasks.py`, `grade.py`, `h1.py`, `hodge.py`, `hodge_v2.py`, `run.py`, `tasks.jsonl`, `tasks_h1.jsonl`, `tasks_hodge_v2.jsonl`, `tasks_tier_s.jsonl`, `test_h1.py`, `test_p1.py`, `tier_s.py`) | 14 | Research Experiments | P1 Hodge/Tier-S rewrite A/B task generator and offline grader |
| `omega_engine_pfp/fixtures/` (root [4], `benchmarks/` [1], `empirical/` [6], `finite_qm_workflow/` [6], `operad_specification/` [8]) | 25 | Fixtures | Benchmarks, empirical pricing/injection JSONs, v1.1RC reference fixtures |
| `omega_engine_pfp/packet_schemas/` (`__init__.py`, `README.md`, `kill_condition_refusal_map_v1.json`, `candidate_artifact_v1.schema.json`, `coboundary_score_v1.schema.json`, `code_change_proposal_v1.schema.json`, `elimination_receipt_v1.schema.json`, `evaluation_receipt_v1.schema.json`, `llm_turn_v1.schema.json`, `packet_envelope_v2.schema.json`, `prompt_artifact_v1.schema.json`, `rust_prime_host_description_v1.schema.json`, `rust_prime_host_outcome_v1.schema.json`, `rust_prime_host_request_v1.schema.json`) | 14 | Wire Schemas | Content-addressed packet/receipt schemas + 17 kill-condition refusal mappings |
| `omega_engine_pfp/regimes/` (`regime_manifest.json`, `regime_branch_o_observational.v1.txt`, `regime_branch_q_opaque_normalizer.v1.txt`, `regime_branch_u_undecidable.v1.txt`, `regime_fence_only.v1.txt`) | 5 | Policies | Pinned SHA-256 text regimes |
| `omega_engine_pfp/scripts/` (`README.md`, `check_pfp_grammar.py`, `check_v1_1_rc_references.py`, `docs_integrity.py`, `verify_v1_1_rc_specification.py`) | 5 | Tooling | Grammar, v1.1RC reference/custody, and doc integrity scripts |
| `omega_engine_pfp/type_register/` (`README.md`, `type_register.yaml`) | 2 | Type Census | 106 model/enum modules, 12 unresolved public-name collisions |
| `omega_engine_pfp/use_cases/` (root [33], `commands/` [3], `detector_adequacy/` [8], `problem_builders/` [4], `queries/` [3]) | 51 | Application | CQRS commands/queries, prompt/proposal/stage/mode/scoring/adequacy use cases |
| `omega_engine_pfp/workflows/` (root [12], `families/` [56], `tests/` [6], `wf0001/` [10], `wf0002/` [15], `wf0003/` [16], `wf0004/` [8], `wf0005/` [11], `wf52_offline/` [8], `wf53_offline/` [31], `wf54_offline/` [4]) | 175 | Workflows | `SOURCE.json`, `wf0001`–`wf0005`, `families/` (`HostedFamily`), `wf52`–`wf54` |
| `omega_engine_pfp/infrastructure/adapters/mssn_research/` (`__init__.py`, `bqnf_zero.py`, `catalog.json`, `genesis_crosswalk.md`, `loader.py`, `meron_witness.py`, `pins.py`, `registry.json`, `sign_switching.py`, `contracts/` [5], `checkers/` [3 non-numbered + `stage_000.py`..`stage_100.py` = 104], `fixtures/` [35 non-numbered + `mss-000.json`..`mss-100.json` = 136]) | 254 | Infrastructure | MSS-N 101-row checker/fixture corpus (`stage_000`..`100`, `mss-000`..`100`) |
| `omega_engine_pfp/infrastructure/reach/` (root code/docs [15], `data/` non-receipt [9], `data/v1/receipts/19L57G1/` [22] & `data/v1/receipts/19L57G1+harness/` [86] = 108) | 132 | Infrastructure | Pinned checker loader (`targets.py`), `reach-receipt/1` verifier, 108 receipt records |
| `omega_engine_pfp/infrastructure/` (all other non-`mssn_research`, non-`reach`, non-`level_engine` files: root [41], `adapters/` [48], `catalogs/` [1], `composition/` [2], `demos/` [5], `deployment/` [1], `events/` [2], `fixtures/` [1], `persistence/` [8], `pilot_runners/` [18], `quantum/` [2], `sandbox/` [1], `seat_transport/` [5], `serialization/` [5], `taxonomy/` [11], `teaching/` [4], `trace/` [7], `yaml/` [166], `yaml_loading.py` [1], `architecture_baseline.json` [1], `__init__.py` [1] -> exact total **333**) | 333 | Infrastructure | Rust FFI adapters, `lake_sandbox_adapter.py`, `yaml/`, `pilot_runners/`, `trace/`, `persistence/` |
| `omega_engine_pfp/tests/` (excluding `demo_004/`: root test/support files [213], `adversarial_tier5/` [2], `cochain/` [3], `e2e/` [6], `evaluators/` [1], `finite_gauge/` [2], `finite_qm_workflow/` [4], `fixtures/` [7], `immune/` [5], `integration/` [2], `judge_audit/` [2], `lean_bridge/` [1], `level_engine/` [24], `mssn_contracts/` [16], `mutation/` [2], `protocol/` [3], `security/` [2], `sn/` [2], `types/` [13], `unit/` [7], `workflows/` [1]) | 318 | Tests (Core) | Unit, integration, adversarial, custody, parity, and retired-test disposition controls |
| **Subtotal (`omega_engine_pfp_core.txt`)** | **1,829** | | |

#### 5.1.2 `omega_engine_pfp_level_engine_code.txt` (`983` Files) & Remaining `9,728` Total Files (`11,557` Grand Total)

| Path / Directory / Prefix Range | Manifest Code Count | Total Disk Count | Layer / Role | Notes |
|---|---|---|---|---|
| `omega_engine_pfp/infrastructure/level_engine/` root (`__init__.py`, `context.py`, `finite_consumer.py`, `resolver.py`, `runner.py`, `vendor_loading.py`) | 6 | 6 | Level Engine Core | `LevelEngineContext`, `ResearchLevelEngineRunner` (`RESEARCH_FIXTURE_REPLAY`) |
| `omega_engine_pfp/infrastructure/level_engine/adapters/` (`__init__.py` + `L000`–`L100`, `T*` series) | 109 | 109 | Level Engine Adapters | Typed adapters translating engine fixtures to target schemas |
| `omega_engine_pfp/infrastructure/level_engine/host/` (`__init__.py`, `context.py`, `native_adapter.py`, `research_engine/`, etc.) | 48 | 48 | Level Engine Host | Host execution/canonical JSON/error/level runner |
| `omega_engine_pfp/infrastructure/level_engine/outward/` (`__init__.py`, `bundles.py`, `pins.py`, `reach.py`, `validation.py`) | 5 | 5 | Level Engine Outward | `reach-receipt/1` stub/complete/preflight emitter |
| `omega_engine_pfp/infrastructure/level_engine/lifts/` | 0 | 3 | Level Engine Lifts | Lift specifications |
| `omega_engine_pfp/infrastructure/level_engine/payload/` (100+ level payload subdirs) | 327 | 651 | Level Engine Payloads | `327` Python/RESTATEMENT code/doc files in manifest + `324` JSON/data assets |
| `omega_engine_pfp/infrastructure/level_engine/v1/` (`bindings/` [108 code / 762 total], `bundles/` [0 / 319], `engine/` [0 / 5], `lean/` [0 / 2], `lifts/` [0 / 3], `outward/` [5 / 5], `payload/` [327 / 703], `predictions/` [18 / 27], `tests/` [15 / 15], `tools/` [10 / 10], root docs/scripts [5 / 5]) | 488 | 1,864 | Level Engine v1 Custody | Historical v1 pinned evidence, bindings, bundles, and bootstrap tools |
| `omega_engine_pfp/infrastructure/level_engine/v2/` (`bindings/` [652], `bundles/` [319], `lean/` [63], `validation/` [3], root [1]) | 0 | 1,038 | Level Engine v2 Custody | Packaged v2 generated bindings/bundles/Lean snapshots (`level-engine.lean-read-resources.v2`) |
| `omega_engine_pfp/tests/demo_004/` (`a_mechanism/` [59], `b_cohomology/` [1,436], `c_quantum/` [1,395], `d_physics_mtheory/` [1,288], `e_formal_math/` [1,263], `f_program_synthesis/` [544], `finite_qm_derivation_pfp/` [14], `harness_tests/` [2], root [3]) | 0 | 6,004 | Curriculum Verification Corpus | Relocated `demo_004` curriculum verification fixtures, challenges, and tests |
| **Grand Total (`omega_engine_pfp/`)** | **2,812** | **11,557** | | `1,829 + 983 = 2,812` manifest files; `11,557` total disk files |

---

### 5.2 `omega_engine_epistemic_immune_system/` Complete Inventory (`289` Files)

| Path / Directory / Prefix Range | File Count | Layer / Role | Key Exports / Invariants / Notes |
|---|---|---|---|
| `omega_engine_epistemic_immune_system/__init__.py` | 1 | Root | Package init |
| `omega_engine_epistemic_immune_system/controllers/__init__.py` | 1 | Presentation | Controller package init |
| `omega_engine_epistemic_immune_system/entrypoints/` (`__init__.py`, `demo_4e_cogsci_autopoiesis.py`) | 2 | Presentation / DI | Composition entrypoint for 4E cogsci autopoiesis demo |
| `omega_engine_epistemic_immune_system/frontend/` (`__init__.py`, `cli/__init__.py`) | 2 | Presentation | CLI package init |
| `omega_engine_epistemic_immune_system/documentation/` (`.gitkeep`, `authenticated_custody.md`, `oeeis_residual_obligations.md`) | 3 | Documentation | Ed25519 custody docs; retired epic residual obligations & `affinity_score` float debt |
| `omega_engine_epistemic_immune_system/domain/` (`__init__.py`, `allostery.py`, `anergy.py`, `canonical.py`, `clonal_selection.py`, `danger_gate.py`, `danger_signals.py`, `definitions_loader.py`, `external_admission.py`, `failure_classes.py`, `guard_activation.py`, `homology_telemetry.py`, `host_checks.py`, `host_health.py`, `normalize.py`, `pharmacy_catalog.py`, `pharmacy_models.py`, `pharmacy_search.py`, `pharmacy_seeder.py`, `pharmacy_templates.py`, `ports.py`, `provisional_promotion.py`, `retired_antibodies.py`, `safe_pattern.py`, `thymus.py`, `treg.py`, `value_objects.py`) | 27 | Domain Core | Strict Matzinger two-signal gate, `TWO_SIGNAL_COLLAPSE`, `EPIC-OE-PHARMACY-001`, 4-conjunct activation, Hill allostery, Treg |
| `omega_engine_epistemic_immune_system/use_cases/` (root [11]: `__init__.py`, `admitted_antibody_query.py`, `antibody_admission.py`, `guard_activation.py`, `mssn_immune.py`, `pharmacy_search.py`, `provisional_promotion.py`, `regulate_guard.py`, `research_memory.py`, `transferable_guard_library.py`, `two_signal_regulation.py`; `demos/` [7]: `__init__.py`, `antimorphism_farm/{__init__,contract,run}.py`, `demo_4e_cogsci_autopoiesis/{__init__,policy,run_packaged_immune}.py`) | 18 | Application | `activate_learned_guard`, `ThymusSelfPanelBuilder`, `NormalizedMatcher`, `TwoSignalRegulatorV1`, `QMInvariantAntibodySuiteV1` |
| `omega_engine_epistemic_immune_system/infrastructure/` (`__init__.py`, `adapters/__init__.py`, `authenticated_custody.py`, `definitions_store.py`, `immune_bench.py`, `immune_demo_screens.py`, `mssn_classifier.py`, `mssn_domains.py`, `mssn_pharmacy.py`, `mssn_ports.py`, `native_domain.py`, `native_pharmacy.py`, `pharmacy_writer.py`, `wdp_transferable_guard_adapter.py`) | 14 | Infrastructure | `NativeAllostericConsensusGate`, `NativeClonalSelectionEngine`, `NativeExternalAdmissionPolicy`, `NativeGuardActivationPolicy`, `NativeProvisionalPromotionPolicy`, Ed25519 custody |
| `omega_engine_epistemic_immune_system/antibodies/` (`ab_*.json` [58], `anti_*.yaml` [37], `specs/anti_*.yaml` [15], `definitions/` [7], `admissions/` [2], `candidates/` [2], `antibodies_log.md` [1], `pharmacy_catalog.json` [1]) | 123 | Antibody Catalog | Candidate/admitted antibody definitions, specs, pharmacy catalog, pilot035 admission artifacts |
| `omega_engine_epistemic_immune_system/antiskills/` (`admitted/` [7], `fixtures/` [4], `ooutwire/` [12], `PROVENANCE.md`, `README.md`, `schema.json`) | 26 | Anti-Skill Registry | `truth_boundary_v2` admitted profiles/human decisions & candidate fixture banks |
| `omega_engine_epistemic_immune_system/receipts/` (`authenticated_custody_20261012/` [3], `epic_boundary_repair_20261012/` [3], `oeeis_epic_closeout_20261027/` [2]) | 8 | Evidence Receipts | QA, validation, and mutation closeout receipts |
| `omega_engine_epistemic_immune_system/tests/` (`architecture/` [2], `demos/` [3], `integration/` [4], `unit/` [45], root generators/support [10]) | 64 | Tests | AST Clean Arch boundary gate, Rust fixture generators, native parity & adversarial tests |
| **Total (`omega_engine_epistemic_immune_system/`)** | **289** | | |

---

### 5.3 `omega_engine_prompt_civilization/` Complete Inventory (`157` Files)

| Path / Directory | File Count | Layer / Role | Key Exports / Invariants / Notes |
|---|---|---|---|
| `omega_engine_prompt_civilization/__init__.py` | 1 | Root | Package init |
| `omega_engine_prompt_civilization/ffi.py` | 1 | Root / Infra Seam | `RustPromptCivilizationHost`, `RustPromptWorkbenchHost`, `RustSymbolGameHost` via OEOS |
| `omega_engine_prompt_civilization/controllers/` (`__init__.py`, `prompt_civ_controller.py`, `workbench_controller.py`) | 3 | Presentation | `PromptCivilizationController` (`PromptCustodyLedgerV1` custody gate), `PromptWorkbenchController` |
| `omega_engine_prompt_civilization/documentation/` (`README.md`, `levels/` [12: `README.md` + `level_00`..`level_10`], `curriculum/` [34: `README.md`, `scripts/.gitkeep`, `videos/.gitkeep`, `400_*`, `410_*`, `420_*`]) | 47 | Documentation | Levels 00–10 + curriculum modules 400/410/420 (prose + `.ipynb` notebooks) |
| `omega_engine_prompt_civilization/domain/` (root [8]: `__init__.py`, `canonical.py`, `causal_witness.py`, `elenchus.py`, `lamarckian.py`, `models.py`, `ports.py`, `society.py`; `intelligence_metabolism/` [3]: `__init__.py`, `models.py`, `ports.py`; `prompt_ecology/` [2]: `__init__.py`, `protocols.py`) | 13 | Domain Core | `PopulationTier`, `PromptGenomeV1`, `ProtectedSpanV1`, `CemeteryHeadstoneV1`, `LamarckianMutationReceiptV1`, `LineageCureReceiptV1`, `AggregateFitnessVectorV1`, `SocraticElenchusBureau`, metabolism models |
| `omega_engine_prompt_civilization/frontend/` (`__init__.py`, `cli/__init__.py`, `cli/metabolism_cli.py`, `cli/prompt_civ_cli.py`, `presenters/__init__.py`, `presenters/metabolism_presenter.py`) | 6 | Presentation | CLI and metabolism presenter |
| `omega_engine_prompt_civilization/infrastructure/` (root [8]: `__init__.py`, `cas.py`, `event_log.py`, `genealogy_adapter.py`, `matching.py`, `persistence.py`, `verified_projection.py`, `adapters/__init__.py`; `intelligence_metabolism/` [4]: `__init__.py`, `miner.py`, `native.py`, `sources.py`; `probes/` [2]: `__init__.py`, `adversarial_session_probe.py`; `prompt_ecology/` [2]: `__init__.py`, `telemetry.py`) | 16 | Infrastructure | CAS, JSONL event log, `NativeMetabolismKernel`, genealogy adapter, adversarial session probe |
| `omega_engine_prompt_civilization/profile/` (`__init__.py`, `cochain_profile.py`) | 2 | Profile | `PROMPT_COCHAIN_COMPLEX_PROFILE`, `ComplexConditionFailed` |
| `omega_engine_prompt_civilization/scripts/run_evolutionary_stress_live.py` | 1 | Scripts | Evolutionary stress runner script |
| `omega_engine_prompt_civilization/use_cases/` (root [17]: `__init__.py`, `ablation.py`, `backfill.py`, `custody.py`, `e2e.py`, `fitness.py`, `forge.py`, `genealogy.py`, `immunity.py`, `integration.py`, `lamarckian_loop.py`, `operator_custody.py`, `rank.py`, `research_mutation.py`, `research_selection.py`, `transitive_immunity.py`, `view_engine.py`; `intelligence_metabolism/` [4]: `__init__.py`, `digest.py`, `episode.py`, `motifs.py`; `prompt_ecology/` [2]: `__init__.py`, `ingest.py`) | 23 | Application | `LamarckianLoopService`, `verify_lineage_cure`, `resolve_civilization_immune_store`, `TransitiveImmunityEngineV1`, `FixedPointLineageTaintEngineV1`, `AncestralRankCalculatorV1`, `ExactRowReductionSolverV1` |
| `omega_engine_prompt_civilization/tests/` (root [2]: `__init__.py`, `lineage_witness_fixtures.py`; `falsifiers/` [8]; `integration/` [3]; `intelligence_metabolism/` [3]; `unit/` [28]) | 44 | Tests | Unit, integration, falsifier, and metabolism tests |
| **Total (`omega_engine_prompt_civilization/`)** | **157** | | |
