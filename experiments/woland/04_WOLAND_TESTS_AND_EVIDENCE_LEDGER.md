# 04 — `omega_engine_woland/tests`: Test Suites, Fixtures, Rust Parity Bridges & Evidence Ledger

**AuthorityEffect:** None.  
**Reviewed Baseline:** `[MAIN_ea049b0a]` (`anomalon` `main` @ `ea049b0a`). In `[LOCAL_WIP]` (`ac437050` + dirty tree), **0** files under `omega_engine_woland/tests/` are modified (`2` non-test M2 files differ and are tracked in `experiments/woland/03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md`).  
**Scope Covered:** All **380** files under `omega_engine_woland/tests/` totaling **2,489** `test_*` functions across 13 logical directories/groups (`(root)`, `domain/`, `fixtures/`, `geometry/`, `intelligence_mining/`, `ion_filter/`, `mub6/`, `native_boundary/`, `providers/`, `research/`, `researcher/`, `spine/`, `swarm/`), plus M2 evidence/custody cross-links (`evidence/provider_review_repair_20261010/`, `experiments/kcsa_binding_v1/`, `tests/PILOTS_RELOCATED.md`).

---

## 2. Test Estate Topology & Sovereign Verification Seams

The `omega_engine_woland/tests/` hierarchy reflects the architecture's separation between **offline Python contract/boundary tests**, **live-host / Rust FFI parity tests**, **fixture & prompt-pack custody**, and **mutation/adversarial falsifiers**:

| Directory / Group | Files | `test_*` Functions | Primary Verification Seam |
|---|---:|---:|---|
| `(root)` `test_*.py` | 177 | 1,449 | Teamwork coordinator, DDC repair, PFP workflows, adversarial challengers, Clean Arch AST, gates |
| `(root)` `generate_rust_*.py` & helpers | 14 | 0 | Deterministic JSON/fixture vector generators freezing Python oracle inputs for Rust parity + `PILOTS_RELOCATED.md` |
| `domain/` | 2 | 27 | `qa_evidence` falsifiers + role-scoped LGGR repair directives |
| `fixtures/` (incl. `research_pack_v1/`) | 40 | 0 | `WF_RESEARCH_PFP` 8-stage prompt pack (`p_research_01`..`08`, `p_star_research`, `stages/`, `contracts/`), legacy wire, compact v003 |
| `geometry/` | 6 | 23 | UNS/UTS graph reporting, Pilot035 continuation replay, retained-history byte limits |
| `intelligence_mining/` | 1 | 14 | Deterministic post-replay proposal harvesting (`intelligence_miner.py`) |
| `ion_filter/` | 1 | 16 | KcsA `1K4C`/`1K4D` geometry extraction, OpenMM/Drude charge checks, Rust grid/search kernel |
| `mub6/` | 8 | 0 | MUB(6) torus cover & Conjecture 2 prompts, YAML proposals, `mub6_cover_gate_runner.py` (`omega_mub` Cargo test) |
| `native_boundary/` | 2 | 24 | Malformed native envelope typed refusals + literal `support_port` boundary checks |
| `providers/` | 34 | 231 | OpenRouter call-site source scan, `BudgetLedger`, HTTP error-body custody, Anthropic/OpenRouter bounded transports |
| `research/` | 59 | 460 | OEARS host `s1`–`s8` + `scale_001`–`007`, Harness Evolution (`checker_adapter`, `harness_*`), ingress & PFP boundary |
| `researcher/` | 3 | 21 | `WF_RESEARCH_PFP` crash-boundary recovery (`os._exit`), executor retirement, reply validation |
| `spine/` | 19 | 121 | Swarm specialization gate, Black Rod halt gap, OEEIS candidate custody, retired module path absence |
| `swarm/` | 14 | 103 | PFP loopback wire (`W03`), W01 triangle & seat-cover host/certificate suites, Git-pin inventory |
| **Total** | **380** | **2,489** | **Inventory of test definitions and fixtures, including host/native checks with pinned doubles, loopback transports, or compiled Rust** |

**Shared Test Patterns:**
- Most boundary tests inject `DefaultNativeOperationPort` / `RustSymbolGameHost` (`omega_symbol_game`) or deterministic `OearsLlmGateway.builtin()` / loopback HTTP fixtures (`http.exchange` monkeypatch) rather than mocking internal domain methods.
- Several suites (`test_domain_research_disk_io_ast.py`, `test_domain_no_file_io.py`, `test_architecture_fitness.py`, `test_single_openrouter_call_site.py`, `test_swarm_specialization_gate.py`, `test_no_retired_module_paths.py`, `test_legacy_rip_manifest_absence_gate.py`) act as **executable structural gates** over the source tree.

---

## 3. Suite-by-Suite Deep Notes

### 3.1 Root Suite (`177` `test_*.py` / `1,449` tests + `14` Generator & Support Files)
- **Teamwork Coordinator, Adaptive Retinue & DDC Custody:** `test_teamwork.py`, `test_teamwork_v3.py`, `test_teamwork_verdict.py` (host checker alone decides verdict), `test_teamwork_adaptive_retinue.py`, `test_teamwork_f0_falsifiers.py`, `test_teamwork_schedule.py`, `test_teamwork_continuation.py`, `test_teamwork_run_custody.py`, `test_teamwork_cleanup.py`, `test_teamwork_ddc_host.py`, `test_teamwork_ide_gate.py`, `test_teamwork_openrouter.py`, `test_teamwork_anthropic.py`, `test_teamwork_checked_reuse*.py`, `test_teamwork_retinue_adversarial.py`, `test_teamwork_typed_findings.py`, `test_teamwork_gate_scope.py`, `test_teamwork_compact_v2.py` (offline replay of `compact_v003_long_ddc.json`).
- **Adversarial & Mutation Challengers:** `test_adversarial_m1_1_challenger.py`, `test_adversarial_m1_challenger.py`, `test_adversarial_m1_it2_1_challenger.py`, `test_adversarial_m1_it2_challenger2.py` probe reverse write sequence (`uns.md -> ddc.jsonl -> summary.json -> receipt.json`), missing bijection keys, temp-directory leak absence, and strict exact-type equality (`WolandBoutRequestV1` rejecting polymorphic subclasses and duck-typed objects).
- **Bout Use Cases & Specialized Swarms:** `test_governing_councils_*.py`, `test_product_mgmt_bout_use_case.py`, `test_software_dev_bout_use_case.py`, `test_thanatos_bout_use_case.py`, `test_the_master_live_routed_bout.py`, `test_the_master_seed_prover_bout.py`, `test_woland_swarm.py`, `test_retinue_22_cast_totality.py`, `test_woland_hella_koroviev_debate.py`, `test_woland_thymus_gate_integration.py`, `test_nomos_contract_compliance.py`.
- **PFP Workflows, Replay, Digestion & Formal Bridges:** `test_pfp_workflows.py` (WF1–WF49, WF51 offline), `test_pfp_workflows_installed.py` (wheel install isolation), `test_pfp_teamwork_integration.py`, `test_replay_evidence_contracts.py` & `test_replay_evidence_refusals.py` (tamper detection), `test_self_digestion.py` & `test_self_digestion_cli.py`, `test_digestion_extraction.py` (pre-UNS single-tape readback + `uts.jsonl` native verification), `test_omc_dag_intake.py`, `test_coda_native_subprocess.py`, `test_coda_hypothesis_fuzzing.py`, `test_rust_cochain_adapter_parity.py`, `test_lean4_dual_witness_cross_verification.py`, `test_lake_candidate_binding.py`, `test_calibration_campaign.py`, `test_yardstick.py`, `test_test4_descent_gate.py` (`1,075` lines comparing Rust and Python `H_transfer` commitment bytes).
- **Frozen Rust Oracle Generators (`11` files):** `generate_rust_council_fixtures.py`, `generate_rust_evidence_fixtures.py`, `generate_rust_evidence_parser_fixtures.py`, `generate_rust_family_fixtures.py`, `generate_rust_novella_acceptance.py`, `generate_rust_novella_fixtures.py`, `generate_rust_persistence_fixtures.py`, `generate_rust_python_case_fixtures.py`, `generate_rust_python_repr_fixtures.py`, `generate_rust_routing_fixtures.py`, `generate_rust_storage_fixtures.py` freeze deterministic JSON test vectors from Python oracles before native Rust porting without modifying historical evidence or requiring network calls.

### 3.2 `tests/providers/` (`34` files, `231` tests)
- **Single-Call-Site AST Gate (`test_single_openrouter_call_site.py` + `openrouter_call_site_debt.json`):** Scans the monorepo AST so OpenRouter URL/SDK/HTTP client construction stays centralized, while tracking a strict shrink-only exception list (`openrouter_call_site_debt.json`: 2 legacy `omega_engine_ppo` files importing `httpx` strictly for type annotations).
- **HTTP Error Custody & Relay (`test_http_error_custody.py`, `test_provider_http_relay.py`, `test_provider_http_unsent.py`, `test_completion_failure_bytes.py`):** Verifies `PROVIDER_HTTP_400`/`401`/`403` classify as `RetryClass.TERMINAL` while `429`/`500` classify as `OUTCOME_UNKNOWN`, raw error replies stay bounded (`<= MAX_PROVIDER_REPLY_BYTES`) with SHA-256 + base64 retention, secrets never leak into `repr(failure)`, pre-relay host failures remain `TERMINAL`, and `OearsLlmGateway` preserves `OutcomeUnknown` ledger holds on unusable replies.
- **Accounting, Tariffs & Caching (`test_completion_contracts.py` [511L, 36T], `test_anthropic_bounded.py`, `test_anthropic_cached_bounded.py`, `test_openrouter_bounded.py`, `test_openrouter_experiment_deadline.py`, `test_pricing_observations.py`, `test_harness_anthropic_budget.py`):** Exercises all 7 mutation targets from `evidence/provider_review_repair_20261010/run_mutations.py`, cold 5m cache-write reservation math, tariff expiry refusals, duplicate `generation_id` deduplication, and full `CandidateRequest` preservation across worker deadlines.
- **Schema Projection & Residual Memory (`test_openai_compat_body.py`, `test_openai_mining_schema.py`, `test_provider_output_schema_parity.py`, `test_residual_memory.py`, `test_credential_source.py`, `test_model_registry.py`):** Tests Python-vs-Rust schema projection parity, strict `ResidualMemory` exactness/zero-residual checks, and `.env` precedence without `os.environ` side effects.
- **Rust Fixture Generators (`2` files):** `generate_rust_fixtures.py` and `generate_rust_message_fixtures.py`.

### 3.3 `tests/research/` (`59` files, `460` tests)
- **OEARS Host Sprints (`test_oears_host_s1.py`..`s8` + `scale_001`..`scale_007` + `true_i3_board` + `nvidia`):**
  - `s1`–`s8`: Job FSM, budget/allowlist gating, FastAPI `TestClient`, SQLite FTS5 math skeleton, S5 digests/literature receipts, S6 stage pipeline & ZIP export, S7 dashboard authorization & download, S8 Soviet estate freezes.
  - `scale_001`–`scale_007`: OpenRouter/Flash routing, `stage_routes`, local Ollama opt-in, `skill_panel_driver`, `claim_queue` one-row selection, `live_residual`, `stage5_on_demand` default skip, `warm_cache`, `cloud_kill_dispatch` (no auto-resume, path escape refusal), `multi_job_isolation`, `CODE_STAGE_PIPELINE`, `code_panel_driver`, `multi_host_parity`, and `true_i3_board` agent-close refusal.
- **Ingress, Gateway & Purity Boundaries (`test_domain_research_disk_io_ast.py`, `test_code_panel_gateway_boundary.py`, `test_live_residual_input_boundary.py`, `test_http_ingress_limits.py`, `test_http_pfp_boundary.py`, `test_provider_ingress.py`, `test_provider_json_ingress.py`, `test_stage_route_binding.py`, `test_stage_receipt_custody.py`):** Verify domain AST purity against disk I/O, explicit-root precedence over portable mirror paths, bare-router ingress rejections before stateful work, and refusal ordering.
- **Harness Evolution (`test_harness_checker_adapter.py`, `test_harness_contracts.py`, `test_harness_corpus_boundary.py`, `test_harness_execution.py`, `test_harness_review_regressions.py`, `test_windows_harness.py`):** Validate SHA-256-pinned C052/C054/C059 `CheckerAdapterV1` loading in private `importlib` modules, pre-dispatch corpus refusal, ablation projection enforcement, and offline Holm-Bonferroni replay statistics.

### 3.4 `tests/researcher/` & `tests/fixtures/research_pack_v1/` (`3` test files / `21` tests + `32` pack files)
- **`tests/researcher/test_run_custody_recovery.py` (`408` lines, `14` tests):** Spawns real child processes killed via `os._exit(9)` at four distinct write boundaries (`after_lock`, `after_temp_write`, `after_state_replace`, `mid_event_append`) and verifies a second writer recovers cleanly using `state.guard` + PID liveness (`_windows_pid_alive`), repairs torn `events.jsonl` lines against canonical checkpoints, prevents duplicate lines, and leaves write-once `raw/` replies and `execution_occurrences.jsonl` byte-identical.
- **`test_executor_policy.py` & `test_reply_validation.py`:** Confirm `researcher_cli.py` refuses legacy `dispatch` (`RESEARCH_EXECUTOR_RETIRED`) without constructing old live transports and every parsed reply passes schema validation.
- **`tests/fixtures/research_pack_v1/` (`32` files):** Contains `researcher_workflow.pfp.yaml`, `source_custody.json`, `stages/controller.yaml` + `stage_1_compression_gate.yaml`..`stage_8_evidence_plan.yaml`, `contracts/response_p_research_01.schema.json`..`08.schema.json` + `response_p_star_research.schema.json`, `prompts/p_research_01.yaml`..`08.yaml` + `p_star_research.yaml` (`42,676` bytes), and `examples/`. Stage 5 (`stage_5_evaluation.yaml`, `20` lines) has no LLM prompt (`p_research_05`–`08` cover stages 6–8 plus helper prompts while stage 5 runs exclusively on the host/Rust verifier).

### 3.5 `tests/spine/`, `tests/swarm/`, `tests/mub6/`, `tests/ion_filter/` & Other Subdirs
- **`spine/` (`19` files, `121` tests):**
  - `test_swarm_specialization_gate.py` & `test_specialization_contract.py`: AST-scans the entire repository so every `*Swarm*` class either subclasses `OmegaEngineWolandSwarm` or explicitly calls `bind_woland(..., SPECIALIZATION)` (checking every required `.agents/skills/*/SKILL.md` exists, and asserting only `OmegaEngineGoverningCouncilsSwarm` and `OmegaEnginePaperReviewSwarm` have subclasses in `specialization.py`).
  - `test_black_rod_halt_gap.py`, `test_no_retired_module_paths.py`, `test_oeeis_candidate_custody.py`, `test_connection_matrix.py`, `test_cognitive_screen_port.py`, `test_council_notice_port.py`, `test_experiment_ports_removable.py`, `test_native_anti_skill_ingress.py`, `test_native_immune_screen.py`, `test_cross_engine_*.py`.
- **`swarm/` (`14` files, `103` tests):**
  - `test_pfp_wire.py` (`659` lines): Drives `W03` public dispatch and profile controls through a real loopback relay.
  - `test_host_triangle.py`, `host_triangle_fixture.py`, `test_triangle_certificate.py`, `test_triangle_host_custody.py`, `triangle_transport_cases.py`, `test_seat_cover_inventory.py`, `test_inventory_git.py`, `test_exact_reply_wire.py`, `test_wire_contracts.py` (+ `fixtures/seat_cover_sources.zip`, `triangle_transport_v2.json`, `vector_predicate_checker.py`).
- **`mub6/` (`8` files, `0` pytest tests):** Contains `goal_dag.jsonl`, 3 prompt YAMLs (`prompt_01_mub6_generic_cover.yaml`, `prompt_02_mub6_radius_cover.yaml`, `prompt_03_mub6_conj2_triples.yaml`), 3 YAML proposals, and standalone `mub6_cover_gate_runner.py` invoking `cargo test -p omega_mub --lib mub6_szollosi_t5_cover` and `mub6_matolcsi_weiner_conj2`.
- **`ion_filter/` (`1` file, `16` tests):** `test_kcsa_binding_pilot.py` skips via `pytest.importorskip` if optional `gemmi`/`openmm` are absent; when present, checks `1K4C` (`44` waters, `958` OpenMM particles) & `1K4D` (`56` waters), atomic coordinate/charge fidelity, compiled `ion_filter_native.exe` determinism (`160` grid points, `80` runs), and protein-only Kabsch handedness.
- **`domain/` (`2` files, `27` tests), `geometry/` (`6` files, `23` tests), `intelligence_mining/` (`1` file, `14` tests), `native_boundary/` (`2` files, `24` tests):** Cover `qa_evidence`, `role_directives`, UNS/UTS/Pilot035 continuation replay, `intelligence_miner.py`, and native support/envelope refusal boundaries.

---

## 4. Observed Smells, Test Gaps, Drift & Open Residuals

1. **Draft Pilot Relocation Debt (`omega_engine_woland/tests/PILOTS_RELOCATED.md`):**
   - The former pilot directory (`pilots/` under `omega_engine_woland/tests/`, `25,330` files / `223,481,649` bytes) was moved to `proposal_fidelity_protocol_pfp` (`pilots/anomalon_woland/`). As `omega_engine_woland/tests/PILOTS_RELOCATED.md` explicitly records, the relocation scan reported **138 references in 53 remaining Python files** inside `anomalon` for triage. The note records that the old path has no compatibility shim.
2. **Pre-Consolidation Evidence Snapshot (`evidence/provider_review_repair_20261010/`):**
   - `receipt.json`, `mutations.json`, and `coverage.txt` record `471` Python tests (`506/710` = `71.27%` branch coverage, explicitly flagged `"proposed_95_percent_target_claimed": false`), `31` passed + `1` ignored native `omega_providers` Rust tests, and `7/7` killed mutations against pre-consolidation `omega_engine_providers/...` paths (`79fd9db7`). No refreshed post-merge coverage snapshot sits under `omega_engine_woland/evidence/`.
3. **Shrink-Only OpenRouter Call-Site Debt (`tests/providers/openrouter_call_site_debt.json`):**
   - Two `omega_engine_ppo` legacy files (`async_swarm_runner.py`, `solver_coupled_swarm_runner.py`) remain grandfathered for importing `httpx` type annotations while routing runtime traffic through an accounted gateway.
4. **Non-Pytest Standalone Gate Runner (`tests/mub6/mub6_cover_gate_runner.py`):**
   - `tests/mub6/` holds `0` `test_*` functions under pytest collection; `mub6_cover_gate_runner.py` only executes when invoked as `__main__` (`cargo test -p omega_mub`), whereas pytest only checks refusal paths in root `test_mub6_review_refusals.py`.
5. **Conditional & Pre-Existing Blockers in `ion_filter` / KcsA (`test_kcsa_binding_pilot.py` & `validation/repository-checks.json`):**
   - `test_kcsa_binding_pilot.py` uses `pytest.importorskip("gemmi")` and `pytest.importorskip("openmm")` and relies on a prebuilt binary at `scratch/kcsa-native/ion_filter_native.exe`. Meanwhile `experiments/kcsa_binding_v1/validation/repository-checks.json` records `PREEXISTING_BUILD_FAILURE` in `omega_functional` (`6` Cargo errors) and `PREEXISTING_FAILURE` at `4` `omega_engine_operations` paths under `clean_arch`.
6. **Zero M2 Test Deltas in `[LOCAL_WIP]`:**
   - Local WIP (`ac437050`) contains no M2 test updates covering its tightened `snapshot.py` `_restore_members` tar-extraction checks or its `experiments/kcsa_binding_v1/requirements.txt` `numpy`/`scipy` downgrade.

---

## 5. Explicit Verbatim File Inventory Table (All 380 Files Under `omega_engine_woland/tests/`)

Every file under `omega_engine_woland/tests/` (`380` files, `2,489` `test_*` functions) is inventoried verbatim below:

| # | Path | Group | Bytes | Lines | Tests (`test_*`) | Purpose / Key Focus |
|---:|---|---|---:|---:|---:|---|
| 1 | `omega_engine_woland/tests/PILOTS_RELOCATED.md` | root/support_and_docs | 2311 | 40 | 0 | Fixture / prompt / schema / artifact |
| 2 | `omega_engine_woland/tests/domain/test_oew_qa_evidence_falsification.py` | domain | 11508 | 299 | 13 | Falsification tests for omega_engine_woland.domain.qa_evidence. |
| 3 | `omega_engine_woland/tests/domain/test_role_directives.py` | domain | 10347 | 255 | 14 | Falsifiers for role-scoped LGGR repair directives. |
| 4 | `omega_engine_woland/tests/evidence_support.py` | root/support_and_docs | 7055 | 205 | 0 | Deterministic evidence doubles for Woland gate tests. |
| 5 | `omega_engine_woland/tests/fixtures/alpha_proposal_device.py` | fixtures | 1107 | 24 | 0 | E4 proposal-device fixture, reconstructed from the retired Alpha notebook. |
| 6 | `omega_engine_woland/tests/fixtures/bout_advance_parity.json` | fixtures | 1279 | 13 | 0 | Fixture / prompt / schema / artifact |
| 7 | `omega_engine_woland/tests/fixtures/legacy_bout_wire/.gitattributes` | fixtures | 13 | 0 | 0 | Fixture / prompt / schema / artifact |
| 8 | `omega_engine_woland/tests/fixtures/legacy_bout_wire/receipt_pre_rename_v1.json` | fixtures | 1306 | 26 | 0 | Fixture / prompt / schema / artifact |
| 9 | `omega_engine_woland/tests/fixtures/receipts/runtime_intervention_receipts.jsonl` | fixtures | 25376 | 0 | 0 | Fixture / prompt / schema / artifact |
| 10 | `omega_engine_woland/tests/fixtures/research_pack_v1/README.md` | fixtures/research_pack_v1 | 960 | 20 | 0 | Fixture / prompt / schema / artifact |
| 11 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_01.schema.json` | fixtures/research_pack_v1 | 4335 | 165 | 0 | Fixture / prompt / schema / artifact |
| 12 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_02.schema.json` | fixtures/research_pack_v1 | 5630 | 213 | 0 | Fixture / prompt / schema / artifact |
| 13 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_03.schema.json` | fixtures/research_pack_v1 | 4014 | 155 | 0 | Fixture / prompt / schema / artifact |
| 14 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_04.schema.json` | fixtures/research_pack_v1 | 7029 | 264 | 0 | Fixture / prompt / schema / artifact |
| 15 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_05.schema.json` | fixtures/research_pack_v1 | 4019 | 155 | 0 | Fixture / prompt / schema / artifact |
| 16 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_06.schema.json` | fixtures/research_pack_v1 | 4154 | 159 | 0 | Fixture / prompt / schema / artifact |
| 17 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_07.schema.json` | fixtures/research_pack_v1 | 4341 | 163 | 0 | Fixture / prompt / schema / artifact |
| 18 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_research_08.schema.json` | fixtures/research_pack_v1 | 5116 | 194 | 0 | Fixture / prompt / schema / artifact |
| 19 | `omega_engine_woland/tests/fixtures/research_pack_v1/contracts/response_p_star_research.schema.json` | fixtures/research_pack_v1 | 3765 | 146 | 0 | Fixture / prompt / schema / artifact |
| 20 | `omega_engine_woland/tests/fixtures/research_pack_v1/examples/mission.yaml` | fixtures/research_pack_v1 | 1301 | 36 | 0 | Fixture / prompt / schema / artifact |
| 21 | `omega_engine_woland/tests/fixtures/research_pack_v1/examples/response_stage_6.yaml` | fixtures/research_pack_v1 | 751 | 20 | 0 | Fixture / prompt / schema / artifact |
| 22 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_01.yaml` | fixtures/research_pack_v1 | 16120 | 379 | 0 | Fixture / prompt / schema / artifact |
| 23 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_02.yaml` | fixtures/research_pack_v1 | 17578 | 419 | 0 | Fixture / prompt / schema / artifact |
| 24 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_03.yaml` | fixtures/research_pack_v1 | 15851 | 372 | 0 | Fixture / prompt / schema / artifact |
| 25 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_04.yaml` | fixtures/research_pack_v1 | 18770 | 456 | 0 | Fixture / prompt / schema / artifact |
| 26 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_05.yaml` | fixtures/research_pack_v1 | 15890 | 371 | 0 | Fixture / prompt / schema / artifact |
| 27 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_06.yaml` | fixtures/research_pack_v1 | 15981 | 376 | 0 | Fixture / prompt / schema / artifact |
| 28 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_07.yaml` | fixtures/research_pack_v1 | 16227 | 384 | 0 | Fixture / prompt / schema / artifact |
| 29 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_research_08.yaml` | fixtures/research_pack_v1 | 16725 | 395 | 0 | Fixture / prompt / schema / artifact |
| 30 | `omega_engine_woland/tests/fixtures/research_pack_v1/prompts/p_star_research.yaml` | fixtures/research_pack_v1 | 42676 | 858 | 0 | Fixture / prompt / schema / artifact |
| 31 | `omega_engine_woland/tests/fixtures/research_pack_v1/researcher_workflow.pfp.yaml` | fixtures/research_pack_v1 | 14843 | 365 | 0 | Fixture / prompt / schema / artifact |
| 32 | `omega_engine_woland/tests/fixtures/research_pack_v1/source_custody.json` | fixtures/research_pack_v1 | 6562 | 158 | 0 | Fixture / prompt / schema / artifact |
| 33 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/controller.yaml` | fixtures/research_pack_v1 | 1020 | 73 | 0 | Fixture / prompt / schema / artifact |
| 34 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_1_compression_gate.yaml` | fixtures/research_pack_v1 | 3574 | 136 | 0 | Fixture / prompt / schema / artifact |
| 35 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_2_ideation.yaml` | fixtures/research_pack_v1 | 4420 | 170 | 0 | Fixture / prompt / schema / artifact |
| 36 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_3_audit.yaml` | fixtures/research_pack_v1 | 3355 | 131 | 0 | Fixture / prompt / schema / artifact |
| 37 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_4_l2_extraction.yaml` | fixtures/research_pack_v1 | 5355 | 207 | 0 | Fixture / prompt / schema / artifact |
| 38 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_5_evaluation.yaml` | fixtures/research_pack_v1 | 463 | 20 | 0 | Fixture / prompt / schema / artifact |
| 39 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_6_adversarial.yaml` | fixtures/research_pack_v1 | 3475 | 137 | 0 | Fixture / prompt / schema / artifact |
| 40 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_7_countermodel.yaml` | fixtures/research_pack_v1 | 3629 | 141 | 0 | Fixture / prompt / schema / artifact |
| 41 | `omega_engine_woland/tests/fixtures/research_pack_v1/stages/stage_8_evidence_plan.yaml` | fixtures/research_pack_v1 | 4122 | 162 | 0 | Fixture / prompt / schema / artifact |
| 42 | `omega_engine_woland/tests/fixtures/rust_research_loop/example_mission.yaml` | fixtures | 1301 | 36 | 0 | Fixture / prompt / schema / artifact |
| 43 | `omega_engine_woland/tests/fixtures/teamwork/compact_v003_long_ddc.json` | fixtures | 213420 | 1 | 0 | Fixture / prompt / schema / artifact |
| 44 | `omega_engine_woland/tests/fixtures/teamwork/saved_scoped_history_063b897e.json` | fixtures | 63557 | 1 | 0 | Fixture / prompt / schema / artifact |
| 45 | `omega_engine_woland/tests/generate_rust_council_fixtures.py` | root/generate_rust_* | 3780 | 94 | 0 | Capture the current council catalog without rewriting pre-native evidence. |
| 46 | `omega_engine_woland/tests/generate_rust_evidence_fixtures.py` | root/generate_rust_* | 7147 | 217 | 0 | Freeze exact measurements and receipt-bound checks before their native port. |
| 47 | `omega_engine_woland/tests/generate_rust_evidence_parser_fixtures.py` | root/generate_rust_* | 5150 | 144 | 0 | Freeze receipt/critique semantic admission before their native implementations. |
| 48 | `omega_engine_woland/tests/generate_rust_family_fixtures.py` | root/generate_rust_* | 5364 | 142 | 0 | Freeze prompt family design and validation vectors without native execution. |
| 49 | `omega_engine_woland/tests/generate_rust_novella_acceptance.py` | root/generate_rust_* | 2071 | 69 | 0 | Later acceptance: source truthiness and seeded float JSON fingerprints. |
| 50 | `omega_engine_woland/tests/generate_rust_novella_fixtures.py` | root/generate_rust_* | 7429 | 223 | 0 | Freeze source-order JSON framing and novella bytes before the native renderer. |
| 51 | `omega_engine_woland/tests/generate_rust_persistence_fixtures.py` | root/generate_rust_* | 12817 | 330 | 0 | Freeze source persistence, exact metadata and Unicode path property contracts. |
| 52 | `omega_engine_woland/tests/generate_rust_python_case_fixtures.py` | root/generate_rust_* | 4145 | 78 | 0 | Freeze Python Unicode 15 upper/lower mappings before native sandbox rendering. |
| 53 | `omega_engine_woland/tests/generate_rust_python_repr_fixtures.py` | root/generate_rust_* | 1405 | 32 | 0 | Freeze source string repr vectors and every Unicode scalar's repr fingerprint. |
| 54 | `omega_engine_woland/tests/generate_rust_routing_fixtures.py` | root/generate_rust_* | 14993 | 411 | 0 | Freeze routing/gateway vectors from Python without invoking Rust or a network. |
| 55 | `omega_engine_woland/tests/generate_rust_storage_fixtures.py` | root/generate_rust_* | 3956 | 117 | 0 | Freeze disk-ledger/config bytes and exact arithmetic from Python oracles. |
| 56 | `omega_engine_woland/tests/geometry/test_checkpoint_hooks.py` | geometry | 3553 | 63 | 4 | The shared writer retains pending requests before any worker reply exists. |
| 57 | `omega_engine_woland/tests/geometry/test_graph_reporting.py` | geometry | 4991 | 94 | 4 | New graph runs report through the existing native UNS/UTS projection. |
| 58 | `omega_engine_woland/tests/geometry/test_native_reporting_outcome.py` | geometry | 2048 | 37 | 2 | Missing final reports cannot erase a bounded native task outcome. |
| 59 | `omega_engine_woland/tests/geometry/test_observer_configuration.py` | geometry | 1172 | 29 | 3 | New-run geometry must not change historical brief bytes. |
| 60 | `omega_engine_woland/tests/geometry/test_pilot035_continuation_replay.py` | geometry | 9535 | 187 | 6 | Public replay controls with real coordinator history and synthetic host I/O. |
| 61 | `omega_engine_woland/tests/geometry/test_pilot035_retained_json.py` | geometry | 1514 | 42 | 4 | Retained run history has a separate limit from untrusted model replies. |
| 62 | `omega_engine_woland/tests/intelligence_mining/test_intelligence_miner.py` | intelligence_mining | 12748 | 319 | 14 | Eligibility/custody tests; fixture certificates do not certify native math. |
| 63 | `omega_engine_woland/tests/ion_filter/test_kcsa_binding_pilot.py` | ion_filter | 11755 | 293 | 16 | Sample tests: `test_original_assembly_has_four_complete_filters_and_fixed_water_inventory, test_published_parameters_caps_charge_and_angs...`) |
| 64 | `omega_engine_woland/tests/mub6/goal_dag.jsonl` | mub6 | 6680 | 0 | 0 | Fixture / prompt / schema / artifact |
| 65 | `omega_engine_woland/tests/mub6/mub6_conj2_triples_proposal.yaml` | mub6 | 3719 | 127 | 0 | Fixture / prompt / schema / artifact |
| 66 | `omega_engine_woland/tests/mub6/mub6_cover_gate_runner.py` | mub6 | 2272 | 77 | 0 | Harness for MUB(6) Operadic Gate Verification: Torus Covers & Conjecture 2 Laurent Identities. |
| 67 | `omega_engine_woland/tests/mub6/mub6_generic_cover_proposal.yaml` | mub6 | 1141 | 38 | 0 | Fixture / prompt / schema / artifact |
| 68 | `omega_engine_woland/tests/mub6/mub6_radius_cover_proposal.yaml` | mub6 | 1366 | 44 | 0 | Fixture / prompt / schema / artifact |
| 69 | `omega_engine_woland/tests/mub6/prompt_01_mub6_generic_cover.yaml` | mub6 | 4749 | 112 | 0 | Fixture / prompt / schema / artifact |
| 70 | `omega_engine_woland/tests/mub6/prompt_02_mub6_radius_cover.yaml` | mub6 | 3861 | 90 | 0 | Fixture / prompt / schema / artifact |
| 71 | `omega_engine_woland/tests/mub6/prompt_03_mub6_conj2_triples.yaml` | mub6 | 3786 | 87 | 0 | Fixture / prompt / schema / artifact |
| 72 | `omega_engine_woland/tests/native_boundary/test_native_envelope_shape.py` | native_boundary | 1465 | 45 | 3 | A malformed native envelope is a typed refusal, never a KeyError. AuthorityEffect: None. |
| 73 | `omega_engine_woland/tests/native_boundary/test_woland_r52_03_support_port_boundary.py` | native_boundary | 13031 | 232 | 21 | Literal transport controls; no native/provider work during collection. |
| 74 | `omega_engine_woland/tests/providers/conftest.py` | providers | 431 | 12 | 0 | Explicit native dependencies for independently selected provider test files. |
| 75 | `omega_engine_woland/tests/providers/generate_rust_fixtures.py` | providers | 7260 | 195 | 0 | Freeze public test inputs against the unchanged Python provider oracles. |
| 76 | `omega_engine_woland/tests/providers/generate_rust_message_fixtures.py` | providers | 1427 | 44 | 0 | Freeze provider message construction before tightening native message ingress. |
| 77 | `omega_engine_woland/tests/providers/openrouter_call_site_debt.json` | providers | 765 | 17 | 0 | Fixture / prompt / schema / artifact |
| 78 | `omega_engine_woland/tests/providers/test_alpha_notebook_transport.py` | providers | 1563 | 41 | 2 | The Alpha proposal fixture delegates credential and HTTP ownership. |
| 79 | `omega_engine_woland/tests/providers/test_anthropic_bounded.py` | providers | 4464 | 77 | 5 | Anthropic full-context liability and frozen-tariff refusal checks. |
| 80 | `omega_engine_woland/tests/providers/test_anthropic_cached_bounded.py` | providers | 5389 | 90 | 5 | Prompt-cache accounting never assumes a warm cache to authorize dispatch. |
| 81 | `omega_engine_woland/tests/providers/test_backend_pfp_boundary.py` | providers | 9311 | 171 | 10 | Legacy facades must use the actual accounted PFP boundary, without live fallback. |
| 82 | `omega_engine_woland/tests/providers/test_bounded_url_owner.py` | providers | 3198 | 84 | 1 | Offline URL ownership controls; preserve deployed endpoint and query bytes. |
| 83 | `omega_engine_woland/tests/providers/test_budget.py` | providers | 4248 | 108 | 9 | Tests for OpenRouter BudgetController, fallback cascade, and key resolution. |
| 84 | `omega_engine_woland/tests/providers/test_call_site_historical_contexts.py` | providers | 4273 | 122 | 5 | Exact historical-output custody does not authorize copies or live provider code. |
| 85 | `omega_engine_woland/tests/providers/test_completion_contracts.py` | providers | 23433 | 511 | 36 | Regression invariants from the 79fd9db provider review; real native arithmetic. |
| 86 | `omega_engine_woland/tests/providers/test_completion_failure_bytes.py` | providers | 2836 | 61 | 4 | Returned transport failures retain bounded octets without inventing HTTP status. |
| 87 | `omega_engine_woland/tests/providers/test_contract_test_selection.py` | providers | 2013 | 41 | 3 | Provider changes select the complete invariant suite and consumer contracts. |
| 88 | `omega_engine_woland/tests/providers/test_credential_source.py` | providers | 12841 | 297 | 22 | Canonical credential source: order, worktree discovery, hermeticity and refusals. No network. |
| 89 | `omega_engine_woland/tests/providers/test_harness_anthropic_budget.py` | providers | 8538 | 217 | 6 | Sample tests: `test_direct_anthropic_liability_and_capabilities, test_missing_cache_or_boolean_usage_is_never_zero_cost` |
| 90 | `omega_engine_woland/tests/providers/test_http_error_custody.py` | providers | 4639 | 90 | 4 | Bounded provider error bytes survive without entering public diagnostics. |
| 91 | `omega_engine_woland/tests/providers/test_llm_gateway_pfp.py` | providers | 7234 | 124 | 8 | Plain-prompt LlmGateway uses actual bound PFP replies and one run allowance. |
| 92 | `omega_engine_woland/tests/providers/test_llm_proposer.py` | providers | 4316 | 112 | 8 | Tests for the retired plan-02 session adapter (`llm_proposer`). |
| 93 | `omega_engine_woland/tests/providers/test_model_backends.py` | providers | 6888 | 154 | 12 | Completion facade contracts through actual accounted PFP fixtures; no vendor calls. |
| 94 | `omega_engine_woland/tests/providers/test_model_registry.py` | providers | 5266 | 135 | 10 | Model registry: parameter ceilings come from a table, never from a model id. AuthorityEffect: None. |
| 95 | `omega_engine_woland/tests/providers/test_native_functional.py` | providers | 4857 | 119 | 7 | Typed refusals of the pinned native graph functional transport. |
| 96 | `omega_engine_woland/tests/providers/test_openai_compat_body.py` | providers | 9987 | 230 | 9 | Tests for OpenAI-compatible request body builder and generation reconciler. AuthorityEffect: None. |
| 97 | `omega_engine_woland/tests/providers/test_openai_mining_schema.py` | providers | 10713 | 253 | 4 | OpenAI WF4/WF5 wire schemas checked against the independent host and native relay. |
| 98 | `omega_engine_woland/tests/providers/test_openrouter_bounded.py` | providers | 5176 | 91 | 5 | Adversarial checks on enforced wire ceilings and reservation custody. |
| 99 | `omega_engine_woland/tests/providers/test_openrouter_experiment_deadline.py` | providers | 7350 | 205 | 9 | Network-free custody and deadline checks for the experiment worker. |
| 100 | `omega_engine_woland/tests/providers/test_openrouter_transport.py` | providers | 2946 | 65 | 6 | OpenRouter transport: explicit .env path, typed refusals, no os.environ writes. No network. |
| 101 | `omega_engine_woland/tests/providers/test_pricing_observations.py` | providers | 3440 | 101 | 4 | Closed, effective-dated provider pricing contracts. AuthorityEffect: None. |
| 102 | `omega_engine_woland/tests/providers/test_provider_http_relay.py` | providers | 7436 | 172 | 8 | Provider HTTP runs in the native host; Python keeps only the failure classification. |
| 103 | `omega_engine_woland/tests/providers/test_provider_http_unsent.py` | providers | 3102 | 64 | 3 | A host failure before the relay runs is terminal, never OUTCOME_UNKNOWN. |
| 104 | `omega_engine_woland/tests/providers/test_provider_output_schema_parity.py` | providers | 2018 | 46 | 3 | Python and Rust project schemas the same way, checked on one shared fixture. |
| 105 | `omega_engine_woland/tests/providers/test_residual_memory.py` | providers | 7219 | 144 | 10 | Persistent replay, negative controls, and the actual agent facade boundary. |
| 106 | `omega_engine_woland/tests/providers/test_sakana_adapter.py` | providers | 4080 | 102 | 10 | Unit tests for Sakana AI / OpenRouter adapter (AuthorityEffect: None). |
| 107 | `omega_engine_woland/tests/providers/test_single_openrouter_call_site.py` | providers | 4138 | 93 | 3 | Gate: the OpenRouter wire (URL, HTTP client, SDK) lives in one place. |
| 108 | `omega_engine_woland/tests/research/__init__.py` | research | 0 | 0 | 0 | Fixture / prompt / schema / artifact |
| 109 | `omega_engine_woland/tests/research/conftest.py` | research | 1115 | 31 | 0 | Explicit typed-prose fixtures and default research domain port wiring. |
| 110 | `omega_engine_woland/tests/research/harness_fixtures.py` | research | 1371 | 36 | 0 | Synthetic rates for offline harness tests; these are not market-price observations. |
| 111 | `omega_engine_woland/tests/research/test_code_panel_gateway_boundary.py` | research | 17568 | 439 | 7 | Finite CODE-panel gateway wiring and direct-import regression witnesses. |
| 112 | `omega_engine_woland/tests/research/test_domain_research_ddd_modules.py` | research | 5847 | 151 | 9 | Unit tests verifying direct imports and operations of modularized research DDD domain classes. |
| 113 | `omega_engine_woland/tests/research/test_domain_research_disk_io_ast.py` | research | 5128 | 115 | 4 | AST validation tests ensuring domain/research purity against disk I/O. |
| 114 | `omega_engine_woland/tests/research/test_harness_checker_adapter.py` | research | 11878 | 287 | 11 | The flow, linear and SQL judges come only from an injected, digest-pinned adapter. |
| 115 | `omega_engine_woland/tests/research/test_harness_contracts.py` | research | 7752 | 200 | 7 | Sample tests: `test_confirmation_and_family_regression_are_real_selection_gates, test_candidate_allowlist_and_exact_types` |
| 116 | `omega_engine_woland/tests/research/test_harness_corpus_boundary.py` | research | 3882 | 82 | 6 | Pre-dispatch boundaries when no checker adapter is injected. |
| 117 | `omega_engine_woland/tests/research/test_harness_execution.py` | research | 15444 | 393 | 10 | Offline orchestration doubles, adversarial receipt replay, and runtime task checks. |
| 118 | `omega_engine_woland/tests/research/test_harness_review_regressions.py` | research | 8687 | 221 | 6 | Offline regression controls for review defects; no Linux or provider execution. |
| 119 | `omega_engine_woland/tests/research/test_http_ingress_limits.py` | research | 5222 | 151 | 7 | Hostile text is refused by the bare OEARS router before stateful work. |
| 120 | `omega_engine_woland/tests/research/test_http_pfp_boundary.py` | research | 15873 | 307 | 8 | The public research gateway must check actual PFP replies before storage. |
| 121 | `omega_engine_woland/tests/research/test_increment_pad.py` | research | 3546 | 114 | 6 | EPIC-OE-PAPER-003 — increment scratchpad + --increment yes/no. |
| 122 | `omega_engine_woland/tests/research/test_live_residual_input_boundary.py` | research | 20741 | 575 | 20 | Finite path containment and deny-only fingerprint continuity witnesses. |
| 123 | `omega_engine_woland/tests/research/test_module_identity.py` | research | 7189 | 190 | 6 | Canonical provider types retain refusal identity without retired aliases. |
| 124 | `omega_engine_woland/tests/research/test_oears_host_s1.py` | research | 5176 | 164 | 8 | EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s1 — job FSM, snapshot, authorize, undo. |
| 125 | `omega_engine_woland/tests/research/test_oears_host_s2_providers.py` | research | 7651 | 226 | 17 | EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s2 — budget, allowlist, providers. |
| 126 | `omega_engine_woland/tests/research/test_oears_host_s3_api.py` | research | 4561 | 144 | 7 | EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s3 — FastAPI OEARS shell (TestClient). |
| 127 | `omega_engine_woland/tests/research/test_oears_host_s4_skeleton.py` | research | 5993 | 209 | 8 | EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s4 — math skeleton + SQLite FTS. |
| 128 | `omega_engine_woland/tests/research/test_oears_host_s5_digest_literature.py` | research | 20511 | 586 | 17 | EPIC-ORT-OEARS-V1 S5 — digests + literature receipts. |
| 129 | `omega_engine_woland/tests/research/test_oears_host_s6_stage_zip.py` | research | 12106 | 337 | 8 | EPIC-ORT-OEARS-V1 S6 — stage pipeline driver + package ZIP export. |
| 130 | `omega_engine_woland/tests/research/test_oears_host_s7_dashboard.py` | research | 7386 | 213 | 6 | EPIC-ORT-OEARS-V1 S7 — dashboard authorize + download polish. |
| 131 | `omega_engine_woland/tests/research/test_oears_host_s8_soviet_estate.py` | research | 13561 | 365 | 12 | EPIC-ORT-OEARS-V1 S8 — Soviet estate tests (cross-law invariants + freeze). |
| 132 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s1_openrouter.py` | research | 4611 | 135 | 11 | EPIC-ORT-OEARS-SCALE-001 / sprint_ort_oears_scale_001_s1 — OpenRouter + Flash. |
| 133 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s2_stage_routes.py` | research | 3474 | 102 | 8 | SCALE-001 S2 — stage→tier route table. |
| 134 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s3_ollama_local.py` | research | 9187 | 249 | 16 | SCALE-001 S3 — Ollama optional local propose + refuse if not running. |
| 135 | `omega_engine_woland/tests/research/test_oears_host_scale_001_s4_soviet_estate.py` | research | 7898 | 223 | 14 | SCALE-001 S4 — Soviet estate kills for cheap propose surface. |
| 136 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s1_skill_panel.py` | research | 4776 | 144 | 7 | SCALE-002 S1 — skill_panel_driver wired to improver stage. |
| 137 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s2_claim_queue.py` | research | 5273 | 180 | 9 | SCALE-002 S2 — claim-queue one-row operator. |
| 138 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s3_live_residual.py` | research | 5758 | 166 | 8 | SCALE-002 S3 — live residual pathspec + human ACCEPT path. |
| 139 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s4_stage5_on_demand.py` | research | 4807 | 139 | 11 | SCALE-002 S4 — stage_5 on-demand gate (default skip). |
| 140 | `omega_engine_woland/tests/research/test_oears_host_scale_002_s5_soviet_estate.py` | research | 9953 | 294 | 14 | SCALE-002 S5 — Soviet estate kills for panel-default automation stack. |
| 141 | `omega_engine_woland/tests/research/test_oears_host_scale_003_s3_gemini_provider.py` | research | 4332 | 131 | 9 | SCALE-003 S3 — Gemini provider allowlist + budget + fixture gateway. |
| 142 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s1_warm_cache.py` | research | 2269 | 71 | 4 | SCALE-005 S1 — warm cache probe. |
| 143 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s2_cloud_kill_dispatch.py` | research | 2812 | 98 | 7 | SCALE-005 S2 — cloud_kill_dispatch admit/kill/no-auto-resume/path escape. |
| 144 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s3_multi_job_isolation.py` | research | 2745 | 84 | 5 | SCALE-005 S3 — multi-job isolation + shared budget. |
| 145 | `omega_engine_woland/tests/research/test_oears_host_scale_005_s4_soviet_estate.py` | research | 3323 | 104 | 7 | SCALE-005 S4 — Soviet estate: no auto-resume, path escape, cost kill. |
| 146 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s1_code_pipeline.py` | research | 7072 | 189 | 10 | SCALE-006 S1 — CODE_STAGE_PIPELINE + software profile + plan. |
| 147 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s2_code_panel.py` | research | 1986 | 59 | 3 | SCALE-006 S2 — panel-default CODE rust propose + soviet host judge. |
| 148 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s3_code_routes.py` | research | 1523 | 47 | 5 | SCALE-006 S3 — Flash propose + strong techne routes for CODE skills. |
| 149 | `omega_engine_woland/tests/research/test_oears_host_scale_006_s4_soviet_estate.py` | research | 1977 | 52 | 4 | SCALE-006 S4 — Soviet estate for CODE specialization. |
| 150 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s1_soviet_cheap_routes.py` | research | 2399 | 71 | 4 | SCALE-007 S1 — Soviet: Flash route + unallowlisted refuse + $ kill. |
| 151 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s2_multi_host_parity.py` | research | 1072 | 37 | 3 | SCALE-007 S2 — Soviet: multi-host parity drift refuse. |
| 152 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s3_cloud_kill_soviet.py` | research | 1627 | 52 | 3 | SCALE-007 S3 — Soviet: cloud kill no-auto-resume (scale stack). |
| 153 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s4_true_i3_ceremony.py` | research | 2417 | 75 | 6 | SCALE-007 S4 — True-I3: agent refuse + funded human ceremony path. |
| 154 | `omega_engine_woland/tests/research/test_oears_host_scale_007_s5_saga_honesty.py` | research | 1214 | 34 | 2 | SCALE-007 S5 — SCALE-v1.0 honesty receipt (process complete residual list). |
| 155 | `omega_engine_woland/tests/research/test_oears_host_scale_nvidia_provider.py` | research | 2149 | 63 | 4 | Tests for NVIDIA provider integration in OEARS host. |
| 156 | `omega_engine_woland/tests/research/test_oears_host_true_i3_board.py` | research | 1684 | 50 | 4 | True-I3 board residual - OPEN freeze; agent close refused. |
| 157 | `omega_engine_woland/tests/research/test_paper_run_graph_s0.py` | research | 5809 | 193 | 10 | EPIC-OE-PAPER-003 — PaperRunGraph + plan + fail-closed ROP transitions. |
| 158 | `omega_engine_woland/tests/research/test_pfp_model_routes.py` | research | 21320 | 407 | 17 | Real PFP task binding around Woland gateway/IDE/native transport seams. |
| 159 | `omega_engine_woland/tests/research/test_program_and_merge_apply.py` | research | 4364 | 139 | 7 | sprint-oe-paper-008: program profiles + merge-apply. |
| 160 | `omega_engine_woland/tests/research/test_program_map_and_estate_gate.py` | research | 3778 | 112 | 6 | sprint-oe-paper-009: skill map + estate path gate + cull readiness. |
| 161 | `omega_engine_woland/tests/research/test_provider_ingress.py` | research | 9598 | 236 | 17 | The provider prompt and reply ceilings, and the order they fire in. |
| 162 | `omega_engine_woland/tests/research/test_provider_json_ingress.py` | research | 7395 | 211 | 7 | Finite raw-JSON provider ingress witnesses; no sockets or licensed execution. |
| 163 | `omega_engine_woland/tests/research/test_stage_receipt_custody.py` | research | 10258 | 272 | 7 | Receipt tape preservation and the explicit no-DDA-trace boundary. |
| 164 | `omega_engine_woland/tests/research/test_stage_route_binding.py` | research | 16484 | 434 | 12 | Finite resolver/proposal-call bindings, not execution authority. |
| 165 | `omega_engine_woland/tests/research/test_stage_transition_gates.py` | research | 2641 | 94 | 4 | sprint-oe-paper-007-0: transition + rebuild gates on stage tape. |
| 166 | `omega_engine_woland/tests/research/test_windows_harness.py` | research | 5195 | 137 | 5 | Actual Windows candidate execution and offline-only CLI integration. |
| 167 | `omega_engine_woland/tests/researcher/test_executor_policy.py` | researcher | 955 | 21 | 1 | Retired research dispatch must not construct its old live transport. |
| 168 | `omega_engine_woland/tests/researcher/test_reply_validation.py` | researcher | 4623 | 131 | 6 | Every parsed researcher reply goes through the real response validator. |
| 169 | `omega_engine_woland/tests/researcher/test_run_custody_recovery.py` | researcher | 15522 | 408 | 14 | Run custody survives a writer killed at each write boundary. |
| 170 | `omega_engine_woland/tests/spine/test_black_rod_halt_gap.py` | spine | 1051 | 28 | 1 | Black Rod halt paths do not reach a Woland run. AuthorityEffect: None. |
| 171 | `omega_engine_woland/tests/spine/test_cognitive_screen_port.py` | spine | 4373 | 110 | 7 | Defensive cognitive screen. A match is a residual and does not change the outcome. |
| 172 | `omega_engine_woland/tests/spine/test_connection_matrix.py` | spine | 24480 | 562 | 19 | The base swarm's estate connections, checked by reading each estate's own store. |
| 173 | `omega_engine_woland/tests/spine/test_council_notice_port.py` | spine | 5926 | 142 | 6 | Council notice digest, addressees, and the null spine default. AuthorityEffect: None. |
| 174 | `omega_engine_woland/tests/spine/test_cross_engine_disconnected_contract.py` | spine | 7445 | 172 | 10 | The real OEWAS/Woland wire boundary refuses identity loss before dispatch. |
| 175 | `omega_engine_woland/tests/spine/test_cross_engine_task_binding.py` | spine | 4583 | 122 | 5 | The real composition subject must bind its native outcome to one task. |
| 176 | `omega_engine_woland/tests/spine/test_experiment_ports_removable.py` | spine | 1517 | 41 | 2 | The experiment ports stay inside a declared file set. AuthorityEffect: None. |
| 177 | `omega_engine_woland/tests/spine/test_immune_formulary_marshal.py` | spine | 2768 | 70 | 3 | The spine forwards a formulary path and digest. Python does not open the file. |
| 178 | `omega_engine_woland/tests/spine/test_llm_mediation.py` | spine | 8014 | 201 | 5 | Selected Woland model boundaries retain PFP ownership. |
| 179 | `omega_engine_woland/tests/spine/test_native_anti_skill_ingress.py` | spine | 6501 | 180 | 9 | Real native gate controls; no provider or human admission is exercised. |
| 180 | `omega_engine_woland/tests/spine/test_native_cross_engine_pipeline.py` | spine | 5191 | 123 | 3 | Bounded native detectors -> offline native bout -> real canonical IC stores. |
| 181 | `omega_engine_woland/tests/spine/test_native_immune_screen.py` | spine | 1497 | 42 | 2 | The Woland native adapter preserves the existing two-signal law. |
| 182 | `omega_engine_woland/tests/spine/test_no_retired_module_paths.py` | spine | 4344 | 108 | 2 | No Python file imports a module the Woland spine retired. |
| 183 | `omega_engine_woland/tests/spine/test_oeeis_candidate_custody.py` | spine | 12484 | 285 | 12 | Finite real OEEIS candidate custody; farming grants no admission. |
| 184 | `omega_engine_woland/tests/spine/test_op_term_binding.py` | spine | 5854 | 129 | 10 | Operation binding at the actual preparation/reply boundary. |
| 185 | `omega_engine_woland/tests/spine/test_prompt_custody_readback.py` | spine | 3975 | 91 | 6 | Prompt genome id and custody read-back on a Woland bout. AuthorityEffect: None. |
| 186 | `omega_engine_woland/tests/spine/test_skill_reference_resolution.py` | spine | 1092 | 25 | 2 | Current routes resolve real packages; labels alone do not verify invocation. |
| 187 | `omega_engine_woland/tests/spine/test_specialization_contract.py` | spine | 6639 | 159 | 10 | The swarm specialisation contract: Python structure, Rust authority, parity. |
| 188 | `omega_engine_woland/tests/spine/test_swarm_specialization_gate.py` | spine | 9217 | 245 | 7 | Gate: every swarm in the repository is a Woland specialisation. |
| 189 | `omega_engine_woland/tests/swarm/conftest.py` | swarm | 1251 | 37 | 0 | Exercise the reviewer's inventory CLI from the application's real package. |
| 190 | `omega_engine_woland/tests/swarm/fixtures/seat_cover_sources.zip` | swarm | 36814 | 0 | 0 | Fixture / prompt / schema / artifact |
| 191 | `omega_engine_woland/tests/swarm/fixtures/triangle_transport_v2.json` | swarm | 1859 | 145 | 0 | Fixture / prompt / schema / artifact |
| 192 | `omega_engine_woland/tests/swarm/fixtures/vector_predicate_checker.py` | swarm | 2138 | 54 | 0 | Independent subprocess fixture for the versioned sum-zero/zero-vector collision. |
| 193 | `omega_engine_woland/tests/swarm/host_triangle_fixture.py` | swarm | 10987 | 222 | 0 | Drive the retained public host with local role replies and a real checker subprocess. |
| 194 | `omega_engine_woland/tests/swarm/test_exact_reply_wire.py` | swarm | 6179 | 143 | 6 | Selected exact answer kinds cross the real PFP completion and replay boundary. |
| 195 | `omega_engine_woland/tests/swarm/test_host_triangle.py` | swarm | 20916 | 399 | 17 | The persisted Woland host independently checks the frozen W01 triangle cases. |
| 196 | `omega_engine_woland/tests/swarm/test_inventory_git.py` | swarm | 2479 | 66 | 4 | Pin resolution must read the declared Git tree even when working files differ. |
| 197 | `omega_engine_woland/tests/swarm/test_pfp_wire.py` | swarm | 29700 | 659 | 16 | W03 public dispatch and profile controls with an actual loopback relay. |
| 198 | `omega_engine_woland/tests/swarm/test_seat_cover_inventory.py` | swarm | 20178 | 402 | 25 | Public, offline W01 seat-cover inventory contracts. |
| 199 | `omega_engine_woland/tests/swarm/test_triangle_certificate.py` | swarm | 10117 | 247 | 10 | Independent examples for the retained Woland triangle checker. |
| 200 | `omega_engine_woland/tests/swarm/test_triangle_host_custody.py` | swarm | 3786 | 71 | 3 | Operator binding and exact child-byte custody on the retained triangle host. |
| 201 | `omega_engine_woland/tests/swarm/test_wire_contracts.py` | swarm | 5407 | 120 | 5 | Versioned nine-pair conformance executes the existing native consumers. |
| 202 | `omega_engine_woland/tests/swarm/triangle_transport_cases.py` | swarm | 21103 | 414 | 17 | Registered witness transport through the operator-selected teamwork reuse entry point. |
| 203 | `omega_engine_woland/tests/teamwork_support.py` | root/support_and_docs | 6205 | 106 | 0 | Synthetic typed role replies for offline coordinator regression controls. |
| 204 | `omega_engine_woland/tests/test_adversarial_m1_1_challenger.py` | root/test_* | 2860 | 70 | 1 | Milestone 1 Adversarial Probe Suite by Challenger M1-1. |
| 205 | `omega_engine_woland/tests/test_adversarial_m1_challenger.py` | root/test_* | 18687 | 496 | 10 | Milestone 1 Adversarial Probe Suite by Challenger M1-2. |
| 206 | `omega_engine_woland/tests/test_adversarial_m1_it2_1_challenger.py` | root/test_* | 4662 | 128 | 3 | Milestone 1 Iteration 2 Adversarial Challenge Suite 1 by Challenger M1-It2-1. |
| 207 | `omega_engine_woland/tests/test_adversarial_m1_it2_challenger2.py` | root/test_* | 8991 | 226 | 2 | Adversarial stress harness for Milestone 1 Iteration 2 (Challenger 2). |
| 208 | `omega_engine_woland/tests/test_algorithm_receipt_custody.py` | root/test_* | 6325 | 165 | 7 | Real-writer falsifiers for algorithm evidence retained in Woland bundles. |
| 209 | `omega_engine_woland/tests/test_architecture_fitness.py` | root/test_* | 6967 | 173 | 8 | Clean Architecture fitness tests for omega_engine_woland. |
| 210 | `omega_engine_woland/tests/test_ast_lint.py` | root/test_* | 1199 | 32 | 4 | Tests for AST test sensitivity and anti-tautology validator. |
| 211 | `omega_engine_woland/tests/test_bout_advance.py` | root/test_* | 6504 | 203 | 2 | A completed bout is the shared scheduler step, not a COMPLETED JSON copy. |
| 212 | `omega_engine_woland/tests/test_calibration_campaign.py` | root/test_* | 5278 | 118 | 9 | Campaign caps hold across arms; each refusal fires on its own violation. |
| 213 | `omega_engine_woland/tests/test_checked_ddc_reuse.py` | root/test_* | 22345 | 431 | 21 | Checked reuse transports an exact task or explicit query, never a stale pass. |
| 214 | `omega_engine_woland/tests/test_circuit_algorithm_evidence.py` | root/test_* | 3786 | 102 | 5 | Receipt custody and candidate-check emission falsifiers (AuthorityEffect: None). |
| 215 | `omega_engine_woland/tests/test_clean_output_layout.py` | root/test_* | 2906 | 42 | 2 | Small real-native controls for fresh output names and preserved legacy custody. |
| 216 | `omega_engine_woland/tests/test_cli.py` | root/test_* | 24365 | 652 | 38 | Unit tests for Woland Swarm CLI entrypoint. |
| 217 | `omega_engine_woland/tests/test_coda_hypothesis_fuzzing.py` | root/test_* | 9543 | 282 | 5 | Property-based adversarial Hypothesis fuzzing for CodaEvaluationAdapter. |
| 218 | `omega_engine_woland/tests/test_coda_native_subprocess.py` | root/test_* | 23111 | 580 | 22 | Adapter tests for omega_coda_cli invocation and the Rust-host Phi1 path. |
| 219 | `omega_engine_woland/tests/test_code_pipeline_gate.py` | root/test_* | 3462 | 102 | 2 | Wave-0 linear settlement seeds. No client and no socket. |
| 220 | `omega_engine_woland/tests/test_code_repair_benchmark.py` | root/test_* | 8118 | 217 | 4 | Tests for multi-seed multi-file code-repair convergence benchmark, OEEIS antibody retention, |
| 221 | `omega_engine_woland/tests/test_critique_loop_replay.py` | root/test_* | 8743 | 219 | 1 | Hermetic unit and integration tests for MultiRoundCritiqueService and ReplayVerifier. |
| 222 | `omega_engine_woland/tests/test_critique_pfp_boundary.py` | root/test_* | 11481 | 206 | 7 | Malformed/unknown-cost replies cannot reach the code oracle or another round. |
| 223 | `omega_engine_woland/tests/test_ddc_code_repair.py` | root/test_* | 12545 | 273 | 14 | Real native composition, patch application, fixed checks and file-backed lineage. |
| 224 | `omega_engine_woland/tests/test_ddc_operad_bout_ingress.py` | root/test_* | 1392 | 36 | 2 | The alternate DDC bout entrypoint cannot bypass live instruction ingress. |
| 225 | `omega_engine_woland/tests/test_ddc_program_reuse.py` | root/test_* | 8511 | 151 | 7 | Native sealing and PFP reuse preserve a procedure, never a previous pass. |
| 226 | `omega_engine_woland/tests/test_diamond_pullback_gate.py` | root/test_* | 2532 | 69 | 1 | Diamond wave-0 seeds. Initial sources only. No client and no socket. |
| 227 | `omega_engine_woland/tests/test_diff_oracle.py` | root/test_* | 4421 | 138 | 3 | Tests for DiffOracleCandidateChecker. |
| 228 | `omega_engine_woland/tests/test_digestion_extraction.py` | root/test_* | 25961 | 499 | 30 | Intake uses the actual host and digestion receipt shapes without archival. |
| 229 | `omega_engine_woland/tests/test_dispatch_judge.py` | root/test_* | 2869 | 100 | 1 | Dispatch judge for a preserved invoice row. No sqlite file. |
| 230 | `omega_engine_woland/tests/test_dispatch_oracle.py` | root/test_* | 982 | 36 | 1 | Hall deficiency witness. No assignment and no repair. |
| 231 | `omega_engine_woland/tests/test_domain_no_file_io.py` | root/test_* | 1741 | 49 | 2 | The Woland domain performs no file IO. |
| 232 | `omega_engine_woland/tests/test_evidence_gate_review_findings.py` | root/test_* | 8587 | 234 | 4 | Falsifiers for the nine review findings against the evidence gate (a054c8ce1). |
| 233 | `omega_engine_woland/tests/test_fable_long_horizon_critique.py` | root/test_* | 4124 | 126 | 5 | test_fable_long_horizon_critique.py |
| 234 | `omega_engine_woland/tests/test_gate14_finite_bridge.py` | root/test_* | 4983 | 96 | 5 | Finite Natasha projection retains actual bytes; trust remains with the host. |
| 235 | `omega_engine_woland/tests/test_gate_contracts.py` | root/test_* | 24132 | 388 | 19 | Strict new gate wires leave historical refusal readers and native truth intact. |
| 236 | `omega_engine_woland/tests/test_gate_occurrences.py` | root/test_* | 30674 | 501 | 24 | Actual native negatives bind the executed value and stop parent effects. |
| 237 | `omega_engine_woland/tests/test_governing_councils_bout_use_case.py` | root/test_* | 10364 | 274 | 7 | Verification test suite for GoverningCouncilsBoutUseCase and Non-Interference Protocols. |
| 238 | `omega_engine_woland/tests/test_governing_councils_input_binding.py` | root/test_* | 9871 | 226 | 5 | Fixture input custody at the public council bout boundary. AuthorityEffect: None. |
| 239 | `omega_engine_woland/tests/test_graph_boundaries.py` | root/test_* | 11018 | 282 | 11 | Actual output validation, unavailable verifier, CLI and dependency fences. |
| 240 | `omega_engine_woland/tests/test_graph_ingress_cli.py` | root/test_* | 4792 | 127 | 2 | Public graph composition with existing typed ports and synthetic paid-route wire. |
| 241 | `omega_engine_woland/tests/test_graph_instruction_ingress.py` | root/test_* | 11389 | 226 | 11 | Public graph sends consume fresh admitted instructions through accounted PFP. |
| 242 | `omega_engine_woland/tests/test_graph_pfp_boundary.py` | root/test_* | 11886 | 233 | 11 | Graph turns use actual PFP/accounting and the original native byte judges. |
| 243 | `omega_engine_woland/tests/test_graph_replay.py` | root/test_* | 12055 | 286 | 11 | Native challenge localization and pinned replay/mining corruption controls. |
| 244 | `omega_engine_woland/tests/test_graph_tasks.py` | root/test_* | 9360 | 241 | 13 | Meaning, permissions, exact native graph search and explicit residuals. |
| 245 | `omega_engine_woland/tests/test_hand_ledger.py` | root/test_* | 4919 | 161 | 2 | Hand-ledger cents and the defer label. Integer arithmetic only. |
| 246 | `omega_engine_woland/tests/test_honest_gate_falsifiers.py` | root/test_* | 9790 | 270 | 8 | Falsifiers for the Woland terminal gate: verdicts only from bound, exact evidence. |
| 247 | `omega_engine_woland/tests/test_human_projection_adapter.py` | root/test_* | 16171 | 399 | 16 | Projection loss custody, strict input contracts and native finite measurements. |
| 248 | `omega_engine_woland/tests/test_ingress_ordering.py` | root/test_* | 24374 | 620 | 23 | Refusal happens *before* work, not solely instead of a result. |
| 249 | `omega_engine_woland/tests/test_lake_candidate_binding.py` | root/test_* | 9477 | 223 | 9 | Real tiny kernel controls for exact submitted-source binding, not research proofs. |
| 250 | `omega_engine_woland/tests/test_lean4_dual_witness_cross_verification.py` | root/test_* | 5439 | 138 | 2 | Cross-verification between Lean 4 dual certificate validation and Python research swarm adapter. |
| 251 | `omega_engine_woland/tests/test_learning_completion.py` | root/test_* | 2281 | 56 | 1 | Terminal persistence triggers learning without changing Woland verdicts. |
| 252 | `omega_engine_woland/tests/test_legacy_bout_wire.py` | root/test_* | 4037 | 97 | 8 | Pre-rename Woland bout records stay readable, byte for byte (review of #1628). |
| 253 | `omega_engine_woland/tests/test_legacy_rip_manifest_absence_gate.py` | root/test_* | 6990 | 183 | 6 | Gate: Fail-closed absence of legacy rip-* agent manifests across all four host roots. |
| 254 | `omega_engine_woland/tests/test_level_engine_checker.py` | root/test_* | 6969 | 158 | 8 | Finite candidate evidence through the existing Woland checker port. |
| 255 | `omega_engine_woland/tests/test_live_configuration_cli.py` | root/test_* | 16845 | 454 | 13 | Fresh-task CLI controls; signing and live dispatch are test doubles, never providers. |
| 256 | `omega_engine_woland/tests/test_matrix_transport_adapter.py` | root/test_* | 14570 | 289 | 11 | Retired compatibility API and actual canonical PFP matrix composition. |
| 257 | `omega_engine_woland/tests/test_model_backend_budget_reservation.py` | root/test_* | 2140 | 54 | 3 | Sample tests: `test_facade_does_not_turn_absent_token_usage_into_zero, test_existing_accounted_gateway_reserves_before_actual_facade_call` |
| 258 | `omega_engine_woland/tests/test_models.py` | root/test_* | 5540 | 146 | 12 | Negative admission checks for Woland bout request, receipt, and outcome models. |
| 259 | `omega_engine_woland/tests/test_mub6_review_refusals.py` | root/test_* | 1789 | 44 | 4 | Regression checks for Target C3 evidence refusal. AuthorityEffect: None. |
| 260 | `omega_engine_woland/tests/test_native_c011_composition.py` | root/test_* | 3183 | 65 | 3 | Finite C011 requests must use the owned native composition. AuthorityEffect: None. |
| 261 | `omega_engine_woland/tests/test_native_estate_refusals.py` | root/test_* | 4399 | 85 | 5 | Malformed transport remains a typed refusal; injected references keep old calls. |
| 262 | `omega_engine_woland/tests/test_native_gate_outcomes.py` | root/test_* | 5526 | 123 | 6 | Typed primary outcomes retain native evidence and reject contradictory wires. |
| 263 | `omega_engine_woland/tests/test_native_gate_summary_native.py` | root/test_* | 5897 | 128 | 9 | The gate summary is a native projection; Python transports and compares. |
| 264 | `omega_engine_woland/tests/test_native_live_retirement.py` | root/test_* | 4406 | 105 | 5 | Native fixtures remain available; live turns use the shared PFP backend. |
| 265 | `omega_engine_woland/tests/test_native_required_estates.py` | root/test_* | 4571 | 94 | 6 | Finite native consumers: explicit carriers, independent replay, no fallback. |
| 266 | `omega_engine_woland/tests/test_native_runtime.py` | root/test_* | 8457 | 190 | 5 | Native production composition and captured-artifact custody. AuthorityEffect: None. |
| 267 | `omega_engine_woland/tests/test_native_scheduler_is_the_live_default.py` | root/test_* | 6335 | 161 | 8 | The live Woland stage scheduler is the native host's; Python builds no second one. |
| 268 | `omega_engine_woland/tests/test_nomos_contract_compliance.py` | root/test_* | 4951 | 145 | 4 | Verification test suite for Council Nomos Contract Compliance Scanner & Blackrod Logging. |
| 269 | `omega_engine_woland/tests/test_oewas_signed_ingress.py` | root/test_* | 15005 | 390 | 9 | A signed OEWAS decision reaches typed ingress only after fresh selection. |
| 270 | `omega_engine_woland/tests/test_omc_dag_intake.py` | root/test_* | 10673 | 270 | 7 | Targeted tests for OMC DAG intake and obstruction farming apparatus in Woland. |
| 271 | `omega_engine_woland/tests/test_operad_pre_miner_harness.py` | root/test_* | 5085 | 100 | 6 | Hermetic unit tests for Operad Pre-Miner Harness. |
| 272 | `omega_engine_woland/tests/test_operad_wire_colours.py` | root/test_* | 15278 | 314 | 15 | Concrete wire colours retain existing source, gate and exact evidence owners. |
| 273 | `omega_engine_woland/tests/test_operating_profile_v1.py` | root/test_* | 12692 | 329 | 20 | The Woland V1 operating profile is checked against this tree, and so are its vectors. |
| 274 | `omega_engine_woland/tests/test_package_imports.py` | root/test_* | 4316 | 88 | 2 | Ordinary teamwork imports independently of optional runtime composition. |
| 275 | `omega_engine_woland/tests/test_pfp_route_closure_20261027.py` | root/test_* | 5841 | 142 | 9 | Routes closed under EPIC-OE-PFP-010 M3 on 2026-10-27; no provider calls. |
| 276 | `omega_engine_woland/tests/test_pfp_teamwork_integration.py` | root/test_* | 15775 | 310 | 8 | Real Woland/PFP/Providers code with explicit synthetic wire replies; no LLM. |
| 277 | `omega_engine_woland/tests/test_pfp_workflows.py` | root/test_* | 8836 | 200 | 15 | Woland drives every PFP workflow offline (WF1-WF49 and WF51; WF50 is PFP-only). AuthorityEffect: None. |
| 278 | `omega_engine_woland/tests/test_pfp_workflows_installed.py` | root/test_* | 6343 | 159 | 1 | The PFP workflow driver runs from an installed wheel, outside the checkout. |
| 279 | `omega_engine_woland/tests/test_pilot035_continuation.py` | root/test_* | 11108 | 209 | 9 | Pilot035 continuation keeps the immutable parent and checks the current child. |
| 280 | `omega_engine_woland/tests/test_pilot035_play.py` | root/test_* | 8335 | 167 | 7 | Finite Pilot035 public boundary, native checker and replay controls. |
| 281 | `omega_engine_woland/tests/test_pilot_owner_migration.py` | root/test_* | 5282 | 113 | 1 | Verify the complete relocated pilot estate against its pre-move inventory. |
| 282 | `omega_engine_woland/tests/test_prime_descent_adapter.py` | root/test_* | 7204 | 206 | 9 | Targeted tests for PrimeDescentAdapter, NullPrimeDescentAdapter, and run-descent CLI command. |
| 283 | `omega_engine_woland/tests/test_prior_art_native_transition_composition.py` | root/test_* | 15655 | 287 | 12 | Real native custody for bounded diagnostics, never native authorization. |
| 284 | `omega_engine_woland/tests/test_product_mgmt_bout_use_case.py` | root/test_* | 9829 | 263 | 7 | Verification test suite for ProductMgmtBoutUseCase and Sprint Lifecycle orchestration. |
| 285 | `omega_engine_woland/tests/test_prompt_family.py` | root/test_* | 12026 | 244 | 14 | Prompt family types, validator, and ledger replay. Pure; no network. |
| 286 | `omega_engine_woland/tests/test_prompt_family_binder.py` | root/test_* | 6879 | 141 | 10 | The real renderer binds reviewed guidance before PFP task preparation. |
| 287 | `omega_engine_woland/tests/test_prompt_transport_profile.py` | root/test_* | 4719 | 105 | 6 | Compact native transport retains exact bytes; no global limit increase. |
| 288 | `omega_engine_woland/tests/test_pytest_probe.py` | root/test_* | 4512 | 79 | 6 | Real pytest 9.1.1 JUnit evidence mapping. AuthorityEffect: None. |
| 289 | `omega_engine_woland/tests/test_replay_evidence_contracts.py` | root/test_* | 10040 | 265 | 10 | Retained replay evidence checked against actual diff-oracle executions. |
| 290 | `omega_engine_woland/tests/test_replay_evidence_refusals.py` | root/test_* | 9873 | 248 | 14 | Replay refuses when retained bout evidence is altered or deleted. |
| 291 | `omega_engine_woland/tests/test_report_learning.py` | root/test_* | 9405 | 180 | 9 | Real report shapes survive intake and reach the next shared worker. |
| 292 | `omega_engine_woland/tests/test_retinue_22_cast_totality.py` | root/test_* | 6200 | 144 | 4 | test_retinue_22_cast_totality.py |
| 293 | `omega_engine_woland/tests/test_retired_facade_removed.py` | root/test_* | 1702 | 52 | 3 | The retired Woland facade is gone, not kept as an always-refusing stub. |
| 294 | `omega_engine_woland/tests/test_rsi_grade.py` | root/test_* | 1338 | 29 | 2 | Grade one host decision. The test calls classify only. |
| 295 | `omega_engine_woland/tests/test_rsi_host_rule.py` | root/test_* | 2717 | 71 | 5 | RSI control slot. One public function per story. |
| 296 | `omega_engine_woland/tests/test_rust_cochain_adapter_parity.py` | root/test_* | 15248 | 403 | 15 | Targeted verification tests for DefaultCochainScoringAdapter connected to RustSymbolGameHost FFI. |
| 297 | `omega_engine_woland/tests/test_scene_plan_teamwork_order.py` | root/test_* | 2228 | 53 | 3 | The teamwork role order is declared data shared with the Rust scene plan. |
| 298 | `omega_engine_woland/tests/test_scripted_swarm_wave.py` | root/test_* | 1746 | 49 | 4 | Sample tests: `test_fake_transport_overlaps_without_a_socket, test_missing_transport_refuses_and_touching_intervals_do_not_overlap` |
| 299 | `omega_engine_woland/tests/test_seat_cover_correspondence.py` | root/test_* | 5181 | 110 | 5 | The model-object map names one code symbol for each seat-cover object. |
| 300 | `omega_engine_woland/tests/test_seat_routing.py` | root/test_* | 9471 | 211 | 14 | Seat routing domain and loader: config invariants and budget admission. No live calls. |
| 301 | `omega_engine_woland/tests/test_self_digestion.py` | root/test_* | 6728 | 136 | 11 | Host validation of self-digestion candidates: replay over recorded host facts only. |
| 302 | `omega_engine_woland/tests/test_self_digestion_cli.py` | root/test_* | 5245 | 99 | 5 | Self-digestion CLI over a fixture corpus with the provider call stubbed (no network). |
| 303 | `omega_engine_woland/tests/test_session_acset.py` | root/test_* | 16516 | 329 | 19 | Complete retained session bytes and one registered boundary-preserving hint. |
| 304 | `omega_engine_woland/tests/test_skill_learning_notice.py` | root/test_* | 2996 | 79 | 2 | Optional learning presentation cannot relabel persisted work as blocked. |
| 305 | `omega_engine_woland/tests/test_skill_run_ic_routing.py` | root/test_* | 2958 | 90 | 2 | The public skill CLI refuses unbound output routes before native persistence. |
| 306 | `omega_engine_woland/tests/test_skill_work_status.py` | root/test_* | 6976 | 192 | 8 | Reported host work progress stays separate from checker-backed verdicts. |
| 307 | `omega_engine_woland/tests/test_software_dev_bout_use_case.py` | root/test_* | 9324 | 256 | 7 | Verification test suite for SoftwareDevBoutUseCase and Section 4 Retinue Mapping. |
| 308 | `omega_engine_woland/tests/test_soviet_gate_cli.py` | root/test_* | 2050 | 50 | 2 | The Soviet gate CLI is the composition root that operations cannot be. |
| 309 | `omega_engine_woland/tests/test_spec_001_exact_admission.py` | root/test_* | 2616 | 69 | 1 | Targeted test verifying SPEC-OE-WOLAND-001 requirements and falsifiers. |
| 310 | `omega_engine_woland/tests/test_structurebench_quad_persistence.py` | root/test_* | 2065 | 56 | 1 | StructureBench Relational Contract Compliance Suite for Woland Bout Persistence. |
| 311 | `omega_engine_woland/tests/test_swarm_lab_admission.py` | root/test_* | 2176 | 71 | 6 | Public auxiliary admission. A false applicable sample blocks. No SQLite and no oracle. |
| 312 | `omega_engine_woland/tests/test_swarm_lab_replay.py` | root/test_* | 2152 | 71 | 2 | Replay of swarm-lab.run.v2. A refused document raises. |
| 313 | `omega_engine_woland/tests/test_teamwork.py` | root/test_* | 11532 | 247 | 13 | Governed workflow fixtures use real typed bytes; they are not model trials. |
| 314 | `omega_engine_woland/tests/test_teamwork_acceptance_continuation.py` | root/test_* | 3384 | 73 | 4 | An explicit resumed checker wrapper cannot replace the original obligation. |
| 315 | `omega_engine_woland/tests/test_teamwork_adaptive_retinue.py` | root/test_* | 25619 | 655 | 18 | Tests for Milestone 4: Woland Adaptive Retinue (EPIC-OE-WOLAND-005). |
| 316 | `omega_engine_woland/tests/test_teamwork_allowance.py` | root/test_* | 4381 | 89 | 5 | The default action cap is sized from the plan, not fixed at 48 (review F4). |
| 317 | `omega_engine_woland/tests/test_teamwork_anthropic.py` | root/test_* | 12080 | 231 | 13 | Anthropic provider template on the shared remote teamwork base, without network calls. |
| 318 | `omega_engine_woland/tests/test_teamwork_check_gate.py` | root/test_* | 10527 | 214 | 9 | The host check reads a typed receipt and may run past 300 s (Woland review B8, B10). |
| 319 | `omega_engine_woland/tests/test_teamwork_checked_reuse.py` | root/test_* | 3317 | 66 | 3 | Checked DDC bytes are applied by the host after a bound builder acknowledgement. |
| 320 | `omega_engine_woland/tests/test_teamwork_checked_reuse_cli.py` | root/test_* | 6659 | 135 | 6 | CLI binding regressions with explicit synthetic children and no providers. |
| 321 | `omega_engine_woland/tests/test_teamwork_cleanup.py` | root/test_* | 22750 | 442 | 16 | Real native retention on named disposable copies; historical bytes stay put. |
| 322 | `omega_engine_woland/tests/test_teamwork_cli.py` | root/test_* | 20485 | 379 | 11 | CLI is a thin host exchange, with no second workflow decision tree. |
| 323 | `omega_engine_woland/tests/test_teamwork_compact_profile.py` | root/test_* | 7686 | 146 | 8 | Versioned typed artifact generation without laundering invalid raw replies. |
| 324 | `omega_engine_woland/tests/test_teamwork_compact_v2.py` | root/test_* | 13868 | 252 | 6 | Offline replay of the actual v003 overflow, never a new provider result. |
| 325 | `omega_engine_woland/tests/test_teamwork_continuation.py` | root/test_* | 13083 | 284 | 13 | Continue the same work; unavailable/exhausted/stalled never means clean. |
| 326 | `omega_engine_woland/tests/test_teamwork_ddc_host.py` | root/test_* | 13469 | 256 | 13 | Actual native custody and durable host admission, with offline PFP fixtures. |
| 327 | `omega_engine_woland/tests/test_teamwork_default_gate_scope.py` | root/test_* | 7428 | 158 | 9 | Software runs are scoped by default, and the run report names what is missing. |
| 328 | `omega_engine_woland/tests/test_teamwork_digestion.py` | root/test_* | 30338 | 579 | 21 | Behavioral controls for applied learning and the sequential feedback loop. |
| 329 | `omega_engine_woland/tests/test_teamwork_f0_falsifiers.py` | root/test_* | 15426 | 364 | 19 | Theoretical minimum falsifiers and mutation controls for F0 Failure-First Currency & F3 Roster Accounting. |
| 330 | `omega_engine_woland/tests/test_teamwork_factory.py` | root/test_* | 4068 | 95 | 8 | Exercise the public composition boundary without a model or native runtime. |
| 331 | `omega_engine_woland/tests/test_teamwork_gate_input_report.py` | root/test_* | 2736 | 42 | 1 | The input report explains HOLD by absence and leaves completed predicates alone. |
| 332 | `omega_engine_woland/tests/test_teamwork_gate_inputs.py` | root/test_* | 14500 | 259 | 12 | Missing observations are not malformed witnesses or mathematical failures. |
| 333 | `omega_engine_woland/tests/test_teamwork_gate_scope.py` | root/test_* | 9764 | 192 | 9 | Declared task applicability never changes a missing required witness to PASS. |
| 334 | `omega_engine_woland/tests/test_teamwork_ide_gate.py` | root/test_* | 14597 | 266 | 8 | Host-neutral IDE ingress checks actual PFP bytes before host file readback. |
| 335 | `omega_engine_woland/tests/test_teamwork_installed.py` | root/test_* | 6421 | 131 | 1 | Install the small teamwork import closure, not the monorepo distribution. |
| 336 | `omega_engine_woland/tests/test_teamwork_kernel_learning_privacy.py` | root/test_* | 2040 | 32 | 1 | Synthetic learning projection; no native, Lean, provider or live run mutation. |
| 337 | `omega_engine_woland/tests/test_teamwork_kernel_observation.py` | root/test_* | 16297 | 291 | 12 | Actual kernel observations use explicit synthetic operator trust, never personas. |
| 338 | `omega_engine_woland/tests/test_teamwork_learning_context.py` | root/test_* | 3571 | 63 | 2 | Offline PFP controls; host custody is checked by the native readback tests. |
| 339 | `omega_engine_woland/tests/test_teamwork_learning_projection.py` | root/test_* | 8490 | 163 | 8 | Bounded preparation at the real PFP boundary; old captures stay immutable. |
| 340 | `omega_engine_woland/tests/test_teamwork_learning_readback.py` | root/test_* | 3966 | 61 | 1 | Native source custody for informational fixture observations; no model sends. |
| 341 | `omega_engine_woland/tests/test_teamwork_measurement_honesty.py` | root/test_* | 4636 | 87 | 6 | Seat measurement honesty (W-12, W-14). AuthorityEffect: None. |
| 342 | `omega_engine_woland/tests/test_teamwork_native_gates.py` | root/test_* | 14469 | 261 | 9 | Actual native wiring controls; synthetic role replies are not Meron trials. |
| 343 | `omega_engine_woland/tests/test_teamwork_native_host_facts.py` | root/test_* | 10265 | 176 | 6 | Actual native receipt controls; synthetic role fixtures are not model trials. |
| 344 | `omega_engine_woland/tests/test_teamwork_openrouter.py` | root/test_* | 21628 | 414 | 18 | Practical provider parity without network calls or manufactured file edits. |
| 345 | `omega_engine_woland/tests/test_teamwork_operad_learning.py` | root/test_* | 5985 | 151 | 6 | Unit tests for EPIC-OE-WOLAND-005 workstreams F6, L1-L3, and S6. |
| 346 | `omega_engine_woland/tests/test_teamwork_operads.py` | root/test_* | 2926 | 57 | 4 | Attached self-digestion operads reach only their named seats and leave old briefs unchanged. |
| 347 | `omega_engine_woland/tests/test_teamwork_pfp.py` | root/test_* | 13944 | 254 | 6 | Current IDE and provider turns share the executable PFP boundary. |
| 348 | `omega_engine_woland/tests/test_teamwork_pilot035_gates.py` | root/test_* | 13352 | 240 | 11 | Diagnostic gate scans are not Retinue role-flow traversals. |
| 349 | `omega_engine_woland/tests/test_teamwork_plain_digestion.py` | root/test_* | 8506 | 146 | 5 | Current feedback, with explicit model fixtures and actual host controls. |
| 350 | `omega_engine_woland/tests/test_teamwork_process_observation.py` | root/test_* | 15960 | 279 | 11 | Real direct-child observations under explicit synthetic operator fixture trust. |
| 351 | `omega_engine_woland/tests/test_teamwork_reference_repairs.py` | root/test_* | 11736 | 276 | 16 | Woland reference 2026-11-16 repairs W-01, W-02 and W-03, each with a falsifier. |
| 352 | `omega_engine_woland/tests/test_teamwork_reporting.py` | root/test_* | 10882 | 222 | 10 | Checkpoint publication controls; native rendering is exercised by Rust tests. |
| 353 | `omega_engine_woland/tests/test_teamwork_reports.py` | root/test_* | 4385 | 96 | 5 | Dissent survives repair and clean reviews without becoming verified truth. |
| 354 | `omega_engine_woland/tests/test_teamwork_resource_observation.py` | root/test_* | 6787 | 135 | 6 | Actual single-execution resource capture and retained-wire projection controls. |
| 355 | `omega_engine_woland/tests/test_teamwork_retinue_adversarial.py` | root/test_* | 20679 | 417 | 21 | Hostile orchestration inputs must not become role participation or proof. |
| 356 | `omega_engine_woland/tests/test_teamwork_routing.py` | root/test_* | 11850 | 233 | 11 | Task guidance and optional tools retain every governed v3 contribution. |
| 357 | `omega_engine_woland/tests/test_teamwork_run_custody.py` | root/test_* | 27169 | 631 | 14 | Tests for Brief 5: Teamwork run-bundle custody and concurrent cohorts (WOL-03, WOL-04, WOL-05). |
| 358 | `omega_engine_woland/tests/test_teamwork_schedule.py` | root/test_* | 18151 | 361 | 17 | Declared Retinue schedules: skips are deterministic, reported and bounded (EPIC-OE-WOLAND-005). |
| 359 | `omega_engine_woland/tests/test_teamwork_semantic_review.py` | root/test_* | 8039 | 134 | 2 | Offline model counterexamples with actual native/checker/digestion readback. |
| 360 | `omega_engine_woland/tests/test_teamwork_source_profile.py` | root/test_* | 3299 | 63 | 4 | Pure host-selection controls; actual native predicates have separate controls. |
| 361 | `omega_engine_woland/tests/test_teamwork_typed_findings.py` | root/test_* | 11869 | 232 | 15 | Typed, scoped teamwork findings (Woland review F11) at the reply boundary. |
| 362 | `omega_engine_woland/tests/test_teamwork_v3.py` | root/test_* | 14083 | 260 | 10 | Offline controls for v3 acceptance, continuing episodes and required finish. |
| 363 | `omega_engine_woland/tests/test_teamwork_verdict.py` | root/test_* | 12283 | 241 | 15 | The host checker alone decides a teamwork verdict (Jeremy, 2026-11-12). |
| 364 | `omega_engine_woland/tests/test_test4_descent_gate.py` | root/test_* | 43444 | 1075 | 10 | Test 4 (H_transfer) compares Rust and Python commitment bytes on frozen descent inputs. |
| 365 | `omega_engine_woland/tests/test_thanatos_bout_use_case.py` | root/test_* | 9923 | 264 | 7 | Verification test suite for ThanatosBoutUseCase and Nemesis child swarm handoff. |
| 366 | `omega_engine_woland/tests/test_the_master_live_routed_bout.py` | root/test_* | 4698 | 120 | 3 | End-to-End Multi-Act Woland Bout with Live OpenRouter Routing (orchestrator_mode: ROUTED). |
| 367 | `omega_engine_woland/tests/test_the_master_seed_prover_bout.py` | root/test_* | 23184 | 554 | 7 | Test bout with The Master dispatching a formal proof obligation to Seed Prover 1.5+. |
| 368 | `omega_engine_woland/tests/test_truthful_turn_content.py` | root/test_* | 2091 | 60 | 1 | Truthful candidate, critique, and narrative custody witnesses. |
| 369 | `omega_engine_woland/tests/test_typed_operad.py` | root/test_* | 14662 | 294 | 17 | Mission operations execute existing native/PFP/checker boundaries. |
| 370 | `omega_engine_woland/tests/test_typed_session_hint.py` | root/test_* | 5813 | 95 | 4 | Host-only selected hint composition; fixtures are finite byte/task checkers. |
| 371 | `omega_engine_woland/tests/test_valuation_exact.py` | root/test_* | 1818 | 39 | 4 | Exact valuation receipts. AuthorityEffect: None. |
| 372 | `omega_engine_woland/tests/test_versioned_symbol_game_connector.py` | root/test_* | 2709 | 59 | 2 | Production connector falsifiers. AuthorityEffect: None. |
| 373 | `omega_engine_woland/tests/test_woland_council_loader.py` | root/test_* | 2816 | 80 | 3 | Sample tests: `test_load_woland_council_profile_parses_yaml, test_explicit_full_retinue_keeps_the_larger_cast` |
| 374 | `omega_engine_woland/tests/test_woland_hella_koroviev_debate.py` | root/test_* | 6969 | 180 | 9 | Candidate YAML and caller danger flags cannot activate Hella learned vetoes. |
| 375 | `omega_engine_woland/tests/test_woland_phi_qualification.py` | root/test_* | 13551 | 401 | 6 | Sample tests: `test_frozen_phi_refuses_increase_permits_equality_and_never_selects_least_bad, test_hard_gates_counterexample_hiding_and_c...`) |
| 376 | `omega_engine_woland/tests/test_woland_profile.py` | root/test_* | 11522 | 337 | 6 | Sample tests: `test_woland_graph_is_the_declared_nonlinear_factory, test_profile_requires_exact_per_seat_operation_colour_and_independence` |
| 377 | `omega_engine_woland/tests/test_woland_scene_locations.py` | root/test_* | 10076 | 272 | 12 | WOLAND-001: every scene location resolves, or says where it went. |
| 378 | `omega_engine_woland/tests/test_woland_swarm.py` | root/test_* | 2927 | 65 | 4 | Integration tests for omega_engine_woland package and end-to-end 7-act bout execution. |
| 379 | `omega_engine_woland/tests/test_woland_thymus_gate_integration.py` | root/test_* | 19808 | 537 | 18 | Finite immune screening is not challenge acceptance or human admission. |
| 380 | `omega_engine_woland/tests/test_yardstick.py` | root/test_* | 7099 | 163 | 12 | The yardstick's statistics on hand-computed cases (EPIC-OE-WOLAND-005 Y2/Y4). |
