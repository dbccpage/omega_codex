# Proposal Fidelity Protocol Component Design & Architecture (`pfp`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This component design document holds only on its declared inspection **terms**: direct read-only inspection of `experiments/pfp/` (including `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md`, `03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md`, `04_CRITIQUE_AND_DISSENT_RECORD.md`, `08_WOLAND_INTEGRATION_ARCHITECTURE.md`, `experiments/pfp/pfp/`, `experiments/pfp/pfp_core/`, `experiments/pfp/workflows/`, `experiments/pfp/plans/`, `experiments/pfp/pfp_data/`), `experiments/woland/`, `code/rust/runtime/symbol_host_runtime/`, `code/rust/protocol/pfp_operads/`, `education/anomalon/000_oepfp/`, and `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\` plus `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\`. Markdown prose carries zero operational authority.

---

## 1. Component Identity & Three-Source / Three-World Provenance (AC-1)

The **Proposal Fidelity Protocol (`PFP`)** is the sovereign prompt-projection, turn-blinding, workflow-family execution, and exact host-checking kernel (`AuthorityEffect: None`). It enforces strict separation between untrusted model proposals and deterministic host verification.

| Source Root | Verified Artifacts on Disk | World & Role |
|---|---|---|
| **`experiments/pfp/`** (`omega_codex_1`) | `experiments/pfp/pfp/ffi.py`, `experiments/pfp/pfp/functional_boundary.py`, `experiments/pfp/pfp/gate.py`, `experiments/pfp/pfp/domain/stages/stages.py`, `experiments/pfp/pfp/domain/stages/modes.py`, `experiments/pfp/pfp/use_cases/pfp_prompt.py`, `experiments/pfp/pfp/infrastructure/seat_transport/transport.py`, `experiments/pfp/pfp/infrastructure/seat_transport/routing.py`, `experiments/pfp/pfp/infrastructure/yaml/stages/controller.yaml`, `experiments/pfp/pfp/infrastructure/yaml/modes/modes_manifest.yaml`, `experiments/pfp/pfp/packet_schemas/packet_envelope_v2.schema.json`, `experiments/pfp/pfp/workflows/wf0001/runner.py`, `experiments/pfp/pfp_core/workflow_families/registry.py`, `experiments/pfp/workflows/README.md`, `experiments/pfp/plans/00_master_pfp_migration_plan.md`, `experiments/pfp/pfp_data/owe200_seed_01_fork_defeq_soundness.yaml` | **World A:** `18` top-level directories (`0` top-level files; `experiments/pfp/README.md` [ABSENT_ON_DISK], `experiments/pfp/IMPORT.md` [ABSENT_ON_DISK], `experiments/pfp/SCORING.md` [ABSENT_ON_DISK], `experiments/pfp/actors/` [ABSENT_ON_DISK], `experiments/pfp/institutions/` [ABSENT_ON_DISK]). Holds deposited `proposal_fidelity_protocol_pfp` code + overlaid `omega_codex` `v0.0` slices + `17` `plans/` + `35` `pfp_data/`. |
| **`experiments/woland/`** (`omega_codex_1`) | `experiments/woland/07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md`, `experiments/woland/08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md`, `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `experiments/woland/design/01_MODERN_SYMBOL_GAME_PFP.md`, `experiments/woland/design/P0_SHARED_SPINE_LOCK.md`, `experiments/woland/design/P1_MODERN_SYMBOL_GAME_PFP.md`, `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` | Architectural comparison across `omega_codex_1` and Anomalon PFP (`SYM SYS`, `mss-boundary-v1`, `CompactContextV1`, `PromptShapeShelf`, `OBS-01`..`OBS-11`). |
| **Live `omega_codex_1` Rust & Education** | `code/rust/runtime/symbol_host_runtime/symbol_host.rs`, `code/rust/runtime/symbol_host_runtime/pfp_task_turn.rs`, `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs`, `code/rust/runtime/symbol_host_runtime/driver.rs`, `code/rust/runtime/symbol_host_runtime/operand.rs`, `code/rust/runtime/symbol_host_runtime/lean_verify.rs`, `code/rust/runtime/symbol_host_runtime/pfp_gate/mod.rs`, `code/rust/protocol/pfp_operads/families.rs`, `education/anomalon/000_oepfp/index.md` (`education/0_anomalon_repo/` [HISTORICAL_PATH_MOVED] renamed to `education/anomalon/`) | **World B:** Live Rust workspace (`92` packages under `code/rust/Cargo.toml`) hosting `engine_symbol_host_runtime` (`72` `.rs` / `81` files) and `pfp_operads` (`42` `wf*` modules). |
| **`C:\Users\a343o\source\repos\anomalon\`** (`[EXTERNAL_ANOMALON]`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\ffi.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\functional_boundary.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\gate.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\projection.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\shelf.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\symbol_game\stages\stages.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\use_cases\pfp_prompt.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\use_cases\pfp_proposal.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\estimated_gateway.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\seat_transport\transport.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\seat_transport\routing.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\yaml\stages\controller.yaml`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\pfp_task_turn.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\lean_verify.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\symbol_game_host.rs` | **World C:** Evolved Anomalon Python + Rust runtime adding `CompactContextV1` (`projection.py`), `PromptShapeShelf` (`shelf.py`), `DurableRunGateway` (`estimated_gateway.py`), `#1778` `lean_verify.rs` guards, and `omega_symbol_game` binary dispatch. |

---

## 2. Staged 11-Stage / 20-Mode Contracts, Turn Blinding & Bounded Projection

### 2.1 Eleven Stages, Twenty Modes, and the `Stage10Response` Firewall
Both `experiments/pfp/pfp/domain/stages/stages.py` (World A) and `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\symbol_game\stages\stages.py` (World C) define `STAGE_COUNT = 11`:
- **Host vs. Model Ownership:** `HOST_STAGES = frozenset({1, 5, 7, 8, 9, 10})` (`admit`, `evaluation`, `challenge_replay`, `selection`, `receipt`, `hand_off`). Model turns execute only at stages `{2, 3, 4, 6, 11}` (and Stage 1 solely to repair a missing declaration). Note seat naming differs between World A generic seats (`seat_gauge_breaker`, `seat_defect_hunter`, `seat_adversary`, `seat_primal_dual`, `seat_manuscript_truth`) and World C retinue seats (`seat_begemot`, `seat_koroviev`, `seat_woland`, `seat_margarita`, `seat_the_master`).
- **20 Modes (`ModesManifest`):** `experiments/pfp/pfp/domain/stages/modes.py` and `experiments/pfp/pfp/infrastructure/yaml/modes/modes_manifest.yaml` partition modes `1..20` across five `ModeCluster` groups (Carrier & Representation, Internal Steering, Group & Cochain Structure, Dialectical & Adversarial, Foundational Mechanization), each pinned to `AuthorityEffect.NONE`.
- **Stage-10 Non-Authority Firewall (`Stage10Response`):** In both World A (`experiments/pfp/pfp/domain/stages/stages.py`, lines 387–395) and World C (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\symbol_game\stages\stages.py`, lines 387–395), `Stage10Response` inherits `extra="forbid"` and hard-types `authorized_by: Literal[None]`. No model stage or host receipt can populate an authorizing actor.
- **Stage-Count Drift (`OBS-08`):** `experiments/pfp/pfp/infrastructure/yaml/stages/controller.yaml` and `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\yaml\stages\controller.yaml` declare `public_stage_count: 11`, while `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\yaml\pfp_data_types.yaml` (`experiments/pfp/pfp/infrastructure/yaml/pfp_data_types.yaml`) models an 8-stage slice. Phase 2 must reconcile the 11-stage vs. 8-stage vs. 12-stage (`code/rust/runtime/state/coda_gtla_protocol.rs`) declarations.

### 2.2 `pfp_task_turn` Blinding (`HIDDEN_KEYS`, `task_input_sha256`) & `packet_schemas/`
- **Python Prompt Blinding (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\use_cases\pfp_prompt.py` and `experiments/pfp/pfp/use_cases/pfp_prompt.py`):** `stimulus()` recursively strips `HIDDEN_KEYS` (`held_out_terms`, `test_databases`, `ground_truth`, `optimal_cost`, `solution`, `category`, `note`, `oracle_answer`, `host_diagnostics`, `judge_diagnostics`, `checker_diagnostics`, `expected`) plus any `expected_*` / `*_expected` keys; `task_contract()` redacts fenced code blocks into shape-only JSON schemas; and `task_input_sha256()` binds the projected public task payload.
- **Rust Host Blinding (`code/rust/runtime/symbol_host_runtime/pfp_task_turn.rs` and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\pfp_task_turn.rs`):** Enforces `drop_bare_expected`, `safe_context` (`FORBIDDEN_CONTEXT_KEYS`), `FORBIDDEN_AUTHORITY_FIELD` (`prompt_artifact.rs`), and `sorted_ascii_json` / `omega-canonical-v1` serialization.
- **Packet Schemas (`experiments/pfp/pfp/packet_schemas/` & `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\packet_schemas/`):** Both World A and World C retain `12` JSON schemas (plus `README.md` and `__init__.py`), including `packet_envelope_v2.schema.json`, `prompt_artifact_v1.schema.json`, `llm_turn_v1.schema.json`, `evaluation_receipt_v1.schema.json`, and `rust_prime_host_request_v1.schema.json`.

### 2.3 `CompactContextV1` (`1300` chars) & `PromptShapeShelf` (World C)
- **`CompactContextV1` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\projection.py`):** Enforces `COMPACT_CHAR_BUDGET = 1300`, non-empty `certified_scope`, `sha256:` `receipt_sha256`, and `CONTRADICTION_FINAL_ANSWER_CLAIM` (refusing `final_answer_certified: True` whenever `uncertified_obligations` remain or when intermediate contexts lack `_allow_final_certified`). Absent from World A (`experiments/pfp/pfp/`).
- **`PromptShapeShelf` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\shelf.py`):** Content-addressed $O(1)$ lookup mapping `ShapeSignature(contract_id, regime_id, schema_digest)` to `ShelfEntry(normalizer_id, verifier_set_id, uncertified_obligations, operad_pipeline)`, with exact `Fraction(1, 1)` monic leading-coefficient validation, duplicate exponent/coordinate rejection, and integer degree profile `[0, 4]` bounds. Absent from World A (`experiments/pfp/pfp/`).

---

## 3. Workflows (`WF1`–`WF57`, `48` Families), `plans/` & `pfp_data/` Dispositions

### 3.1 `WF1`–`WF57`, `wf0001`–`wf0005`, and `48` Workflow Families
Per `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md` and `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md` (`CHAL-07`):
- **`experiments/pfp/pfp/workflows/` (`wf0001`–`wf0005`):** Standalone runners backed by `pfp_operad`, bounded by `experiments/pfp/pfp/workflows/measurement.py` (`UNVALIDATED_FEATURE_VECTOR`, `authority_effect="None"`) and `experiments/pfp/pfp/workflows/failure_ledger.py`. Seven committee-documented defects in `experiments/pfp/plans/2026_11_05_committee_report.md` (including WF3 L2 grounding tautology and WF4/WF5 `HOST_ACCEPTED` on wrong totals) remain open repair targets.
- **48 Registered Families (`experiments/pfp/pfp_core/workflow_families/registry.py`):** `36` `HostedFamily` classes (`layer1.py`–`layer6.py` = 32, `WF26` at `experiments/pfp/pfp_core/workflow_families/layer7.py` line 414, `WF20` at `experiments/pfp/pfp_core/workflow_families/layer8.py` line 44, `layer9.py` = 2) + `3` CLI-backed `WorkflowFamily` wrappers (`wf55`–`wf57` in `learning.py`, `candidates.py`, `repair.py`) + `9` Python `WorkflowFamily` classes (`WF15`, `WF19`, `WF22`, `WF41`, `WF51` in `layer7.py`; `WF28`, `WF34`, `WF37`, `WF49` in `layer8.py`).
- **World B Rust (`code/rust/protocol/pfp_operads/families.rs`):** Hosts `42` `wf*` modules (ahead of the `36` in `experiments/pfp/code/rust/pfp_operads/src/families.rs`, already implementing `wf15.rs`, `wf22.rs`, `wf28.rs`, `wf34.rs`, `wf37.rs`, `wf49.rs`, leaving only `wf19`, `wf41`, `wf51` absent in Rust — hence `D-wo_005-1` Option `(a)` cannot be applied literally to `experiments/pfp/code/rust/` per `CHAL-11`).
- **Maintenance & Benchmarks (`wf50`, `wf52`, `wf53`, `wf54`):** `wf50_repo_hygiene`, `wf52_finite_qm_benchmark`, `wf53_industry_replacement_benchmark`, `wf54_five_seam_mechanism_showcase` (`experiments/pfp/pfp_core/llm_mechanisms.py`).

### 3.2 `experiments/pfp/plans/` (`17` Files) & `experiments/pfp/pfp_data/` (`35` Files)
Reconciled dispositions from `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md` and `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`:
- **`experiments/pfp/plans/` (`17` total):** `4` `KEPT` (`2026_11_05_committee_report.md`, `eis_caller_feedback_study_and_roadmap.md`, `eis_pciv_overnight_report.md`, `funnel_survivor_replay.md`), `11` `EXPANDED/UPDATED` (`00`–`07` migration plans, `GUEST_SHOWCASE_V1RC.md`, `eis_pciv_review.md`, `rust_ownership_ruling_2026-11-16.md`), `2` `REJECTED` (`eis_feedback_into_the_calling_swarm.md`, `eis_pciv_review.json`). Stale assumptions in `00`–`07` claiming `eis/`, `pciv/`, `workflows/`, `actors/` [ABSENT_ON_DISK], `institutions/` [ABSENT_ON_DISK] are empty placeholders are retired (`CHAL-01`).
- **`experiments/pfp/pfp_data/` (`35` total, `CHAL-04`):** `7` `KEPT` (`5` YAML operad seeds + `2` host-verified `.md` witnesses `owe200_s2_openai_gpt62_sol.md` and `seed_03_openai_gpt62_sol.md`), `9` `EXPANDED/UPDATED` (`2` `exit_code: 1` compiler-failure logs for `AB_MINED_COMPILER_01..04` + `7` prompt/lineage roots whose `hv_keys=[]` replies are excluded), `19` `REJECTED` (`7` `NO_RESPONSE`/`TIMEOUT`/`JSON_DECODE_ERROR` + `12` unverified `hv_keys=[]` runs).

---

## 4. Where Woland Plugs into PFP for LLM Communication

Woland and PFP intersect at **one explicit protocol seam** (`SYMBOL_GAME_PROTOCOL_V2 = "omega.symbol_game.protocol.v2"`) and **one process FFI seam** (`RustSymbolGameHost`):

```text
  PFP Prompt & Turn Assembly (omega_engine_pfp / experiments/pfp/pfp)
   |- pfp_prompt.py: stimulus() [HIDDEN_KEYS strip] -> public_task_input() -> task_input_sha256()
   |- stages.py: Stage10Response.authorized_by = Literal[None]
   |- projection.py: CompactContextV1 (1300 chars) + shelf.py: PromptShapeShelf
   v
  Transport Gate (omega_engine_pfp/infrastructure/seat_transport/transport.py)
   |- SYMBOL_GAME_PROTOCOL_V2 = "omega.symbol_game.protocol.v2"
   |- is_symbol_game_transport(): accepts ONLY omega_engine_pfp.* or omega_engine_woland.infrastructure.*
   |- omega_engine_woland/runtime.py::require_mediated_transport:
   |    refuses OpenRouterTurnExecutor / RoutedSeatExecutor -> LEGACY_SEAT_TRANSPORT_RETIRED
   |    refuses unmediated callables -> LLM_PROTOCOL_UNMEDIATED
   v
  Woland Accounted Dispatch & Routing
   |- LiveOpenRouterSymbolGameTransport (omega_engine_woland/infrastructure/live_openrouter_transport.py)
   |    requires DurableRunGateway (estimated_gateway.py::create_accounted_openrouter_gateway)
   |    forbids direct api_key (CREDENTIALS_BELONG_TO_ACCOUNTED_GATEWAY)
   |- routing.py (omega_engine_pfp/infrastructure/seat_transport/routing.py)
   |    delegates routing_key / routing_cost to Rust woland_support
   |- CompletionService (omega_engine_woland/use_cases/providers/completion.py)
   |    admit -> budget.reserve -> Dispatched -> raw exchange -> CompletedPendingSettlement / OutcomeUnknown
   v
  Zero-Socket Relay -> Sovereign Rust Host
   |- http.py::exchange (omega_engine_woland/infrastructure/providers/http.py)
   |    passes OMEGA_PROVIDER_SECRET_HEADERS env + pfp_answer_schema to RustSymbolGameHost
   |- RustSymbolGameHost.invoke_runtime_with_file("provider_http", ..., file_action="provider_http_file")
   |    (omega_engine_operating_system/adapters/rust_host/ffi.py -> omega_symbol_game)
   |- omega_woland::providers::transport::VerifiedHttpClient (reqwest::blocking, Policy::none())
   |    + omega_woland::pfp_gateway::PfpSeatExecutor -> CheckPfpTaskTurnUseCase (pfp_proposal.py)
```

- **World A (`experiments/pfp/`) Counterpart:** `experiments/pfp/pfp/infrastructure/seat_transport/transport.py` (`core.symbol_game.protocol.v2`), `experiments/pfp/pfp/infrastructure/seat_transport/routing.py`, `experiments/pfp/ops/adversary/infrastructure/live_openrouter_transport.py`, `experiments/pfp/ops/adversary/use_cases/providers/completion.py`, and `experiments/pfp/ops/adversary/infrastructure/providers/http.py` form the deposited `core_*` mirror of this exact pipeline (`experiments/pfp/pfp/ffi.py` wraps `RustSymbolGameHost` in `experiments/pfp/ops/operating_system/adapters/rust_host/ffi.py`).

---

## 5. World A / B / C Reconciliation (`symbol_host_runtime/` Defects & Negative Controls)

| Defect / Control ID | Exact Location (`omega_codex_1` World B vs. World C) | Verified Evidence & Required Action |
|---|---|---|
| **`OBS-05`** | `code/rust/runtime/symbol_host_runtime/operand.rs` (lines 122–135) | `select_operands_for_injection` executes bare `continue;` on non-`Promoted` or mismatched `SkillOperandV1` entries instead of returning `OperandFilterRefusal`. Must expose checked refusal diagnostics. |
| **`OBS-09` & `CHAL-09`** | `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs` (lines 247–283, 726) vs. `code/rust/runtime/symbol_host_runtime/driver.rs` (lines 217–251) | `prompt_artifact.rs` calls `.parse::<f64>()`; `driver.rs` casts `as f64` (`218, 225`) AND emits `residual_colour` `"RED"`, `"BLUE"`, `"RED_BLUE"`, whereas `prompt_artifact.rs` rejects anything outside `{"Open", "Closed", "Exact"}`. |
| **`#1778` Gap** | `code/rust/runtime/symbol_host_runtime/lean_verify.rs` vs. `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\lean_verify.rs` | World B `lean_verify.rs` lacks `MANDATORY_FORBIDDEN_CONSTRUCTS`, `"run_elab"`, `"run_meta"`, `"run_tac"`, and `LeanKernelCheckConfig` present in World C. |
| **Negative Control `WF52`** | `experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md`, `experiments/pfp/workflows/wf52_finite_qm_benchmark/native_sidecar_host/build_receipt.json` | `0/24` graded frozen live runs were mathematically error-free (`88/100` best score); `build_receipt.json` fails custody with `NATIVE_BINARY_CHANGED` (`dag\benchmark\...` [HISTORICAL_PATH_MOVED]). |
| **Negative Control `WF53`** | `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md` | Zero offline delivery delta between `pfp_eis_pciv_regulated` and `direct_with_public_checks` (`decide()` acts only on Signal-2 host danger). |
| **Negative Control `GUEST_SHOWCASE_V1RC.md`** | `experiments/pfp/plans/GUEST_SHOWCASE_V1RC.md`, `experiments/pfp/pfp_core/release_surface_v1rc.py` | Zero holdout delta (`full loop == PFP alone`) in 6-arm sealed replay; cites `.github/workflows/deploy_showcase_v1rc.yml` [ABSENT_ON_DISK] and `experiments/pfp/lean4/PfpKernel.lean` [ABSENT_ON_DISK]. |
| **Negative Control `14.30x`** | `experiments/woland/design/01_MODERN_SYMBOL_GAME_PFP.md`, `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md` | `COPP-v2-COMPACT` (`14.30x` lexical ratio) previously marked an empty output `passed=true` (`pilot_008`); lexical compression is not semantic evidence. |

### Post-Opposition Engineering Addendum (`OPP-01`, `OPP-02`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md), two concrete security and execution defects in the traced PFP LLM boundary require Phase 2 remediation:

1. **Wave 0 P0 Import Clarification & Regression Coverage (`OPP-01`):** In `omega_codex_1`, `experiments/pfp/ops/adversary/infrastructure/live_openrouter_transport.py:9` (`from pfp.domain.contracts.pfp_runtime import PfpPrompt, PfpTaskPrompt`) resolves directly to on-disk `experiments/pfp/pfp/domain/contracts/pfp_runtime.py`, whereas in read-only sibling `anomalon`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\live_openrouter_transport.py:9` (`from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPrompt, PfpTaskPrompt`) resolves at runtime only via a dynamic alias in `omega_engine_pfp/domain/__init__.py` to canonical `omega_engine_pfp/domain/bounded_contexts/verification/contracts/pfp_runtime.py` (external repo kept read-only; regression coverage added in [test_wave0_spine_and_transport.py](../tests/test_wave0_spine_and_transport.py)).
2. **`HIDDEN_KEYS` Denylist to Allowlist Projection (`OPP-02`):** Relying on a fixed `HIDDEN_KEYS` denylist in `packet_projection` leaves synonym keys, nested structures, and metadata fields exposed during model stimulus rendering. Target v0.1 replaces denylist stripping with a schema-typed **allowlist projection** (`StimulusProjectionV1`) that selects declared fields only and keeps provider secret headers isolated from `pfp_answer_schema` packets.

---

## 6. Claim Hygiene Summary

1. **What this supports:** A reconciled architecture for PFP across World A (`experiments/pfp/pfp/`, `experiments/pfp/pfp_core/`, `experiments/pfp/workflows/`, `experiments/pfp/plans/`, `experiments/pfp/pfp_data/`), World B (`code/rust/runtime/symbol_host_runtime/`, `code/rust/protocol/pfp_operads/`), `experiments/woland/`, `education/anomalon/000_oepfp/`, and World C (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp/`, `omega_symbol_game_runtime/`), tracing exact `SYMBOL_GAME_PROTOCOL_V2` and `provider_http_file` LLM mediation, `HIDDEN_KEYS` blinding, `Stage10Response.authorized_by: Literal[None]`, `CompactContextV1`, `PromptShapeShelf`, `48` workflow families (`42` Rust `wf*` modules), and all live defects and negative controls.
2. **What it does not support:** Runtime execution pass status (`cargo test` / `pytest` / `lake build` were not executed here), positive empirical delivery gains from PFP/EIS/PCIV loops, or semantic validity of lexical compression ratios.
3. **Narrowest defensible claim:** On the declared inspection **terms**, PFP enforces untrusted-proposer blinding, `AuthorityEffect: None`, and mediated `SYMBOL_GAME_PROTOCOL_V2` transport, while World B requires closing `OBS-05`, `OBS-09`, `CHAL-09` (`driver.rs`/`prompt_artifact.rs` colour mismatch), `#1778` `lean_verify.rs` guards, `WF1`–`WF5` defects, and porting `wf19`/`wf41`/`wf51`.
4. **Next test needed:** Run `cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_symbol_host_runtime -p pfp_operads` and `py -3.12 -m pytest experiments/pfp/pfp_core/workflow_families/tests/test_families.py` to establish an executed baseline before fixing `OBS-05`, `OBS-09`, `CHAL-09`, and `#1778`.
