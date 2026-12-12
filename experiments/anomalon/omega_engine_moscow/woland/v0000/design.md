# Woland Component Design & Architecture (`woland`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This component design document holds only on its declared inspection **terms**: direct read-only inspection of `experiments/pfp/ops/adversary/`, `experiments/pfp/docs/02_REVIEW_NOTES_WOLAND_AND_RUST_RUNTIME.md`, `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md`, `experiments/woland/`, `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/`, `code/rust/checks/checks_g09/`, `code/rust/runtime/symbol_host_runtime/`, `education/anomalon/005_oewoland/`, and `C:\Users\a343o\source\repos\anomalon\` (`omega_engine_woland/`, `omega_engine/crates_rs/omega_woland/`, `omega_engine/crates_rs/omega_symbol_game/`). Markdown prose carries zero operational authority; every executable claim requires a machine-checked `Receipt` from compiled Rust or scoped test suites.

---

## 1. Component Identity & Three-Source Provenance (AC-1)

**Woland** is the diagnostic, adversarial debate, provider-mediation, and bounded-orchestration layer of the Moscow architecture. Across all representations, Woland acts strictly as an **untrusted proposer and diagnostic functor** (`AuthorityEffect: None`), never as a self-certifying or promoting authority.

| Source Root | Verified Artifacts on Disk | Role in Phase 1 Mapping |
|---|---|---|
| **`experiments/pfp/`** (`omega_codex_1`) | `experiments/pfp/ops/adversary/` (`144` files incl. `experiments/pfp/ops/adversary/runtime.py`, `experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py`, `experiments/pfp/ops/adversary/domain/specialization.py`, `experiments/pfp/ops/adversary/use_cases/act_helpers.py`, `experiments/pfp/ops/adversary/use_cases/providers/completion.py`, `experiments/pfp/ops/adversary/infrastructure/providers/http.py`, `experiments/pfp/ops/adversary/infrastructure/live_openrouter_transport.py`, `experiments/pfp/ops/adversary/use_cases/intelligence_digestion/digestion_service.py`), `experiments/pfp/code/rust/core_adversary/`, `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md` | Deposited `proposal_fidelity_protocol_pfp` de-lore'd adversary counterpart (`AdversarySwarm` / `AdversarySpineV1`) and canonical World A/B/C integration reference. |
| **`experiments/woland/`** (`omega_codex_1`) | `experiments/woland/00_INDEX.md`, `experiments/woland/01_WOLAND_PYTHON_CORE_AND_SWARM.md`, `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md`, `experiments/woland/03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md`, `experiments/woland/04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md`, `experiments/woland/05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md`, `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `experiments/woland/design/04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`, `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`, `experiments/woland/design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`, `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` | Architectural review corpus and decomposition blueprint analyzing the external Anomalon Woland/Symbol-Game codebase and its 11 cross-pillar seam obstructions (`OBS-01`..`OBS-11`). Note archive count drift (`CHAL-05`): `experiments/woland/_archive/` measures `15` files, `372,512` B on disk (not `364,086` B). |
| **Live `omega_codex_1` Rust & Education** | `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/tests/test_woland_acceptance_successor.rs`, `code/rust/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs`, `code/rust/runtime/symbol_host_runtime/symbol_host.rs`, `education/anomalon/005_oewoland/00_index.md` (note: `education/0_anomalon_repo/` [HISTORICAL_PATH_MOVED] was renamed on disk to `education/anomalon/`) | Active World B diagnostic-only contract (`DiagnosticFunctor` -> Blackrod), Symbol Host boundary, and local educational specification (`education/anomalon/005_oewoland/`). |
| **`C:\Users\a343o\source\repos\anomalon\`** (`[EXTERNAL_ANOMALON]`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\base_swarm\woland_swarm.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\specialization.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\debate\hella.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\debate\koroviev.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\role_directives.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\the_master_and_margarita\wolands_retinue.yaml`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\teamwork\run.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\researcher\researcher_swarm.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\intelligence_digestion\digestion_service.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\self_digestion.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\providers\completion.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\live_openrouter_transport.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\providers\http.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\Cargo.toml`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\src\woland_command.rs` | World C Python + Rust implementation (`omega_woland` 128 files, `omega_symbol_game` 131 files, `omega_woland_bench` 29 files). Note `omega_woland` and `omega_symbol_game` Rust sources are copied as non-workspace reference artifacts under `code/rust/anomalon/` in Phase 1 (Milestone M1). |

---

## 2. Seven-Act `OmegaEngineWolandSwarm` & Narrowing-Only `SwarmSpecializationV1`

### 2.1 Base Swarm & Spine Injection
In World C, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py` is the composition root (`build_woland_spine`, `build_woland_swarm`, `build_woland_service`, `native_stage_scheduler`). It injects a frozen `WolandSpineV1` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\base_swarm\woland_swarm.py`) containing eight mandatory estate ports plus `extra_probes`:

1. `bout: BoutExecutionPort` -> native 7-act circuit execution (`omega_woland` / `omega_symbol_game` `woland_bout`)
2. `coda: CodaEvaluationPort` -> CODA functional evaluation
3. `lggr: LggrGluingPort` -> Local-Green / Global-Red gluing verification
4. `immune: ImmuneAntibodyPort` -> OEEIS antibody composting (`CANDIDATE` tier only)
5. `genealogy: PromptGenealogyPort` -> Prompt Civilization lineage recording
6. `anti_skill: AntiSkillGatePort` -> 4-stage OEWAS anti-skill gate (`PRE_DISPATCH`, `POST_PRODUCTION`, `PRE_SELECTION`, `PRE_SEAL`)
7. `sgt: SgtTurnPort` -> Symbol Game trace emission (`omega.woland.sgt-bout-turn.v1`)
8. `envelopes: EnvelopeStorePort` -> `ResearchEvidenceEnvelopeV1` persistence

In World A (`experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py` and `experiments/pfp/ops/adversary/domain/estate_ports.py`), the deposited counterpart `AdversarySwarm` / `AdversarySpineV1` uses the same eight-port pattern with `core.adversary.sgt-bout-turn.v1` and `AdversaryBoutRequestV1`.

A non-fixture bout follows a strict sequence:
- Require `CLEAR` from `anti_skill` at `PRE_DISPATCH`.
- Execute the 7-act circuit (`ACTS = ("I", "II", "III", "IV", "V", "VI", "VII")`) through `bout`: Act I exact rational carrier parse -> Act II `ObstructionMeasurementV1` -> Act III/IV cochain-preserving lift -> Act V structured critique JSON -> Act VI/VII joint zero + digest-bound host verdict.
- Screen the bout claim (`bout_claim_subject`) at `PRE_SEAL`: a `REFUSE` routes the swarm result to `Refused` while retaining the underlying bout outcome; any failing estate port call is recorded in `estate_residuals` and never alters the native outcome.
- Map `ROUTING_TERMINAL_BY_BOUT_STATUS` (`AUTHORIZED` -> `CheckPassed`, `BOUNDED_RESIDUAL` -> `Repair`, `NOT_MEASURED` -> `RequiresLift`, `FIXTURE_ONLY` / `ABLATED_WOULD_AUTHORIZE` -> `Refusal`, `REFUSED` -> `Refused`).

### 2.2 `SwarmSpecializationV1` Narrowing-Only Contract
Defined in `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\specialization.py` (and mirrored in `experiments/pfp/ops/adversary/domain/specialization.py` and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\specialization.rs`):
- Declares `WOLAND_ANCESTOR = "omega.woland.swarm.v1"`, `WOLAND_SKILL = "/woland"`, six `SwarmTypeV1` values (`open-topic`, `research-paper`, `software-dev`, `product-mgmt`, `governing-councils`, `thanatos`), closed `ROUTING_TERMINALS` (7 variants mirroring `omega_types::routing::RoutingTerminal`), closed `PortName` enum (`woland_runtime`, `native_bout`, `seat_transport`, `sgt_emission`, `immune_antibodies`, `oeop_learning`, `oeop_anti_skill`, `prompt_genealogy`, `coda_evaluation`, `lggr_gluing`, `envelope_store`), and `BudgetDefaultsV1` (`_exact_int` rejecting `bool`, `1 <= max_rounds <= 10`, `compute_budget >= 1`, `max_cost_microusd >= 0` where `0` disables paid dispatch).
- `specialize()` derives child specializations and refuses any widening of ports, terminals, or budgets (`SpecializationError`), enforced additionally by `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\specialization_check.py`.

---

## 3. Retinue Cast, `22 + 3 + 10` Gate Specs, Debate & Teamwork

### 3.1 `the_master_and_margarita/` & `22 + 3 + 10` Gates
In World C, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\the_master_and_margarita\` organizes:
- **Council & schedule specs:** `wolands_retinue.yaml`, `persona_registry.yaml`, `operator_registry.yaml`, `retinue_presets.yaml`, `retinue_schedules.yaml`, `scenes.yaml`, `topology_profiles.yaml`, `scene_plans\teamwork_retinue_order_v1.json`.
- **22 Primary Gates (`the_master_and_margarita\gates\`):** `01_hella_cold_syntax.yaml` through `22_ratslayer_hardware_constraint.yaml`, indexed by `gate_register.yaml` and `gate_types.py`.
- **3 Empirical Gates (`the_master_and_margarita\gates\empirical\`):** `01_token_amortization_gate.yaml`, `02_injection_containment_gate.yaml`, `03_egraph_preservation_gate.yaml`.
- **10 Intergates (`the_master_and_margarita\gates\intergates\`):** `01_flow_state_hysteresis.yaml` through `10_terminal_reality_tether.yaml`.

In World A, the de-lore'd 22 + 3 + 10 YAML gate specs reside in `experiments/pfp/pfp/infrastructure/yaml/gates/` (`01_cold_syntax.yaml`–`22_hardware_constraint.yaml`, `empirical/`, `intergates/`), alongside `experiments/pfp/ops/adversary/roles/adversary_panel.yaml` and `experiments/pfp/ops/adversary/domain/intergates/cogwar_shield.py` (`check_claim_hygiene`, `check_four_part_summary`, `check_false_urgency`, `check_sycophantic_yielding`). In World C Rust, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\primary_gates.rs` and `intergates.rs` embed and verify the YAML gate specs.

### 3.2 Deterministic Debate Roles & LGGR Symmetry Breaking
- **`hella.py` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\debate\hella.py`):** Cold gate and epistemic immune epitope screening (`parse_strict_jcs_bytes` rejecting BOM, unpaired surrogates, duplicate keys, and JSON number tokens; pinning `PINNED_DERIVATION_DAG_SHA256`; screening via `ThymusGate` and `compile_safe_pattern`). YAML specs remain nonblocking diagnostics; only composition-injected `CandidateCheckerPort` checkers veto exact candidate bytes.
- **`koroviev.py` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\debate\koroviev.py`):** Structural critic and AST prosecutor (`KorovievDebateRole::prosecute_candidate_diff`) calling `scan_candidate_ast_for_anti_skills` before candidates reach Old Man adjudication (`KILLED_BY_KOROVIEV` on `BLOCKER`/`CRITICAL`/`MAJOR` findings).
- **`role_directives.py` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\domain\role_directives.py`):** Breaks parallel LGGR repair ping-pong via `derive_role_directives` (`ALIGN_TO_UPSTREAM_SCHEMA`, `HOLD_CANONICAL_INTERFACE`, `REPAIR_CONSERVATION`, `NO_CHANGE`, `ESCALATE_INFEASIBLE`). Upstream producers hold interfaces; downstream consumers align to upstream canonical keys.

### 3.3 Teamwork `v1`–`v4`, OEARS, `WF_RESEARCH_PFP`, Audit Squads & Digestion
- **Teamwork `v1`–`v4` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\teamwork\`):** `run.py` (`TeamworkRun` supporting `omega.woland.teamwork.v1` through `v4`), `brief.py`, `actions.py`, `finding.py`, `verdict.py`, `trace_v3.py`, `allowance.py`, `legacy.py` (`repair_scope_policy="finding_scope_v1"`, `check_order_policy="check_first_v1"`, `reply_retry_policy="retry_invalid_reply_v1"`). World A preserves earlier teamwork logic at `experiments/pfp/ops/adversary/use_cases/teamwork.py`, `teamwork_pfp.py`, and `teamwork_schedule.py`.
- **Research Orchestrators (`OEARS` + `WF_RESEARCH_PFP` + Audit Squads):**
  - OEARS (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\research\stage_driver.py`, `code_panel_driver.py`, `skill_panel_driver.py`, `harness_campaign.py`) runs the 7-stage research job loop.
  - `WF_RESEARCH_PFP` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\researcher\researcher_swarm.py` + `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\research_loop\`) puts the Rust controller in charge of terms, budget, freezing (`P_RESEARCH_01`–`P_RESEARCH_08`), critic candidate-digest binding (`_critic_binding`), and dispositions.
  - Audit Squads (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\research_swarm\repo_wide_coda_lggr_auditor.py` + `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\research_swarm\source_audit.py`) execute Squad Alpha (Rust math/authority), Squad Beta (Python), Squad Gamma (Lean 4), Squad Delta (Atlas), and Squad Omega (`REFUSE` / `OPEN_RESIDUAL` / `PASS_TO_MASTER`).
- **Intelligence & Self Digestion:**
  - `IntelligenceDigestionService` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\intelligence_digestion\digestion_service.py` and `experiments/pfp/ops/adversary/use_cases/intelligence_digestion/digestion_service.py`) processes active `_intelligence/` queues through crash-safe custody (`omega_intelligence` lifecycle `Collected` -> `Discharged` / `Blocked` / `Quarantined`).
  - `self_digestion.py` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\self_digestion.py`) mines finished run bundles into candidate rules/anti-patterns, accepting a detector onto the host corpus only when it matches every cited observation, implies the predicted outcome wherever it fires, does not fire vacuously on every run, and has `MIN_SUPPORT_RUNS = 2` distinct runs.

---

## 4. Provider Mediation & Zero-Socket LLM Relay

Woland enforces a single mediated route to LLMs so that Python opens **zero ambient HTTP sockets**:
1. **`require_mediated_transport` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py`):** Refuses legacy `OpenRouterTurnExecutor` and `RoutedSeatExecutor` with `LEGACY_SEAT_TRANSPORT_RETIRED`, and rejects unmediated callables with `LLM_PROTOCOL_UNMEDIATED`, requiring `SYMBOL_GAME_PROTOCOL_V2` (`"omega.symbol_game.protocol.v2"`).
2. **`LiveOpenRouterSymbolGameTransport` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\live_openrouter_transport.py`):** Requires an operator-composed `DurableRunGateway` (`CREDENTIALS_BELONG_TO_ACCOUNTED_GATEWAY`), verifies `task_id` + `attempt_id` + `task_input_sha256`, and dispatches via `CompletionService`.
3. **`CompletionService` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\providers\completion.py` & `experiments/pfp/ops/adversary/use_cases/providers/completion.py`):** Executes `admit` -> budget `reserve` -> `record_attempt(..., "Dispatched")` -> transport `dispatch` -> `decode` / `parse` -> `CompletedPendingSettlement` (or `OutcomeUnknown` in `finally` if un-settled).
4. **Zero-Socket `provider_http_file` Relay (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\providers\http.py`):** Serializes secret headers exclusively via the `OMEGA_PROVIDER_SECRET_HEADERS` environment variable to `RustSymbolGameHost.invoke_runtime_with_file("provider_http", payload, file_action="provider_http_file")`, forwarding `pfp_answer_schema = declared_answer_schema(request)` for local envelope digest recomputation (never sent to the vendor). Inside Rust, `omega_symbol_game` routes to `omega_woland::providers::transport::VerifiedHttpClient` (`reqwest::blocking` with `Policy::none()`, pre-send `verified_body`) and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\pfp_gateway.rs` (`PfpSeatExecutor`).

---

## 5. World B vs. World C Reconciliation & Target `woland.exe` Manager

| Aspect | World B (`omega_codex_1` Live Rust & `experiments/pfp/ops/adversary/`) | World C (`C:\Users\a343o\source\repos\anomalon\`) | Target `woland.exe` Manager (`experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md`) |
|---|---|---|---|
| **Core Crate Status** | `omega_woland` & `omega_symbol_game` absent from `code/rust/Cargo.toml`; diagnostic contract lives in `code/rust/core/contracts/enforcement_governance_woland.rs` (`Woland::enforce()` fails closed -> Blackrod) + `code/rust/checks/checks_g08/` & `code/rust/checks/checks_g09/`. | `omega_woland` (`128` files; 3 helper bins `woland_check_gate`, `woland_dialectic`, `woland_gluing_check`) + `omega_symbol_game` (`131` files; `woland_command.rs`, `woland_host.rs`, `woland_support.rs`, `daemon.rs`, `mcp.rs`, `server.rs`). | Consolidate `omega_woland::stage::DeterministicScheduler`, `SwarmSpecializationV1` narrowing, `WF_RESEARCH_PFP`/OEARS/Teamwork orchestration, and `VerifiedHttpClient` + `PfpSeatExecutor` behind one standalone `woland.exe` manager binary. |
| **Known Drift & Defects (`OBS-*`, `CHAL-*`)** | `OBS-02` (`experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py` lines 113–116 uses `json.dumps(..., default=str)` instead of float-refusing canonical JSON); `D-wo_005-1` (`experiments/pfp/plans/rust_ownership_ruling_2026-11-16.md` + broken test path `experiments/pfp/tests/test_rust_ownership_ruling.py` `CHAL-02`/`CHAL-11`); `G4` `WSC-11` (`code/rust/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs` finite check only). | `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\base_swarm\woland_swarm.py` shares the same `json.dumps(..., default=str)` `_digest` pattern; `woland_support` multiplexing creates dynamic dispatch surface drift (`P0_SHARED_SPINE_LOCK.md`). | Separate leaf spec bundle (`omega_retinue_specs`), retire `woland_support` multiplexing in favor of typed `RuntimeRequestV1` (`dispatch_runtime_request_v2`) / `RuntimeOutcomeV2` / `RuntimeRefusalV1`, enforce `omega-canonical-v1` + `rfc8785-jcs`, and preserve `AuthorityEffect: None` + Blackrod/human firewall. |

### Negative Controls Retained
- **`R2`–`R4` In-Prompt vs. Host Enforcement (`experiments/woland/design/00_DESIGN_INDEX.md`, `05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`):** In-prompt LGGR guidance measured `-0.001` delta versus `+0.268` for deterministic host enforcement.
- **No Unverified Empirical Gain:** `self_digestion.py` explicitly documents that replay validates only host-recorded facts and does not show that mined guidance improves live model runs; `WF52` (`0/24` error-free runs) and `WF53` (zero offline delivery delta) remain mandatory negative controls.

### Post-Opposition Engineering Addendum (`OPP-03`, `OPP-04`, `OPP-07`, `OPP-11`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md), four implementation constraints refine the Woland design prior to Phase 2 coding:

1. **Pre-Dispatch vs. Post-Dispatch Budget Ledger Split (`OPP-03`):** `BudgetLedger` and `CompletionService` must separate pre-wire local failures (`PRE_DISPATCH_REFUSED` for import errors, canonicalization refusals, schema errors, and `HOST_BINARY_NOT_FOUND`, which restore reserved budget via `Release` without incrementing `model_calls`) from post-wire outcomes (`POST_DISPATCH_UNKNOWN` after child HTTP dispatch begins, which charges conservatively and suppresses auto-refund).
2. **`enforcement_governance_woland.rs` Wiring (`OPP-07`, `WOL-DEC-02`):** World B `code/rust/core/contracts/enforcement_governance_woland.rs` is invoked by Rust check crates (`checks_g08`, `checks_g09`), with zero Python-to-Rust runtime callers today; bridging runtime calls is deferred to `WOL-DEC-02`.
3. **World C Status, Policy Dedup & Scheduler Merge Scope (`OPP-04`, `WOL-DEC-01`):** All copied World C Woland crates under `code/rust/anomalon/crates_rs/` are `[UNCOMPILED_UNVERIFIED]` in `omega_codex_1`; consolidating the 36 gate-policy YAMLs is tracked as release-cadence decision `WOL-DEC-01`; unifying the `7`-act / `8`-stage / `11-12`-stage schedulers is scoped as research question `RQ-WOL-04` in [PHASE2_RESEARCH_DESIGN.md](../PHASE2_RESEARCH_DESIGN.md).
4. **Targeted `WolandBoutRequestV1` Boundary Contract (`OPP-11`, v0.1 sketch):**

```python
class WolandBoutRequestV1(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    objective: str
    task_key: str
    carrier_context: dict[str, Any]  # allowlist keys only (no nested free-form secrets)
    fixture_mode: bool = True
    max_rounds: int = Field(ge=1)
    terms_ref: str                   # explicit Terms / holds_on binding
```

---

## 6. Claim Hygiene Summary

1. **What this supports:** A source-verified architectural mapping of Woland across World A (`experiments/pfp/ops/adversary/`, `experiments/pfp/pfp/infrastructure/yaml/gates/`), World B (`code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/checks/checks_g08/`, `code/rust/checks/checks_g09/`, `code/rust/runtime/symbol_host_runtime/symbol_host.rs`), `experiments/woland/` (`00_INDEX.md`–`90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`), `education/anomalon/005_oewoland/`, and World C (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\`, `omega_woland`, `omega_symbol_game`), including `SwarmSpecializationV1` narrowing, `22+3+10` gates, Teamwork `v1`–`v4`, research/digestion loops, and zero-socket `provider_http_file` mediation.
2. **What it does not support:** Runtime pass status of Python or Rust test suites (not executed here), compile readiness of `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\` inside `omega_codex_1`, live LLM quality gains, or automated enforcement/promotion authority (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** On the declared inspection **terms**, Woland separates untrusted diagnostic/adversarial orchestration (`OmegaEngineWolandSwarm` / `AdversarySwarm`) from sovereign Rust verification and zero-socket HTTP mediation (`provider_http_file`), while active `OBS-02` digest drift, `D-wo_005-1` crate ownership rulings, and `woland_support` consolidation into `woland.exe` define concrete Phase 2 engineering targets.
4. **Next test needed:** Execute offline `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 -p checks_g09 -p engine_symbol_host_runtime` in `omega_codex_1` and trace `LiveOpenRouterSymbolGameTransport` -> `provider_http_file` against a local mock/fixture `omega_symbol_game` binary without live network spend.

---

## Appendix (2026-12-11): woland_v013, the maintained implementation

**AuthorityEffect:** None. **authorized_by:** null.

Current decision, superseding older descriptions above where they
conflict (older text is preserved as dated observation):
`src/rust/omega_engine/woland_v013/` is the single maintained Rust
implementation of the callable Woland v001–v012 contracts — one
library, one CLI, `--compat v001`–`--compat v012` profiles around
one shared implementation, stdin `{"cmd":...,"body":...}` preserved
per profile. The default contract (no `--compat`) makes every
command callable, takes the v011 template-aware mining route, and
refuses with `row: null`. Per-profile wire differences are preserved
(v001–v004 refusals emit `ok`/`error` only; v005–v012 also emit
`row: null`; v001 and v011 mining each reject the other's input).

- Roadmap through v025, one bounded milestone per version:
  `documentation/07_roadmap_v013_v025.md`.
- OP-18 prototype-oracle vs live Moscow operads review, mismatches
  recorded: `documentation/08_op18_review.md`.
- Moscow source coverage and retirement disposition (retirement is a
  separate later change; nothing is deleted by that document):
  `documentation/09_moscow_coverage_retirement.md`.

`woland_v001`–`woland_v012` remain compatibility oracles and recorded
source versions. `RQ-WOL-04`, `DX1`, `OBS-04`, `OBS-11`, `CHAL-12`,
and `NEXT-W-1` remain OPEN.
