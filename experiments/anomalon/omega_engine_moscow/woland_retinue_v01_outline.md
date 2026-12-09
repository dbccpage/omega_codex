# Woland Retinue Agentic Swarm v0.1 Outline & Target `woland.exe` Architecture

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Observed Commits:** `omega_codex_1@0f84e12180`, `anomalon@5b766e181b8d00f8dcfd88a8e36a2a45ca412497` (`#1790`), `code/rust/anomalon/inventory.tsv` SHA-256 baseline.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This architectural outline has force only on its declared inspection **terms** (`holds_on`: direct read-only inspection of `experiments/woland/` [`00_INDEX.md`, `01_WOLAND_PYTHON_CORE_AND_SWARM.md`, `02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md`, `03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md`, `05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`], `experiments/pfp/ops/adversary/`, `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md`, `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/runtime/symbol_host_runtime/`, `education/anomalon/005_oewoland/`, and `C:\Users\a343o\source\repos\anomalon` [`omega_engine_woland/`, `omega_engine/crates_rs/omega_woland/`, `omega_engine/crates_rs/omega_symbol_game/`, `omega_engine/crates_rs/omega_symbol_game_runtime/`]; `supplies_terms`: a grounded v0.1 outline of the Woland Retinue Swarm and a target standalone `woland.exe` Rust manager design — all World C Rust capabilities carry `[UNCOMPILED_UNVERIFIED]` posture in `omega_codex_1` until compiled and tested under `code/rust/`). Prose carries zero enforcement authority; operational safety holds only in compiled Rust and checked test suites.

---

## 1. Current Split Across Worlds B and C (Grounded Disk Reality)

Today, Woland's runtime, CLI, and contract enforcement are split across multiple crates and Python packages rather than unified inside a single `woland.exe` manager binary:

| Layer / Surface | World C (`C:\Users\a343o\source\repos\anomalon`) | World B (`omega_codex_1` Live `code/rust/` & `experiments/pfp/`) |
|---|---|---|
| **Rust Swarm Library & Narrow Binaries** | `[UNCOMPILED_UNVERIFIED]` in `omega_codex_1`: `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\Cargo.toml` lists `omega_woland` (`128` files) as a library plus **3 narrow helper binaries** (`omega_woland\src\bin\woland_check_gate.rs`, `woland_dialectic.rs`, `woland_gluing_check.rs`), containing `stage/`, `providers/`, `research_loop/`, `specialization.rs`, `council.rs`, `primary_gates.rs`, `intergates.rs`, `pfp_gateway.rs`, `teamwork/`, and `oewas_oeeis_bridge.rs`. | `omega_woland` (`[EXTERNAL_ANOMALON]`) is **absent** from `code/rust/Cargo.toml` (copied unwired to `code/rust/anomalon/crates_rs/omega_woland/`). Contract boundary lives in `code/rust/core/contracts/enforcement_governance_woland.rs` (`DiagnosticFunctor`, `InspectionOutcome`, `ObstructionFinding`, `WolandRecommendation`, `Woland::enforce()` failing closed to Blackrod) + `code/rust/checks/checks_g08/` (`6` tests) + `code/rust/checks/checks_g09/` (`test_woland_seat_cover_proposal.rs`), with **zero Python-to-Rust runtime callers** today (`WOL-DEC-02`). |
| **Rust Host Binary & Multiplexed Dispatchers** | `[UNCOMPILED_UNVERIFIED]` in `omega_codex_1`: `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\` (`131` files) defines `omega_symbol_game woland run-bout` (`src/woland_command.rs`), `src/woland_host.rs`, `src/woland_support.rs` (multiplexing `scheduler_start`, `scheduler_advance`, `routing_key`, `routing_cost`, etc.), `src/daemon.rs`, `src/mcp.rs`, `src/server.rs`, and `src/invoke.rs` (`RUNTIME_ACTIONS`), backed by `omega_symbol_game_runtime` (`80` files, binary `symgam`). | `code/rust/runtime/symbol_host_runtime/` (`engine_symbol_host_runtime`, `72` `.rs` files: `symbol_host.rs`, `pfp_task_turn.rs`, `pfp_gate/`, `prompt_artifact.rs`, `driver.rs`, `operad.rs`, `operand.rs`, `immune_fence.rs`, `lean_verify.rs`, `rewriting/`, `stabilizer/`) acts as the live Symbol Host binary, alongside `code/rust/runtime/pipelines/`, `code/rust/runtime/state/`, `code/rust/runtime/lifts/`, and `code/rust/protocol/obstruction_transfer/`. |
| **Python Orchestration & Retinue Definitions** | `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\` (`entrypoints/cli.py`, `runtime.py`, `use_cases/base_swarm/woland_swarm.py`, `use_cases/base_swarm/specializations.py`, `use_cases/teamwork/`, `use_cases/research/`, `use_cases/researcher/`, `use_cases/intelligence_digestion/`, `use_cases/self_digestion.py`, `the_master_and_margarita/`). | `experiments/pfp/ops/adversary/` (`144` files: `AdversarySwarm`, `AdversarySpineV1`, `SwarmSpecializationV1`, `PortName`, `act_helpers.py`, `estate_ports.py`) and `experiments/pfp/code/rust/core_adversary/` (deposited isolated workspace). |

---

## 2. Woland Retinue v0.1 Outline: Personas, `22+3+10` Gates, and 7-Act `OmegaEngineWolandSwarm`

### 2.1 Persona Roster & Retinue Gates (`the_master_and_margarita/`)

Grounded in `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md` and `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\the_master_and_margarita\`:

1. **Persona-Operator-Verifier Separation (`AuthorityEffect: None`):**
   - `operator_registry.yaml` and `persona_registry.yaml` decouple literary character voices from canonical operators (`E_hygiene`, `E_structural_critic`, `E_divergent_proposer`, `E_terminal`).
   - **26 Persona Files (`wolands_retinue/`):** **22 primary active seats** (`hella`, `azazello`, `natasha`, `yaroslava`, `begemot`, `jeremy`, `koroviev`, `annushka`, `polina`, `bengalsky`, `stravinsky`, `liudmila`, `levy_matvei`, `aphranius`, `pontius_pilate`, `mark_ratslayer`, `yeshua`, `margarita`, `abadonna`, `master`, `woland`, `bezdomny`), **3 inactive anti-pattern exemplars** (`berlioz.md`, `nikanor_bosoy.md`, `aloisy_mogarych.md`), and **1 closing framing doc** (`professor_verdict.md`).
   - **Routing Tiers (`config/seat_routing_v1.yaml`, `retinue_schedules.yaml`):** Seats partition into `strong` (`9` seats), `cheap` (`9` seats), `deterministic` (`5` seats: `Hella`, `Abadonna`, `Natasha`, `Levy Matvei`, `Aphranius`), and `inactive` (`3`), with `6` non-disableable anchor seats (`hella`, `azazello`, `jeremy`, `koroviev`, `woland`, `bezdomny`) across `blind` (`quorum3_blind`, `full_blind`, `all_once_blind`) and `chain` schedules.
2. **22 Primary + 3 Empirical + 10 Intergates (`primary_gates.rs`, `intergates.rs`):**
   - **22 Primary Gates (`PFP-01-HELLA` .. `PFP-22-RATSLAYER`):** Cover syntax/Prime-000 gating (`01`), LGGR nocebo (`02`), Class $\Lambda$ licensed lifts (`03`), complexity ceilings `|V|<=64, |E|<=128, round<=10` (`04`), float annihilation (`05`), exact rational `Phi1`/`Gamma2` (`06`), Lean 4 `import Init` / zero-`sorry` (`07`), antibody persistence (`08`), WDP anti-hype demarcation (`09`), boundary sign flips (`10`), Stravinsky Class `M` quarantine (`11`), anti-cowardice/anti-mock (`12`), terminal seal (`13`), lossless snapshot (`14`), bare-metal evidence (`15`), crisis fallback (`16`), `>95%` overconfidence probe / `RETURN_THE_GAUGE` (`17`), punchlist totality (`18`), SHA-256 custody (`19`), async child-process zero-false-green (`20`), non-destructive truth repair (`21`), and hardware timeout/memory executioner (`22`).
   - **3 Empirical Benchmark Gates (`PFP-EMP-GATE-001..003`):** Batched MSS-N legend token amortization, role-segregated wire prompt injection containment, and egglog equational span preservation.
   - **10 Intergates (`PFP-IG-01-FLOW-BAND` .. `PFP-IG-10-TERMINAL-REALITY-TETHER`):** Regulate *transitions* between gates (`PASS`, `HOLD`, `BLOCKED`, or `DIVERTED` to `PFP-11-STRAVINSKY` via `CurvatureObstruction`), enforcing flow hysteresis `[0.8, 1.2]`, KL surprise `[0.15, 3.5]`, anti-cowardice, reversible exploration, false-urgency stripping, multi-seed consensus audits, 1-to-1 exploit-countermeasure binding, and 4-part Claim Hygiene headers (`cogwar_shield.py`).

### 2.2 Seven-Act `OmegaEngineWolandSwarm` & `SwarmSpecializationV1` Narrowing

Grounded in `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\base_swarm\woland_swarm.py`, `use_cases\base_swarm\specializations.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\specialization.rs`, and `experiments/pfp/ops/adversary/domain/specialization.py`:

1. **One Base Swarm + Narrowing-Only Specializations:**
   - Every domain specialization derives from `WOLAND_BASE_SPECIALIZATION_V1` (`WOLAND_ANCESTOR = "omega.woland.swarm.v1"`, `WOLAND_SKILL = "/woland"`, `ACTS = ("I", "II", "III", "IV", "V", "VI", "VII")`) in Python and is verified in Rust (`omega_woland::specialization::SwarmSpecialization::validate_within`) before construction.
   - **Closed 11 `PortName`s:** `WolandRuntime` (`woland_runtime` / `adversary_runtime`), `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`.
   - **Closed 7 `RoutingTerminal`s:** `CheckPassed`, `RequiresLift`, `Repair`, `Refusal`, `NoRule`, `BudgetUnknown`, `Refused`.
   - **Workload Profiles (`specializations.py`):** Domain workloads are immutable narrowing profiles (`RESEARCH_PROFILE_V01`, `RESEARCHER_PROFILE_V01`, `COGNITIVE_OPERATIONS_PROFILE_V01`, `SWARM_DEVELOPER_PROFILE_V01`, `SOFTWARE_DEVELOPMENT_PROFILE_V01`, `PROJECT_MANAGEMENT_PROFILE_V01`, `TEAMWORK_PREVIEW_PROFILE_V01`, plus the two explicit swarm subclasses `OmegaEngineGoverningCouncilsSwarm` and `OmegaEnginePaperReviewSwarm`). A child may only narrow ports, terminals, and `BudgetDefaults` (`1 <= max_rounds <= 10`, `compute_budget >= 1`, `max_cost_microusd >= 0`, where `0` disables paid dispatch).
2. **Seven-Act `WolandSpineV1` Circuit (`woland_swarm.py` & `adversary_swarm.py`):**
   - `WolandSpineV1` binds `8` typed ports (`BoutExecutionPort`, `CodaEvaluationPort`, `LggrGluingPort`, `ImmuneAntibodyPort`, `PromptGenealogyPort`, `AntiSkillGatePort`, `SgtTurnPort`, `EnvelopeStorePort`) plus `extra_probes`.
   - Requires bound `CLEAR` at `PRE_DISPATCH`, executes the native 7-act bout (`Act I` exact rational carrier -> `Act II` `ObstructionMeasurementV1` -> `Act IV` cochain-preserving lift -> `Act V` structured critique -> `Act VII` joint zero + digest-bound `ACCEPTED` checker verdict), screens at `PRE_SEAL`, emits an SGT trace turn (`omega.woland.sgt-bout-turn.v1`), composts blockers into EIS strictly as `CANDIDATE` antibodies, records PCIV genealogy, and preserves failing estate calls as typed `estate_residuals` without altering the verified bout outcome.

---

## 3. Target `woland.exe` Standalone Manager Architecture (Six Consolidation Pillars)

Following `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` and `SPEC.md` §3.3, the target `woland.exe` (or equivalent standalone Rust manager binary) consolidates the current split across `omega_woland`, `omega_symbol_game`, and `omega_engine_woland` into **six architectural pillars** without altering `AuthorityEffect: None`:

```text
+======================================================================================+
| Thin Python SDK / CLI / IDE Callers (AuthorityEffect: None; Zero LLM Sockets)        |
|  - omega_engine_woland / experiments/pfp/ops/adversary (SwarmSpecializationV1)       |
|  - omega_engine_pfp / omega_engine_cognitive_operations / omega_engine_operads       |
+==========================================+===========================================+
                                           |
            OEOS Single Seam (RustSymbolGameHost -> RuntimeRequestV2 / --mcp)
            [omega-canonical-v1 + RFC 8785 JCS; NO woland_support multiplexing]
                                           v
+======================================================================================+
| TARGET STANDALONE RUST MANAGER: woland.exe                                           |
|                                                                                      |
|  [1] Single Sovereign State Machine & Scheduler                                      |
|      omega_woland::stage::DeterministicScheduler (max_parallelism == 1)              |
|      + SwarmSpecialization validation + unified WF_RESEARCH_PFP / OEARS / Teamwork   |
|                                                                                      |
|  [2] Dedicated Leaf Spec Bundle (omega_retinue_specs)                                |
|      36 gate YAMLs (22 primary + 3 empirical + 10 intergates + gate_register.yaml)   |
|      + 26 personas + 11/20 stages/modes + type_register                              |
|      (decoupled from omega_contracts/build.rs to prevent full-workspace rebuilds)    |
|                                                                                      |
|  [3] Unified Typed Command / Daemon / MCP Surface                                    |
|      RuntimeRequestV2 / RuntimeOutcomeV2 / RuntimeRefusalV1 + build-generated        |
|      per-action JSON Schemas (retiring woland_support multiplexing & mcp.rs generic) |
|                                                                                      |
|  [4] Sole Provider Relay & Never-Reset BudgetLedger                                  |
|      omega_woland::providers::VerifiedHttpClient (reqwest + Policy::none)            |
|      + PfpSeatExecutor + PreparedTaskTurn + provider_http + BudgetLedger             |
|      (Pending -> Settled | Reconciled | Released; increments model_calls on release) |
|                                                                                      |
|  [5] Consolidated Estate Ports                                                       |
|      1 EIS (omega_epistemic_immune_system) + Operads (omega_operads / pfp_operads)   |
|      + PCIV (omega_prompt_civilization) + WDP/LGGR + Fail-Closed omega_sandbox       |
|                                                                                      |
|  [6] Non-Authority & Human Promotion Firewall                                        |
|      AuthorityEffect: None | Stage10Response.authorized_by: Literal[None]            |
|      Woland::enforce() fails closed -> Blackrod / HumanAdmissionApplierV1            |
+======================================================================================+
```

### Pillar-by-Pillar Target Design

1. **Pillar 1 — Single Sovereign State Machine & Scheduler *(Research Hypothesis `RQ-WOL-04`, Not Assumed Feasible — `OPP-04`)*:**
   - Investigates whether the three coexisting research/orchestration stacks (`WF_RESEARCH_PFP` in `omega_woland::research_loop`, `OEARS` `OearsJob` in `omega_woland::oears_job`, and `TeamworkRun` in `omega_woland::teamwork`) can converge behind one parametric Rust scheduler (`omega_woland::stage::DeterministicScheduler`, `max_parallelism == 1`) without losing per-stack intergate hysteresis across `7-act` vs `8-stage` vs `11/12-stage` state machines (explicitly falsified in `PHASE2_RESEARCH_DESIGN.md` `RQ-WOL-04` rather than assumed clean).
   - Retires Python-side `*_bout_use_case.py` duplication, removes `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py` line `1242` import-time `wire_research_protocols()` side effects, and replaces `DualWitnessCertificate.receipt_hash()` `blake3 -> sha256` silent fallback with fail-closed hashing.
2. **Pillar 2 — Dedicated Leaf Spec Bundle (`omega_retinue_specs`, Open Release Decision `WOL-DEC-01` — `OPP-04`):**
   - Evaluates extracting the `36` gate `.yaml` files (`22` primary + `3` empirical + `10` intergates + `gate_register.yaml`) currently duplicated byte-identically between `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\the_master_and_margarita\gates\` and `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\yaml\gates\`, `scene_plans\teamwork_retinue_order_v1.json`, `type_register\` (`12` name collisions), and `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift into a declarative leaf crate `omega_retinue_specs`.
   - **Open Cadence Checkpoint (`WOL-DEC-01`):** Byte-identity at `5b766e18` does not imply identical release cadence between Woland retinue authoring and PFP infra; Phase 2 must choose between unifying both sets into `omega_retinue_specs` vs maintaining PFP versioned snapshots generated from Woland.
   - **Rebuild Boundary Constraint:** Never attach prompt, persona, or gate YAML `include_bytes!` watches to `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_contracts\build.rs` (lines `30`–`35` and `66`–`97` sit upstream of `omega_certifiers`, `omega_state`, `omega_context_verify`, `omega_mub`, and `omega_id_run`).
3. **Pillar 3 — Unified Typed Command, Daemon, and MCP Surface *(Greenfield v0.1 Contract Design — `OPP-04`, `OPP-11`)*:**
   - Because `RuntimeRequestV2` is currently `[MISSING_SOURCE_SYMBOL]` on disk, this pillar is explicitly classified as a **greenfield v0.1 contract charter**, not an existing-code refactor:
     ```rust
     // Target v0.1 Contract Sketch (AuthorityEffect: None; greenfield in Phase 2)
     pub struct RuntimeRequestV2 {
         pub schema_version: &'static str, // "omega.runtime_request.v2"
         pub action: RuntimeActionV2,      // RunBout | ValidateSpec | ProviderHttp | CheckTaskTurn | RoutingCost
         pub request_id_sha256: String,
         pub binary_sha256_expected: String,
         pub specialization: SwarmSpecializationId,
         pub payload_canonical: CanonicalJsonValue, // no floats (`omega-canonical-v1`)
     }
     pub enum RuntimeOutcomeV2 {
         Completed { outcome_sha256: String, result: CanonicalJsonValue, authority_effect: &'static str /* "None" */ },
         Refused(RuntimeRefusalV1),
     }
     ```
   - Aims to retire multiplexed `woland_support.rs`, `woland_host.rs`, `woland_command.rs`, `invoke\woland_domain.rs`, and `mcp.rs` generic `{"type": "object"}` schemas, while converging the `4` canonical JSON profiles onto **`omega-canonical-v1`** + **`rfc8785-jcs`**.
4. **Pillar 4 — Sole Provider Relay & Split-Phase Pre/Post-Dispatch `BudgetLedger` (`OPP-03`):**
   - Routes every outbound LLM HTTP call exclusively through `omega_woland::providers::VerifiedHttpClient` (`reqwest::blocking`, `Policy::none()`, pre-send `verified_body`, `MAX_REPLY_BYTES = 1 MiB`) and `PfpSeatExecutor` (`PreparedTaskTurn`), fed by Python's single accounted adapter (`CompletionService` + `LiveOpenRouterSymbolGameTransport` -> `provider_http_file`, once `live_openrouter_transport.py:9` import drift is repaired) and `ModelRegistry` (`model_registry_v1.json`), retiring legacy `OearsLlmGateway`, `OpenRouterBackend`, `SakanaOpenRouterAdapter`, `OpenRouterTurnExecutor`, and `RoutedSeatExecutor`.
   - **Pre-Wire vs. Post-Wire Ledger Separation (`OPP-03`):** Separates local pre-wire refusals (`PRE_DISPATCH_REFUSED`: missing import, binary missing, capability rejection -> **zero micro-USD charge**, recorded in a dedicated preflight refusal counter) from `BudgetLedger` post-reservation states (`Pending -> Settled | Reconciled | Released`), where `Release` returns reservation on host abort prior to wire socket write and `Reconcile` (`OutcomeUnknown`) charges worst-case reservation strictly on post-wire timeouts/crashes.
5. **Pillar 5 — Consolidated Estate Ports:**
   - Consolidate the `4` immune engines onto `omega_epistemic_immune_system` (`TwoSignalDangerGate`, `ThymusGate`, `BigRational` Hill `1..=16`, 129-bit `BigUint` `TregSupervisor`, retiring Signal-2-alone `DEFENSIVE_LOCKDOWN` in `pfp_turn_loop.rs` and `HOLD_OR_REPAIR` in `pfp_immune::handle_decide`), connect `omega_operads` / `pfp_operads` (`48/48` families) + `omega_prompt_civilization` + `omega_wdp` / `lggr_evaluation` behind clean `WolandSpineV1` ports, and keep `omega_sandbox` fail-closed (`IsolationUnavailable` on POSIX, and on World B Windows until Restricted Token + AppContainer/ACL/handle/network policy is ported and verified).
   - Keep `omega_context_verify` as a separate zero-`reqwest`, empty-environment replay verifier (`command.env_clear()`).
6. **Pillar 6 — Non-Authority & Human Promotion Firewall:**
   - Maintain `AuthorityEffect: None` on every `woland.exe` outcome, receipt, and intergate decision.
   - Enforce `Stage10Response.authorized_by: Literal[None]`, `AuthorizedBy::None`, `CODA_GTLA-T9`, `AuthorityCeiling::TestOnly`, and `code/rust/core/contracts/enforcement_governance_woland.rs` (`DiagnosticFunctor` emits `WolandRecommendation::ReferToBlackrod`, while `Woland::enforce()` always returns `Err(GovernanceError)`). Human promotion (`HumanAdmissionApplierV1`) remains strictly external and offline.

---

## 4. Claim Hygiene Summary

1. **What this supports:** A disk-grounded v0.1 architectural outline of the Woland Retinue (`22+3+1` personas, `22+3+10` gates, 7-act `OmegaEngineWolandSwarm`, `SwarmSpecializationV1` narrowing) and a 6-pillar target architecture for a unified `woland.exe` Rust manager traced directly to `experiments/woland/`, `code/rust/core/contracts/enforcement_governance_woland.rs`, `experiments/pfp/ops/adversary/`, `omega_woland`, `omega_symbol_game`, and `omega_engine_woland`.
2. **What it does not support:** That `woland.exe` or `omega_retinue_specs` already exists as a compiled binary in `omega_codex_1` or `anomalon`, that `omega_woland` compiles in `omega_codex_1` (`code/rust/anomalon/` is unwired in Phase 1), or that multi-seat retinue deliberation by itself produces error-free answers (`WF52` `0/24` error-free runs, `R2`–`R4` `-0.001` in-prompt vs `+0.268` host enforcement).
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, the current multi-crate/multi-adapter Woland implementation across World B (`code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/runtime/symbol_host_runtime/`, `experiments/pfp/ops/adversary/`) and World C (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\`, `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\`) maps cleanly onto the 6-pillar `woland.exe` consolidation design while keeping `AuthorityEffect: None` and fail-closed Blackrod/human promotion boundaries intact.
4. **Next test needed:** Execute offline `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 -p checks_g09 -p engine_symbol_host_runtime` in World B and `cargo test --offline` on `omega_woland` and `omega_symbol_game` in World C (under single-active-build serialization) before Phase 2 refactoring begins.
