# 01 — Woland Python Core, Base Swarm, Residual Algebra & Estate Adapters

> **AuthorityEffect:** `None`
> **Source Baseline:** `anomalon` `main` @ `ea049b0a` (`anomalon_remote/omega_engine_woland/`) + `[LOCAL_WIP]` diff from `ac437050` + dirty tree (`omega_engine_woland/profile/operating_profile.py`)
> **Scope & Partition:** **237** files covered in this document + **138** files in [02 — Woland Retinue, Gates & Teamwork](./02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md) = **375** M1-scoped Python core, swarm, domain, profile, infrastructure, documentation, tool, and entrypoint files (out of 938 total files in `omega_engine_woland`; excluding `providers/`, `research*`, `intelligence_digestion/`, `experiments/`, `tests/`, `evidence/`, `_fixtures/`).

---

## 1. Architectural & Dependency Map

`omega_engine_woland` is the Python orchestration, policy-wiring, and typed-boundary shell of the Woland Swarm. Its stated architectural invariant across `omega_engine_woland/context.md`, `omega_engine_woland/runtime.py`, and `omega_engine_woland/domain/domain_laws.py` is **sovereign Rust delegation with `AuthorityEffect: None`**: Python shapes requests, enforces exact-type wire boundaries, persists content-addressed receipts, and translates native JSON replies, while actual scheduling, residual valuation (`Phi1`, `Gamma2`), F2 coboundary solving, prompt geometry projections, and descent-gate verification execute in compiled Rust (`woland_domain`, `woland_support`, `omega_symbol_game`, `omega_sheaf_theory`, `omega_homology`).

```text
  +-------------------------------------------------------------------------+
  | Entrypoints & Controllers                                               |
  |  cli.py (1107L) · pfp_workflows_cli.py · report_operation_cli.py        |
  |  soviet_gate_cli.py · controllers/woland_controller.py                  |
  |  controllers/woland_bout_controller.py                                  |
  +-----------------------------------+-------------------------------------+
                                      |
                                      v
  +-------------------------------------------------------------------------+
  | Composition Root: runtime.py (1242L)                                    |
  |  - NativeHostScheduler (scheduler_start / scheduler_advance -> Rust)    |
  |  - require_mediated_transport (protocol.v2 only; refuses legacy seats)  |
  |  - build_woland_spine (10 of 11 distinct PortName values; refuses injection)|
  |  - build_woland_swarm (enforces SwarmSpecializationV1 + WORKLOAD_PROFILES)|
  |  - wire_research_protocols() executed at module import (line 1242)      |
  +-----------------------------------+-------------------------------------+
                                      |
          +---------------------------+---------------------------+
          v                                                       v
  +---------------------------------------+   +-----------------------------+
  | Base Swarm & Specializations          |   | Application Use Cases       |
  |  OmegaEngineWolandSwarm (base_swarm/) |   |  bout_service.py            |
  |  - 2 exempt subclasses only:          |   |  run_graph.py · yardstick.py|
  |    OmegaEngineGoverningCouncilsSwarm  |   |  multi_round_critique_service|
  |    OmegaEnginePaperReviewSwarm        |   |  anti_skill_predispatch.py  |
  |  - specialization.py (narrowing-only) |   |  scenes/woland_bout_use_case|
  +-------------------+-------------------+   +--------------+--------------+
                      |                                      |
                      +------------------+-------------------+
                                         |
                                         v
  +-------------------------------------------------------------------------+
  | Pure Domain Kernel (omega_engine_woland/domain/)                        |
  |  - models.py · topology.py · evidence.py · packets.py · run.py          |
  |  - residual_algebra/ (22 character operators, 18 personas, boundary)    |
  |  - debate/hella.py (1444L JCS + SHA-256) · debate/koroviev.py           |
  |  - projection.py · graph_task.py · omc_intake.py · native_gate_check.py |
  |  - role_directives.py · prompt_family.py · swarm_triangle.py            |
  +-----------------------------------+-------------------------------------+
                                      |
                                      v
  +-------------------------------------------------------------------------+
  | Infrastructure & 9-Estate Adapters (omega_engine_woland/infrastructure/)|
  |  - native.py / native_bout.py -> OEOS RustSymbolGameHost                |
  |  - estates/: oeeis_immune.py, oewas_*anti_skill.py, coda_lggr.py,       |
  |    prompt_civ_genealogy.py, native_immune_screen.py, stage_sgt.py       |
  |  - coda_adapter.py (1147L) · cochain_adapter.py · projection_adapter.py |
  |  - prompt_geometry.py · prompt_family_binder.py · session_acset.py      |
  |  - typed_operad.py · pfp_staged_operad.py · wire_contracts.py           |
  +-----------------------------------+-------------------------------------+
                                      |
                                      v
  +-------------------------------------------------------------------------+
  | Rust Native Owners (external to M1 python scope)                        |
  |  woland_domain · woland_support · omega_symbol_game · omega_woland      |
  +-------------------------------------------------------------------------+
```

### Dependency & Layer Boundaries

- **Top-level package hook (`omega_engine_woland/__init__.py`)**: Registers `FilesystemSourceFileReaderAdapter` and `DefaultNativeOperationPort` into `domain/ports.py` and `domain/native.py` singletons at package import time, using `_EXPORTS` lazy attribute loading for public entrypoints (`runtime`, `replay`, `cli`).
- **Retired Python Fallbacks**: In `runtime.py`, `build_woland_spine` (`runtime.py:655-777`) raises `WOLAND_PYTHON_BOUT_RETIRED` (`runtime.py:715-719`) if `turn_executor` or `candidate_checker` is injected, while `require_mediated_transport` (`runtime.py:116-132`) refuses `OpenRouterTurnExecutor` and `RoutedSeatExecutor` with `LEGACY_SEAT_TRANSPORT_RETIRED` and enforces `omega.symbol_game.protocol.v2` (`LLM_PROTOCOL_UNMEDIATED`). Separately, `use_cases/bout_service.py` (`WolandSwarmService`) refuses a missing native bout executor with `WOLAND_NATIVE_EXECUTION_UNBOUND` (`bout_service.py:463-470`, noting the Python fallback bout was retired on 2026-10-27). Likewise, `infrastructure/coda_adapter.py` refuses `force_python=True` with `PYTHON_PHI1_PATH_RETIRED`, and `domain/residual_algebra/licensing_boundary.py` retires Python-side `ObstructionValuator`.
- **Inward Dependency Hygiene**: Domain packages (`domain/`) import only stdlib, `pydantic`, and `omega_engine_operations.domain.rop.result` (`Result`/`Ok`/`Err`/`Refusal`), plus narrow Rust FFI invocation hooks via `domain/native.py` and `domain/domain_laws.py`. One notable breach is `use_cases/act_helpers.py` importing directly from `omega_engine_pfp.workflows.families.*` and `omega_engine_prompt_civilization.*` instead of going strictly through `domain/estate_ports.py`.

---

## 2. Subsystem-by-Subsystem Deep Notes

### 2.1 Top-Level Composition Root, Replay & Lifecycle (`runtime.py`, `replay.py`, `replay_evidence.py`, `eis_runtime.py`)

- **`omega_engine_woland/runtime.py` (1242 lines)**: Serves as the central DI container and wiring factory.
  - `NativeHostScheduler` delegates `scheduler_start` and `scheduler_advance` strictly to Rust `woland_support`, raising `NativeSchedulerUnavailable` rather than falling back to a Python loop.
  - `require_mediated_transport` (`runtime.py:116-132`) enforces `omega.symbol_game.protocol.v2` (`LLM_PROTOCOL_UNMEDIATED`), refusing `OpenRouterTurnExecutor` and `RoutedSeatExecutor` with `LEGACY_SEAT_TRANSPORT_RETIRED`.
  - `build_woland_spine` (`runtime.py:655-777`) refuses injected `turn_executor` / `candidate_checker` (`WOLAND_PYTHON_BOUT_RETIRED` at `runtime.py:715-719`) and wires 10 of the 11 distinct `PortName` ports (`runtime.py:738-753`: `NATIVE_BOUT`, `CODA_EVALUATION`, `LGGR_GLUING`, `IMMUNE_ANTIBODIES`, `PROMPT_GENEALOGY`, `OEWAS_ANTI_SKILL`, `SGT_EMISSION`, `ENVELOPE_STORE`, `WOLAND_RUNTIME`, `SEAT_TRANSPORT`), leaving `OEOP_LEARNING`/`OEWAS_LEARNING` unwired in `ports`. Note `PortName` (`domain/specialization.py:61-76`) defines 13 enum members across 11 distinct string values because `OEWAS_LEARNING` and `OEWAS_ANTI_SKILL` alias `"oeop_learning"` and `"oeop_anti_skill"`.
  - `build_woland_swarm` validates caller-supplied `SwarmSpecializationV1` using native `check_specialization` (`infrastructure/specialization_check.py`) and checks compliance against the 13 `WORKLOAD_PROFILES_V01`.
  - **Side-effect at import**: Line 1242 unconditionally calls `wire_research_protocols()` upon importing `runtime.py`.
- **`omega_engine_woland/replay.py` & `replay_evidence.py`**: Implements offline deterministic replay (`verify_bout_replay` -> `ReplayVerificationReportV1`). It avoids trusting stored pass/fail claims by recomputing SHA-256 digests of raw inputs/outputs, validating PFP task/template/raw-reply bindings, generating `difflib.unified_diff` receipts, re-running `DiffOracleCandidateChecker` freshly, verifying `CemeteryHeadstoneV1` records in `cemetery/<cand_id>_<run_key>.headstone.json`, checking `uts.jsonl`, and recomputing `content_addressed_receipt_id`.
- **`omega_engine_woland/eis_runtime.py`**: Small factory (`build_adversary_runtime`) building a `SimpleNamespace` bundle for Act III epistemic immune screening; imported mid-file inside `runtime.py` (line 553).

### 2.2 Base Swarm & Narrowing-Only Specialization (`use_cases/base_swarm/`, `domain/specialization.py`, `controllers/`)

- **`OmegaEngineWolandSwarm` (`use_cases/base_swarm/woland_swarm.py`)**: Enforces the single-base-class rule documented in `context.md`: every swarm specializes `OmegaEngineWolandSwarm` via narrowing-only `SwarmSpecializationV1` (`domain/specialization.py`).
  - **Bout Execution Pipeline (`run_bout`)**:
    1. Budget check & live paid cap verification (`BudgetDefaultsV1`).
    2. Pre-dispatch anti-skill gate (`require_pre_dispatch_clear` on `PRE_DISPATCH`).
    3. Prompt genome custody check (`ensure_caller_prompt_genome`).
    4. Input cognitive screening (`_screen_bout`).
    5. Council notice pre-snapshot (`_notice_before`).
    6. Native 7-act execution (`spine.bout.execute_bout`).
    7. `PRE_SEAL` OEWAS `AntiSkillDecisionV1` verification.
    8. SGT emission (`StageSgtAdapter`), OEEIS candidate recording (`OeeisImmuneAdapter.record_candidates`), Prompt Civilization genealogy & custody checks (`record_lineage`, `check_custody`), and council notice diff emission (`_notice_after`).
  - Also hosts `evaluate_coda`, `evaluate_lggr`, `run_research_envelope`, and `bind_woland`.
- **Two Exempt Subclasses (`use_cases/base_swarm/specializations.py`)**: `OmegaEngineGoverningCouncilsSwarm` and `OmegaEnginePaperReviewSwarm` are the only Python subclasses allowed by policy, paired with `WORKLOAD_PROFILES_V01` (13 workload profiles) and `SWARM_TYPE_PROFILES`.
- **Specialization Algebra (`domain/specialization.py`)**: `specialize(base, override)` validates narrowing-only semantics (forbids raising budgets, widening `ROUTING_TERMINALS`, or dropping required stages). `ROUTING_TERMINALS` is closed to 7 members matching Rust `omega_types::routing::RoutingTerminal`.
  - **Transition Alias**: `PortName.OEWAS_LEARNING` and `PortName.OEWAS_ANTI_SKILL` remain Python `Enum` aliases pointing to `"oeop_learning"` and `"oeop_anti_skill"`.
- **Controllers (`controllers/woland_controller.py`, `woland_bout_controller.py`)**: Thin orchestration layer (`WolandSwarmController` for `run_bout`/`run_graph`; `WolandBoutController` for `route_inventory`, `_apply_scene_descent_gate`, `evaluate_descent_gate`, `run_obstruction_to_repair_cycle`, `run_scene`, `run_all`).

### 2.3 Residual Algebra, Debate Falsification & Finite Triangle Witnesses

- **Residual Algebra (`domain/residual_algebra/`)**:
  - `character_operators.py` (337L): Defines 22 `_OPERATOR_SPECS` mapped deterministically into `ResidualTypedPackage` (Stage 2 `pure_transform` strictly `Phi`-blind; Stage 3 `observation_maps` extracting `Residual1Cochain`).
  - `dialogue_personas.py` (165L) & `dialogue_synthesizer.py`: Holds 18 `PERSONA_PROMPTS` with `render_offline_dialogue` fallback for dry/offline testing; `DialogueProvider` delegates live synthesis to injected PFP-accounted providers (`infrastructure/dialogue/providers.py`).
  - `licensing_boundary.py` & `residual_sorts.py`: `ObstructionValuator` is retired (`require_rust_functional`). `ValuationReceipt._classes()`, `LicensingBoundary.propose_token()`, `Residual1Cochain.is_exact()`, and `Residual.absorb()` all marshal inputs to Rust `woland_domain` via `domain_laws.domain_value`.
- **Debate Falsification (`domain/debate/hella.py` 1444L, `koroviev.py` 123L)**:
  - `hella.py` implements an extraordinarily strict, number-free RFC-8785-inspired JCS parser/canonicalizer (`parse_strict_jcs_bytes`, `canonical_jcs_bytes`) with domain-separated SHA-256 commitments (`domain_separated_envelope_sha256`) across 10 explicit schema tags (`omega.woland.factor-witness.v1`, `omega.woland.parity-solution-witness.v1`, `omega.woland.descent-conjunction-witness.v1`, `omega.woland.abstention-receipt.v1`, `omega.woland.obstruction-repair-progress.v1`, `omega.woland.report-descent-input.v1`, `omega.woland.parity-system-input.v1`, `omega.woland.allowed-channel.v1`, `omega.woland.descent-request-commitment.v1`, `omega.woland.semantic-task-input.v1`) backing Rust `descent_gate_evaluate` and `descent_gate_repair_cycle`.
  - `HellaDebateRole.evaluate_candidate_patch` explicitly drops boolean `host_danger_signal` parameters in favor of typed `ThymusGate` + `compile_safe_pattern` screening and optional `CandidateCheckerPort`, while `screen_summary_collapse` delegates to Rust.
  - `KorovievDebateRole` (`koroviev.py`) emits `KorovievProsecutionV1` by delegating AST scans to `scan_candidate_ast_for_anti_skills`.
- **Circuit & Triangle Controls (`domain/circuit.py`, `domain/swarm_triangle.py`)**:
  - `circuit.py` defines `WolandGateReceiptV1`, `WolandSevenActCircuit`, `OrderSensitivityDetectorV1` (`JUDGE_ORDER_UNSTABLE` invariance detector across judge seat permutations), and `WolandExecutionEngineV1`. *Smell*: `DebateJudgePairV1` (a mock/test helper) resides directly in production `domain/circuit.py`.
  - `swarm_triangle.py` implements the finite 8-row binary triangle certificate evaluator (`equality` vs `twist` vs `solvable_path` cohomological cycle check) shared across seat-cover correspondence tests and `tools/seat_cover_correspondence.py`.

### 2.4 Carrier Models, Projection, Graph Tasks, Role Directives & Native Gate Schemas

- **Core Value Objects (`domain/models.py`, `topology.py`, `evidence.py`, `packets.py`, `run.py`, `legacy_bout_wire.py`)**:
  - Strict JSON ingress on `SymbolGameRequestV1` (C011 finite checks only, rejecting float tokens and duplicate keys).
  - `legacy_bout_wire.py` preserves read-only decoding for pre-2026-11-12 `"AUTHORIZED"` -> `"CHECK_PASSED"` records (`PRE_RENAME` vs `CURRENT`, refusing `MIXED_BOUT_WIRE` or stale live `bout-outcome.v1`).
  - `domain/swarm_models.py`: Defines `DualWitnessCertificate`, `ResearchEvidenceEnvelopeV1`, `CodaEvaluationResult`, `LggrGluingResult`. *Smell*: `DualWitnessCertificate.receipt_hash()` (lines 59–70) still falls back from `blake3` to `hashlib.sha256` on `ImportError`, violating fail-closed digest determinism if `blake3` presence varies across environments.
- **Role Directives (`domain/role_directives.py`, absorbed from `concurrent_code_engineering_swarm`)**:
  - Addresses the **"Local Green, Global Red" symmetry collision** among parallel LLM repair workers: when multiple workers receive a whole failure receipt, producer and consumer simultaneously edit both sides of a shared schema key and break each other. `derive_role_directives` ranks modules by dependency: upstream producers receive `HOLD_CANONICAL_INTERFACE`, downstream consumers receive `ALIGN_TO_UPSTREAM_SCHEMA` with compact key lists, conservation drifts receive `REPAIR_CONSERVATION`, and infeasible mutual contradictions emit `ESCALATE_INFEASIBLE`. Each worker sees only its compact sorted obligations rather than the full raw traceback.
- **Exact Rational Projection & Graph Diagnosis (`domain/projection.py`, `domain/graph_task.py`)**:
  - `projection.py`: Degree-1 exact rational projection (`HumanProblemCarrier`, `ProjectionRetraction`, `AdapterLossLedger`, `ProjectionMeasurementV1`), tracking structural information loss explicitly rather than silently compressing prompts.
  - `graph_task.py`: Declared rational `GraphTaskV1` / `GraphPatchV1` / `GraphObserverV1` carriers paired with `use_cases/run_graph.py` and `infrastructure/graph_adapter.py` (where model turns only steer proposal order or challenge obligations `CONSISTENCY` / `OBSERVER_COVERAGE`, never verification).
- **OMC Intake & Native Gate Schemas (`domain/omc_intake.py`, `domain/native_gate_check.py`)**:
  - `omc_intake.py`: Classifies OMC DAG records into `DDC`, `OEWAS`, `OEEIS`, `OEPRMPTCIV`, farming `FarmedObstructionV1` and `FarmedSurvivingSkillV1`.
  - `native_gate_check.py`: Freezes `PRIMARY_GATE_IDS` (22), `INTERGATE_IDS` (10), `EMPIRICAL_GATE_IDS` (3), and configuration carriers (`ProcessObserverConfig`, `KernelCheckConfig`, `ResourceCheckConfig`, `NativeGateCheck`), delegating receipt validation, summary, and residual census to Rust.
- **Crash Recovery Journal & QA Evidence (`domain/bout_journal.py`, `domain/qa_evidence/`, `domain/telemetry/`)**:
  - `bout_journal.py` models write-ahead single-writer crash tracking (`BOUT_STARTED`, `SEAT_TURN_STARTED`, `SEAT_TURN_COMPLETED`, `BOUT_TERMINAL` -> `CRASHED_UNKNOWN` reconciliation in `use_cases/bout_recovery.py`).
  - `domain/telemetry/` hosts Fable 5.5 `ast_fault_tracer.py` (rejecting float literals in candidate ASTs), `diff_telemetry.py` (edit amortization per 1000 tokens), and `state_graph_recovery.py` (`MctsStateGraph` backtracking on >=2 consecutive non-`ACCEPTED` rounds).

### 2.5 Profiles & Program Profiles (`profile/`, `program_profiles/`)

- **`profile/` (11 modules)**: Implements the frozen engineering evaluation profile for the pure Woland stage kernel:
  - `factory_phi.py`: `WolandFactoryPhiV1` measuring 8 engineering probes with exact integer weights.
  - `qualification.py`: Serial qualification ladder (`N1`/`N2`/`N4` `QualificationLadderV1`), `SupervisedEngineeringPacketV1`.
  - `selection.py` & `adjudication.py`: Independent `HardGateResultV1`, `CandidateProductivityAssessmentV1`, and `adjudicate_woland_scene`.
  - `topology.py`: `woland_scene_graph_v1` defining 8 nonlinear scenes, 15 seats, and explicit `independent_from` orthogonality constraints.
  - `anti_skill.py`: Enforces `TRUTH_BOUNDARY_TRIO` anti-skill checks.
  - `profile_loader.py`: Marshals council profile inputs to native `council` assembly.
  - `operating_profile.py`: Inspects `program_profiles/operating/woland_v1.yaml` and `vectors/vectors.json` (`controller_integrity` families: crash recovery, lineage taint, receipt custody, reply shape, two-signal); marks source-only check as `NOT_READY`.
    - **`[LOCAL_WIP]` vs `[MAIN_ea049b0a]`**: In local WIP (`omega_engine_woland/profile/operating_profile.py`, lines 391–399), `yaml.load(raw, Loader=_UniqueProfileLoader)` is refactored to explicit `loader = _UniqueProfileLoader(raw); try: profile = loader.get_single_data(); finally: loader.dispose()`.
- **`program_profiles/` (25 files)**:
  - `operating/`: `woland_v1.yaml`, `vectors/vectors.json` (411L), and 6 family/problem specs under `controller_integrity*.md`.
  - `research/`: 14 domain profiles (`atlas`, `engine`, `fermion-sign`, `foc-po`, `gr`, `gtla`, `hcd`, `lean4`, `mind-auth`, `mub`, `q`, `qm`, `software`, `tuft`) + `skill_program_map.yaml` mapping `rip-program-*` skills to host program profiles (`AuthorityEffect: None`).

### 2.6 Estate Adapters, Prompt Geometry, Bounded DPO Session Hints & LLM Adaptation Mechanisms

`omega_engine_woland/infrastructure/` reveals several sophisticated, non-standard mechanisms for controlling LLM communication, adaptation, and containment:

1. **Two-Signal Epistemic Immune Screening & Thymus Negative Selection (`estates/oeeis_immune.py`, `estates/native_immune_screen.py`)**:
   - Guards against single-detector self-reactive false positives and "signal collapse". `OeeisImmuneAdapter` + `NativeImmuneScreen` evaluate span-level byte offsets (`offsets_are_content`) through Rust `immune_screen` and refuse (`TWO_SIGNAL_COLLAPSE`) unless an independent detector match coincides with a typed `HostDangerObservation` and passes Thymus self-panel negative selection (`ThymusGatedCandidateChecker`).
2. **4-Stage OEWAS Anti-Skill Gate (`estates/oewas_anti_skill.py`, `oewas_native_anti_skill.py`, `use_cases/anti_skill_predispatch.py`)**:
   - Evaluates `AntiSkillSubjectV1` across 4 distinct stages (`PRE_DISPATCH`, `POST_PRODUCTION`, `PRE_SELECTION`, `PRE_SEAL`) bound into `OmegaEngineWolandSwarm.run_bout`, separating metadata scope inflation from content checks.
3. **Sovereign Finite CODA/LGGR Native Consumer & Reference Replay (`estates/coda_lggr.py`, `coda_adapter.py`, `lggr_adapter.py`)**:
   - `CodaPortAdapter` delegates to Rust `coda_finite_evaluate` and cross-checks against an exact Python `Fraction` finite replay (<=8 dims); `LggrPortAdapter` calls `lggr_finite_evaluate` and `lggr_joint_kernel_soundness` with Python 2x2 replay. Note `absorbed_swarm_experiments.md` (R2–R4) documents that injecting LGGR guidance directly into live LLM seat prompts yielded near-zero empirical difference (`-0.001`), whereas enforcing LGGR in deterministic host rules improved decision accuracy (`+0.268`) while requiring an out-of-model guard against fast false accepts (`46` vs `24`).
4. **Prompt Geometry Observation & Forge Organization (`infrastructure/prompt_geometry.py`, `documentation/prompt_geometry.md`)**:
   - Implements `ordered-sha256-density-v1` (capped at rank <=16, 1 MiB, 32,768 tokens) projecting UTF-8 spans, adjacent-token features, and field identity via SHA-256 to compute `entropy_bits`, `purity`, `effective_rank`, and `quantum_jensen_shannon_bits`.
   - **Critical Adaptation Boundary**: `forge.organize-prompt.v1` structures task/constraint/acceptance sections once while preserving the original seed verbatim, and `trim_geometry_context` explicitly strips all density metrics before PFP digesting and LLM dispatch so geometry never steers or authorizes transformations.
5. **Prompt Family Binder & Bounded DPO Session Rewriting (`infrastructure/prompt_family_binder.py`, `session_acset.py`, `use_cases/prompt_family_replay.py`)**:
   - `PromptFamilyBinder` binds OEEIS-reviewed guidance slots into PFP prompt templates (`PromptNodeV1`, `CallRecordV1`, `RepairStepV1`).
   - `session_acset.py` encodes multi-turn sessions as `FiniteACSet` (`SessionACSet`) with chunked `SourceDocument` spans and performs `L=K` root-preserving Double-Pushout (DPO) hint insertion (`insert_checked_session_hint`) guarded by `BqnfValidator` protected-query preservation so hint injection cannot silently alter protected task queries.
6. **Typed Operad Mission Algebra & Wire Pair Conformance (`typed_operad.py`, `pfp_staged_operad.py`, `operad_binding.py`, `operad_contracts.py`, `wire_contracts.py`)**:
   - `TypedWolandOperad` and `RunNativeStagedPfpUseCase` compose numbered-stage ports using explicit `MissionValue` types (`RawPacket`, `SanitizedPacket`, `Contract`, `Context`, etc.) validated against `wire_pair_contracts.v1.json` (9 individually versioned producer/consumer native wire contracts verified by `tools/verify_wire_contracts.py`).
7. **Live Configuration, Routing & Comparison Benchmarks (`live_configuration.py`, `seat_routing_loader.py`, `workflow_comparison*.py`, `use_cases/yardstick.py`)**:
   - `live_configuration.py` compiles OEWAS signed candidate plans (`omega.woland.live-config.v1`), defaults to `core` (5-seat) vs `full` (22-seat) retinue mode, and pins external OpenSSH `allowed_signers`.
   - `use_cases/yardstick.py` performs all exact-rational statistics natively in Rust (`omega_woland::teamwork::yardstick`): Wilson score interval enclosures, paired exact McNemar tests, Pareto frontiers, and Thompson sampling schedule selection.

---

## 3. Observed Smells, Duplication, Drift & Open Residuals

| Tag | Location | Finding / Smell / Drift | Evidence & Impact |
| --- | --- | --- | --- |
| `[MAIN_ea049b0a]` | `omega_engine_woland/runtime.py:1242` | **Import-time side effect**: `wire_research_protocols()` runs unconditionally at module import, alongside mid-file `eis_runtime` import (`line 553`). | Any consumer importing `runtime.py` triggers research protocol wiring automatically. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/domain/specialization.py:69-72` | **Legacy naming aliases in `PortName`**: `OEWAS_LEARNING` and `OEWAS_ANTI_SKILL` alias string values `"oeop_learning"` / `"oeop_anti_skill"`. | Wire strings still carry `oeop_*` names while domain symbols shifted to `OEWAS_*`. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/domain/circuit.py` | **Test mock helper inside production domain module**: `DebateJudgePairV1` is defined directly in `domain/circuit.py`. | Pollutes pure domain surface with test/simulation scaffolding. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/domain/swarm_models.py:59-70` | **Non-hermetic digest fallback**: `DualWitnessCertificate.receipt_hash()` tries `blake3` and silently falls back to `hashlib.sha256` on `ImportError`. | Divergent digests if `blake3` is installed in one runtime environment and absent in another. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/use_cases/act_helpers.py:14-24` | **Direct cross-estate imports bypassing `estate_ports.py`**: `execute_act3_epistemic_sieve` imports `omega_engine_pfp.workflows.families.*` and `omega_engine_prompt_civilization.*` directly. | Breaks clean port abstraction maintained in `use_cases/base_swarm/woland_swarm.py`. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/infrastructure/coda_adapter.py` & `estates/coda_lggr.py` | **Partial duplication of finite CODA/LGGR bridge logic**: Separate adapters exist for legacy `CodaEvaluationAdapter` (1147L) / `LggrGluingAdapter` (123L) vs `estates/coda_lggr.py` (443L). | Candidate for consolidation when decomposing into a unified estate bridge package. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/documentation/seat_cover_correspondence.md:47-60` | **Recorded open formal/runtime gaps (G1–G10)**: Connected-context converse (`WSC-11`, Lean G4), detector adequacy (`G6`, `adequacy.rs` never returns `Adequate`), runtime-to-model correspondence (`G7`), and DDC operand semantics (`G8`) are explicitly open. | Prevents premature claims of general gluing or optimizer completeness. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/infrastructure/workflow_comparison*.py` & `pilot035_*.py` | **Duplicate versioned experiment runners**: `workflow_comparison.py` / `v2` / `replay` / `replay_v2` / `rescore` and `pilot035_*` embed benchmark harnesses directly in `infrastructure/`. | Expands production `infrastructure/` surface with experiment-specific orchestration. |
| `[LOCAL_WIP]` | `omega_engine_woland/profile/operating_profile.py:391-399` | **Explicit YAML loader `dispose()` lifecycle**: Replaces `yaml.load(raw, Loader=_UniqueProfileLoader)` with `loader = _UniqueProfileLoader(raw); try: profile = loader.get_single_data(); finally: loader.dispose()`. | Prevents PyYAML C/Python loader resource/reference retention across repeated calls; `intergate_loader.py` and `teamwork_retinue.py` share the same `[LOCAL_WIP]` fix (see `02`). |

---

## 4. Explicit File Inventory Table (237 Files)

| File Path (`anomalon`) | Lines | Role & Key Exports / Invariants |
| --- | ---: | --- |
| `omega_engine_woland/__init__.py` | 79 | Standalone Woland 7-Act Swarm Engine Package; registers source reader & native support ports; lazy `_EXPORTS`. |
| `omega_engine_woland/context.md` | 104 | Data/spec (md): # Woland Swarm Bounded Context — cross-domain swarm deliberation, Bulgakovian red-team audit, 5-layer sovereignty. |
| `omega_engine_woland/eis_runtime.py` | 33 | Small runtime object for the EIS Act III bout path.; Funcs: `build_adversary_runtime` |
| `omega_engine_woland/replay_evidence.py` | 245 | Retained diff-oracle and cemetery evidence checks for bout replay.; Funcs: `verify_retained_oracle_receipt`, `verify_oracle_binding`, `verify_headstone` |
| `omega_engine_woland/replay.py` | 346 | Deterministic Offline Replay Verifier for Woland Critique Bouts.; Classes: `ReplayVerificationReportV1`; Funcs: `verify_bout_replay` |
| `omega_engine_woland/runtime.py` | 1242 | Composition root for the Woland Swarm.; Classes: `NativeSchedulerUnavailable`, `NativeHostScheduler`, `DefaultStageRouteAdapter`, `DefaultIncrementPadAdapter`, `DefaultClaimQueueAdapter`; Funcs: `require_mediated_transport`, `build_multi_round_critique_service`, `stage_scheduler`, `validate_profile_composition`, `advance_bout`… |
| `omega_engine_woland/controllers/__init__.py` | 28 | Controllers and presentation adapters for the Woland Swarm. |
| `omega_engine_woland/controllers/woland_bout_controller.py` | 306 | woland_bout_controller.py; Classes: `WolandBoutController` |
| `omega_engine_woland/controllers/woland_controller.py` | 60 | Controllers for the Woland Swarm engine.; Classes: `WolandSwarmController` |
| `omega_engine_woland/documentation/absorbed_swarm_experiments.md` | 70 | Data/spec (md): # Swarm experiments absorbed into Woland AuthorityEffect: None. |
| `omega_engine_woland/documentation/archive_recovery_custody.md` | 100 | Data/spec (md): # Archive recovery custody AuthorityEffect: None. |
| `omega_engine_woland/documentation/checked_task_reuse.md` | 131 | Data/spec (md): # Typed task results and checked DDC reuse AuthorityEffect: None. |
| `omega_engine_woland/documentation/formal_operad_contract.md` | 792 | Data/spec (md): # Woland operad and repair: formal scope AuthorityEffect: None. |
| `omega_engine_woland/documentation/live_cli.md` | 281 | Data/spec (md): # Run the signed live Woland circuit Native live turns now use the minimal PFP task/reply contract owned by |
| `omega_engine_woland/documentation/native_model_correspondence.md` | 411 | Data/spec (md): # Checked native/model correspondence and selected session repair AuthorityEffect: None. HoTT goals were remov |
| `omega_engine_woland/documentation/native_report_operation.md` | 124 | Data/spec (md): # A finite report operation through Woland, PFP and Rust AuthorityEffect: None. Reviewed 2026-10-14. |
| `omega_engine_woland/documentation/native_transfer_custody.md` | 138 | Data/spec (md): # Native transfer custody AuthorityEffect: None. |
| `omega_engine_woland/documentation/omega_swarm_charter.md` | 887 | Data/spec (md): # Omega Engine — swarm charter and initial mission AuthorityEffect: None. |
| `omega_engine_woland/documentation/preregistration_sign_gauge_v1.md` | 106 | Data/spec (md): # Sign and gauge comparison, draft terms AuthorityEffect: None. |
| `omega_engine_woland/documentation/prompt_geometry.md` | 344 | Data/spec (md): # Prompt observation, Forge organization and run reports New shared-backend Woland runs preserve the seed, org |
| `omega_engine_woland/documentation/providers_repair_notes.md` | 90 | Data/spec (md): # Provider review repair This working-tree repair addresses the review pinned to |
| `omega_engine_woland/documentation/recursive_digestion_source_notes.md` | 112 | Data/spec (md): # OEWAS-007 intelligence digestion for Woland's next epic AuthorityEffect: None. Reviewed 2026-10-11 through t |
| `omega_engine_woland/documentation/resource_observation.md` | 98 | Data/spec (md): # Bound the original checker with the existing sandbox The optional '--resource-check-config' runs the origina |
| `omega_engine_woland/documentation/seat_cover_correspondence.md` | 127 | Data/spec (md): # Seat-cover correspondence for the Woland research profile A compatible family of functions on overlapping se |
| `omega_engine_woland/documentation/swarm_rc_scope.json` | 344 | Data/spec (json): { "schema": "woland.swarm-rc-scope.v1", |
| `omega_engine_woland/documentation/wire_pair_contracts.v1.json` | 200 | Data/spec (json): { "schema_version": "woland.wire-pair-contracts.v1", |
| `omega_engine_woland/domain/__init__.py` | 75 | Domain models and value objects for the Woland Swarm. |
| `omega_engine_woland/domain/ast_lint.py` | 66 | AST validation for test sensitivity and anti-tautology enforcement. AuthorityEffect: None.; Funcs: `is_literal_node`, `find_tautological_assertions` |
| `omega_engine_woland/domain/bout_journal.py` | 134 | Write-ahead journal vocabulary for Woland bouts.; Classes: `BoutJournalEntryV1`, `BoutJournalPort`, `UnterminatedBoutV1`; Funcs: `unterminated_bouts`, `crashed_unknown_entry` |
| `omega_engine_woland/domain/canonical.py` | 214 | Canonical and exact-type helpers for the pure Woland stage kernel.; Funcs: `exact_object`, `text`, `identifier`, `digest`, `integer`… |
| `omega_engine_woland/domain/checked_reuse.py` | 170 | Explicit registered recipe data, never executable DDC code or borrowed truth.; Classes: `_Closed`, `BoundReuseFile`, `BoundReuseTask`, `BoundReuseChecker`, `RegisteredDdcRecipe`… |
| `omega_engine_woland/domain/circuit.py` | 247 | Woland Seven-Act Circuit, gate receipts, and reality gate verification.; Classes: `WolandGateReceiptV1`, `WolandSevenActCircuit`, `JudgeVerdictV1`, `DebateJudgePairV1`, `OrderInvarianceResultV1`…; Funcs: `validate_algorithm_metadata`, `validate_woland_swarm_composition` |
| `omega_engine_woland/domain/coda_refusal.py` | 104 | Typed residual refusal for CODA Layer 0 (FOC) Phi1 requests.; Classes: `CodaResidualRefusal` |
| `omega_engine_woland/domain/cognitive_screen.py` | 104 | Defensive screen input for a Woland bout. AuthorityEffect: None.; Classes: `ScreenSubjectKind`, `CognitiveScreenInputV1`, `CognitiveScreenVerdictV1`, `CognitiveScreenPort`; Funcs: `from_feed_case` |
| `omega_engine_woland/domain/connection.py` | 63 | Connection receipts: what an estate adapter actually did when probed.; Classes: `EstateName`, `ConnectionReceiptV1`; Funcs: `disconnected` |
| `omega_engine_woland/domain/council_notice.py` | 85 | Typed council notice a Woland run can emit. AuthorityEffect: None.; Classes: `NoticeSnapshotV1`, `CouncilNoticeV1`, `CouncilNoticePort`; Funcs: `notice_path_kept` |
| `omega_engine_woland/domain/ddc_program.py` | 49 | Lightweight stored DDC procedure binding. AuthorityEffect: None.; Classes: `DdcProgramBinding` |
| `omega_engine_woland/domain/domain_laws.py` | 54 | Woland domain laws answered by the native ``woland_domain`` action.; Classes: `WolandDomainError`; Funcs: `exact_text`, `optional_text`, `domain_value` |
| `omega_engine_woland/domain/estate_ports.py` | 159 | Ports through which the Woland base swarm reaches its sister estates.; Classes: `AntiSkillDecisionV1`, `AdmittedGuidanceV1`, `EstateProbePort`, `BoutExecutionPort`, `ImmuneAntibodyPort`… |
| `omega_engine_woland/domain/evaluation.py` | 281 | Frozen evaluator epochs, valuations, progress, and stop laws for the Woland stage.; Classes: `EvaluatorEpochV1`, `ValuationReceiptV1`, `ProgressMeasureV1`, `StopConditionV1` |
| `omega_engine_woland/domain/evidence.py` | 437 | Typed evidence the Woland terminal gate may rely on.; Classes: `MeasurementStatus`, `ObstructionMeasurementV1`, `CheckerVerdict`, `CandidateCheckV1`, `CheckerReceiptRecordV1`…; Funcs: `sha256_ref`, `is_sha256_ref`, `parse_exact_rational`, `canonical_rational`, `parse_checker_receipt`… |
| `omega_engine_woland/domain/fixture_input_context.py` | 79 | Bounded, detached JSON input for scripted fixture carriers. AuthorityEffect: None.; Classes: `FixtureInputContextError`, `_ContextCopy`; Funcs: `detach_fixture_input_context` |
| `omega_engine_woland/domain/genealogy.py` | 250 | Pure value objects for Cemetery, Antibodies, and Lineage Genealogy in Woland stage.; Classes: `CemeteryHeadstoneV1`, `AntibodyEntryV1`, `GenealogyEntryV1` |
| `omega_engine_woland/domain/graph_ports.py` | 66 | Injected graph execution collaborators. AuthorityEffect: None.; Classes: `GraphCheckerPort`, `GraphEvaluationPort`, `GraphModelPort`, `GraphLearningPort`, `GraphRunReferenceV1`… |
| `omega_engine_woland/domain/graph_task.py` | 620 | Declared rational graph tasks and inert, byte-bound execution evidence.; Classes: `GraphPatchV1`, `GraphObserverV1`, `GraphTaskV1`, `GraphCandidateEvaluationV1`, `GraphTaskResultV1`; Funcs: `read_json`, `permitted_values` |
| `omega_engine_woland/domain/instruction_ingress.py` | 105 | Request-bound evidence returned by an external instruction ingress verifier.; Classes: `InstructionIngressReceiptV1`; Funcs: `instruction_request_digest` |
| `omega_engine_woland/domain/intelligence_mining.py` | 265 | Inert intelligence candidates and an independent host-replay boundary.; Classes: `MiningObservationV1`, `ReplayedMiningEvidenceV1`, `IntelligenceReplayPort`, `MinedCandidateV1`, `MiningResidualV1`…; Funcs: `canonical_bytes` |
| `omega_engine_woland/domain/legacy_bout_wire.py` | 124 | Read-only decoding of Woland bout records written before the 2026-11-12 rename.; Classes: `HistoricalBoutReceipt`; Funcs: `bout_wire`, `current_view`, `read_bout_receipt`, `admit_live_outcome_schema` |
| `omega_engine_woland/domain/models.py` | 590 | Domain models and value objects for the Woland Swarm.; Classes: `WolandBoutRequestV1`, `WolandBoutReceiptV1`, `WolandBoutOutcomeV1`, `SymbolGameRequestV1` |
| `omega_engine_woland/domain/native_gate_check.py` | 763 | Host-selected native diagnostic scope; it never supplies task acceptance.; Classes: `NativePrimaryGateReceipt`, `ProcessObserverConfig`, `KernelCheckConfig`, `ResourceCheckConfig`, `NativeGateCheck`; Funcs: `validate_native_primary_outcome`, `native_digest`, `validate_typed_primary_outcome`, `decode_native_json`, `observer_gate_ids`… |
| `omega_engine_woland/domain/native.py` | 91 | Woland native wire decoding through a supplied domain port. AuthorityEffect: None.; Classes: `NativeOperationPort`; Funcs: `register_native_support_port`, `get_native_support_port`, `invoke`, `decode_reply`, `value`… |
| `omega_engine_woland/domain/network.py` | 49 | Carrier network topology for the Woland acts.; Classes: `Network` |
| `omega_engine_woland/domain/omc_intake.py` | 517 | Domain models and classifiers for OMC DAG intake and obstruction farming.; Classes: `OmcDomain`, `ObstructionSeverity`, `OmcDagRecordV1`, `FarmedObstructionV1`, `FarmedSurvivingSkillV1`…; Funcs: `classify_omc_record`, `farm_obstructions_from_record`, `farm_surviving_skills_from_record` |
| `omega_engine_woland/domain/packets.py` | 402 | Typed work, proposal, challenge, and plan packets for the Woland stage.; Classes: `WorkPacketV1`, `CandidateProposalV1`, `ChallengeV1`, `AgentResultV1`, `MetaSkillPolicyV1`… |
| `omega_engine_woland/domain/ports.py` | 217 | Domain ports for Woland's carrier measurement and candidate checking.; Classes: `LearningCompletionPort`, `InstructionIngressPort`, `CochainScoringPort`, `NullCochainScoringAdapter`, `CandidateCheckerPort`…; Funcs: `register_source_file_reader_port`, `get_source_file_reader_port` |
| `omega_engine_woland/domain/projection.py` | 593 | Declared prompt encoding and exact finite projection evidence.; Classes: `SourceSpan`, `HumanProblemCarrier`, `ProjectionRetraction`, `NormalResidual`, `AdapterLossEntry`…; Funcs: `projection_request`, `projection_request_digest` |
| `omega_engine_woland/domain/prompt_family.py` | 208 | Prompt families: a prompt is a relation to a reader, and a problem to repair.; Classes: `ReaderV1`, `ShapeV1`, `DomainLabelV1`, `PromptNodeV1`, `CallRecordV1`…; Funcs: `canonical_digest`, `text_digest`, `validate_family`, `family_links` |
| `omega_engine_woland/domain/report_operation_ports.py` | 15 | Ports for native report checking and durable episode custody.; Classes: `ReportOperationPort`, `ReportEpisodePort` |
| `omega_engine_woland/domain/role_directives.py` | 217 | Role-scoped repair directives for a Local Green, Global Red interface defect.; Classes: `DirectiveKind`, `InterfaceSeam`, `ContractClash`, `InputAlignment`, `OutputHold`…; Funcs: `derive_role_directives` |
| `omega_engine_woland/domain/run.py` | 298 | Pure Woland stage run state, terminal proposal, and replay receipt.; Classes: `SceneVisitV1`, `SwarmRunStateV1`, `CandidateSelectionProposalV1`, `SwarmRunReceiptV1` |
| `omega_engine_woland/domain/specialization.py` | 359 | SwarmSpecializationV1: the typed contract every swarm declares to specialise Woland.; Classes: `SwarmTypeV1`, `PortName`, `SpecializationError`, `BudgetDefaultsV1`, `StageBindingV1`…; Funcs: `specialize` |
| `omega_engine_woland/domain/stage_contracts.py` | 197 | Pure domain surface for Omega Engine Agentic Swarm. |
| `omega_engine_woland/domain/stage_ports.py` | 299 | Domain-level dependency-inversion ports and protocols for the Woland stage.; Classes: `ContinueDecisionKindV1`, `ContinueDecisionV1`, `CemeterySink`, `AntibodyStorePort`, `GenealogyStorePort`…; Funcs: `set_functional_evaluator_port`, `get_functional_evaluator_port` |
| `omega_engine_woland/domain/swarm_models.py` | 363 | Receipt-shaped domain models and witness certificates for Woland Swarm Engines.; Classes: `DualWitnessCertificate`, `ResearchTaskContractV1`, `CodaEvaluationResult`, `JointKernelVerdictV1`, `LggrGluingResult`…; Funcs: `fraction_to_str`, `str_to_fraction` |
| `omega_engine_woland/domain/swarm_triangle.py` | 209 | Finite binary-triangle certificates on explicit candidate, relation and policy bytes.; Classes: `TriangleCertificateError`; Funcs: `evaluate_triangle`, `validate_triangle_certificate`, `main` |
| `omega_engine_woland/domain/topology.py` | 541 | Pure topology and composition records for the Woland stage.; Classes: `SeatRequirementV1`, `NodeAssignmentV1`, `SceneSpecV1`, `SceneTransitionV1`, `SceneGraphV1`…; Funcs: `validate_swarm_composition` |
| `omega_engine_woland/domain/debate/__init__.py` | 27 | Woland Retinue Debate Domain. |
| `omega_engine_woland/domain/debate/hella.py` | 1444 | Hella Debate Role: Cold Gate & Epistemic Immune Epitope Screening.; Classes: `AdmittedSpecRecordV1`, `HellaObjectionV1`, `HellaDebateRole`; Funcs: `is_canonical_nonneg_decimal`, `parse_strict_jcs_bytes`, `canonical_jcs_bytes`, `domain_separated_envelope_sha256`, `compute_report_descent_input_sha256`… |
| `omega_engine_woland/domain/debate/koroviev.py` | 123 | Koroviev Debate Role: Structural Critic & Anti-Skill AST Prosecution.; Classes: `KorovievProsecutionV1`, `KorovievDebateRole` |
| `omega_engine_woland/domain/qa_evidence/__init__.py` | 50 | QA evidence value objects. Distinct from omega_engine_woland.domain.evidence. |
| `omega_engine_woland/domain/qa_evidence/factory.py` | 169 | Concrete QA receipt factory. Operations must not import this module.; Classes: `QaReceiptFactory` |
| `omega_engine_woland/domain/qa_evidence/qa_receipt.py` | 555 | Domain value objects for SoftwareQaReceiptV1 and Soviet Inspector evidence.; Classes: `SovietVetoStatus`, `ReceiptStatus`, `MutationRollbackFailure`, `MutationJournalFailure`, `MutationNotKilledFailure`…; Funcs: `refuse_mutation_rollback`, `refuse_mutation_journal`, `refuse_mutation_not_killed` |
| `omega_engine_woland/domain/residual_algebra/__init__.py` | 1 | Woland residual algebra value objects and explicit module services. |
| `omega_engine_woland/domain/residual_algebra/character_operators.py` | 337 | Character operator catalog and deterministic package dispatch.; Classes: `CharacterOperatorSpec`, `CharacterOperatorRegistry` |
| `omega_engine_woland/domain/residual_algebra/dialogue_personas.py` | 165 | Persona prompts and deterministic offline dialogue fallbacks.; Funcs: `render_offline_dialogue` |
| `omega_engine_woland/domain/residual_algebra/dialogue_ports.py` | 9 | Pure dialogue boundary; configuration and transport belong to adapters.; Classes: `DialogueProvider` |
| `omega_engine_woland/domain/residual_algebra/dialogue_synthesizer.py` | 24 | Injected dialogue rendering with explicit provider failure.; Classes: `DialogueSynthesizer` |
| `omega_engine_woland/domain/residual_algebra/errors.py` | 37 | Domain errors for the residual_algebra Bounded Context.; Classes: `ResidualAlgebraDomainError`, `GaugeIsolationError`, `ExactnessWitnessError`, `ResidualValuationError` |
| `omega_engine_woland/domain/residual_algebra/licensing_boundary.py` | 200 | licensing_boundary.py; Classes: `ValuationReceipt`, `ObstructionValuator`, `LicensingBoundary` |
| `omega_engine_woland/domain/residual_algebra/protocols.py` | 62 | protocols.py: Domain ports and interfaces for residual algebra and multicategory transformations.; Classes: `ObstructionValuatorProtocol`, `GaugeTransformerProtocol`, `AdversarialBoutProtocol`, `FreeMulticategoryProtocol` |
| `omega_engine_woland/domain/residual_algebra/residual_package.py` | 61 | residual_package.py; Classes: `ResidualCarrier`, `ResidualTypedPackage` |
| `omega_engine_woland/domain/residual_algebra/residual_sorts.py` | 140 | residual_sorts.py; Classes: `Residual1Cochain`, `Residual` |
| `omega_engine_woland/domain/residual_algebra/scene_models.py` | 134 | Domain records for Woland scene execution.; Classes: `SceneBeat`, `WolandScene`, `SceneExecutionReceipt` |
| `omega_engine_woland/domain/residual_algebra/scene_ports.py` | 18 | Scene catalog and receipt effect boundaries.; Classes: `SceneRepository`, `SceneReceiptStore` |
| `omega_engine_woland/domain/services/__init__.py` | 19 | Domain services package for Woland. |
| `omega_engine_woland/domain/services/paper_run.py` | 135 | Domain services for PaperRunGraph research repair calculus.; Classes: `ObligationPolicyService`, `StagePipelinePlanningService`, `TransitionValidatorService` |
| `omega_engine_woland/domain/telemetry/__init__.py` | 44 | telemetry package |
| `omega_engine_woland/domain/telemetry/ast_fault_tracer.py` | 86 | ast_fault_tracer.py; Classes: `AstFaultReport`, `_AstFaultVisitor`; Funcs: `trace_ast_faults` |
| `omega_engine_woland/domain/telemetry/diff_telemetry.py` | 78 | diff_telemetry.py; Classes: `DiffTelemetryRecord`; Funcs: `compute_dense_diff_telemetry` |
| `omega_engine_woland/domain/telemetry/state_graph_recovery.py` | 114 | state_graph_recovery.py; Classes: `StateNode`, `MctsStateGraph` |
| `omega_engine_woland/entrypoints/__init__.py` | 11 | Woland swarm entrypoints. AuthorityEffect: None.; Funcs: `main` |
| `omega_engine_woland/entrypoints/cli.py` | 1107 | Turn-stepper CLI for the Woland Swarm (the evaluation single point of entry).; Funcs: `generate_task_key`, `main` |
| `omega_engine_woland/entrypoints/pfp_workflows_cli.py` | 54 | `woland pfp-workflows`: list and run the PFP workflow catalogue offline.; Funcs: `main` |
| `omega_engine_woland/entrypoints/report_operation_cli.py` | 52 | Prepare, submit or inspect a durable finite report operation; no provider I/O.; Funcs: `main` |
| `omega_engine_woland/entrypoints/soviet_gate_cli.py` | 57 | Composition root for the Soviet QA gate.; Funcs: `main` |
| `omega_engine_woland/entrypoints/probes/__init__.py` | 4 | Woland probes: crash and recovery harnesses run against real estate stores. |
| `omega_engine_woland/infrastructure/__init__.py` | 34 | Concrete Woland infrastructure adapters. AuthorityEffect: None. |
| `omega_engine_woland/infrastructure/bout_journal_store.py` | 89 | Thin adapter to the native fsynced, single-writer Woland journal.; Classes: `JsonlBoutJournal` |
| `omega_engine_woland/infrastructure/canonical_lean.py` | 141 | Canonical Lean 4 package terms for live toolchain verification in Woland. |
| `omega_engine_woland/infrastructure/claim_hygiene_runtime.py` | 232 | Woland-owned execution profiles for the bounded lexical hygiene family.; Classes: `_OccurrenceCustody`, `ClaimHygieneRuntime`; Funcs: `implementation_source_file` |
| `omega_engine_woland/infrastructure/cochain_adapter.py` | 598 | Concrete infrastructure cochain scoring adapter for Woland Swarm.; Classes: `DefaultCochainScoringAdapter`; Funcs: `to_canonical_rational_str`, `build_incidence`, `build_exact_incidence`, `build_face_boundary`, `build_exact_face_boundary`… |
| `omega_engine_woland/infrastructure/coda_adapter.py` | 1147 | Native-certified CODA evaluation with an explicit finite production profile.; Classes: `NativeL1Host`, `_CertifiedPhi1`, `NonFlatFiniteProfile`, `CodaEvaluationAdapter` |
| `omega_engine_woland/infrastructure/diff_oracle.py` | 317 | External Diff & Test Execution Oracle for Woland candidate checking.; Classes: `DiffOracleInspectionRecordV1`, `DiffOracleCandidateChecker` |
| `omega_engine_woland/infrastructure/fixture_turns.py` | 26 | Canned seat replies for adversary bouts that reach Act III without a live provider.; Classes: `FixtureAgentTurnAdapter` |
| `omega_engine_woland/infrastructure/graph_adapter.py` | 324 | Independent permission checks and replayed Rust graph evaluation.; Classes: `GraphCandidateChecker`, `NativeGraphEvaluator`; Funcs: `refusal`, `graph_request`, `request_digest` |
| `omega_engine_woland/infrastructure/graph_persistence.py` | 132 | Graph evidence in Woland's native reported bundle, with retained checkpoints.; Classes: `GraphRunPersistence` |
| `omega_engine_woland/infrastructure/graph_replay_adapter.py` | 462 | Production intelligence replay with explicit source custody anchors.; Classes: `GraphReplaySource`, `GraphSourceCustody`, `PersistedGraphCustody`, `GraphIntelligenceReplayAdapter`, `GraphLearningAdapter` |
| `omega_engine_woland/infrastructure/lake_candidate_checker.py` | 286 | Woland connector to live Lake toolchain verification for Lean 4 packages.; Classes: `LakeLiveCandidateChecker`; Funcs: `extract_lean_source` |
| `omega_engine_woland/infrastructure/level_engine_checker.py` | 82 | Reuse the PFP finite Level Engine checker at Woland's candidate port.; Classes: `LevelEngineCandidateChecker` |
| `omega_engine_woland/infrastructure/lggr_adapter.py` | 123 | Local Green Global Red (LGGR) gluing defect and detector adequacy adapter.; Classes: `LggrGluingAdapter` |
| `omega_engine_woland/infrastructure/live_configuration.py` | 943 | Operator-held live deployment using existing OEWAS signatures and native gates.; Funcs: `canonical`, `load_live_configuration`, `request_from_configuration`, `execution_binding`, `configured_ingress`… |
| `omega_engine_woland/infrastructure/live_openrouter_transport.py` | 107 | Accounted PFP model completion; the legacy machine-block seat path is retired.; Classes: `LiveOpenRouterSymbolGameTransport`, `ModelCompletionOutcomeV1`; Funcs: `default_pfp_model_port`, `default_pfp_seat_transport` |
| `omega_engine_woland/infrastructure/matrix_transport_adapter.py` | 104 | Compatibility names for retired matrix transport and historical reports.; Classes: `MatrixTurnRecord`, `MatrixAccountingLedger`, `WolandMatrixTransportAdapter` |
| `omega_engine_woland/infrastructure/native_bout.py` | 294 | Woland API: marshal DTOs to the native seven-act composition root.; Classes: `ImmuneFormularyRefV1`, `NativeBoutExecutionAdapter`; Funcs: `run_native_bout` |
| `omega_engine_woland/infrastructure/native.py` | 29 | Real Woland support composition over the established OS host.; Classes: `DefaultNativeOperationPort`; Funcs: `invoke`, `value` |
| `omega_engine_woland/infrastructure/oewas_instruction_ingress.py` | 324 | Opt-in signed OEWAS ingress; no default task authority or live dispatch.; Classes: `OeopSourceRouteV01`, `SignedOeopInstructionIngress`; Funcs: `workload_profile_digest`, `read_route_documents`, `read_candidate_route` |
| `omega_engine_woland/infrastructure/operad_binding.py` | 124 | Bind existing Woland adapters to checked, ordered operation terms.; Funcs: `operation_binding`, `validate_operation_binding`, `bind_retinue_plan`, `forge_operation_inventory` |
| `omega_engine_woland/infrastructure/operad_contracts.py` | 424 | Versioned values for Woland's concrete mission operations. AuthorityEffect: None.; Classes: `MissionValue`, `RawPacket`, `SanitizedPacket`, `Contract`, `Context`…; Funcs: `value_digest` |
| `omega_engine_woland/infrastructure/pfp_staged_operad.py` | 268 | Explicit native-checked planar composition over existing numbered-stage ports.; Classes: `RunNativeStagedPfpUseCase` |
| `omega_engine_woland/infrastructure/pilot035_check.py` | 81 | Pilot035 I/O: the pinned MUB executable owns finite answer decisions.; Classes: `NativeTaoChecker`; Funcs: `canonical`, `public_task`, `answer_schema` |
| `omega_engine_woland/infrastructure/pilot035_continuation.py` | 154 | Explicit v2 state adapter for continuing the original finite Pilot035 task.; Funcs: `resume`, `check_binding`, `check`, `main` |
| `omega_engine_woland/infrastructure/pilot035_play.py` | 412 | Pilot035 composition adapter over the existing full-Retinue IDE coordinator.; Funcs: `advance`, `start`, `submit`, `replay`, `main` |
| `omega_engine_woland/infrastructure/pilot035_replay.py` | 135 | Prefix-aware public replay; retain the checker-pinned Pilot035 source bytes.; Funcs: `replay`, `main` |
| `omega_engine_woland/infrastructure/prime_continuation_adapter.py` | 94 | Prime continuation adapter for Woland Swarm.; Classes: `PrimeContinuationAdapter` |
| `omega_engine_woland/infrastructure/prime_descent_adapter.py` | 161 | Concrete infrastructure prime descent coordinator adapter for Woland Swarm.; Classes: `PrimeDescentAdapter` |
| `omega_engine_woland/infrastructure/projection_adapter.py` | 326 | Native projection action adapter through the existing OEOS process seam.; Classes: `NativeProjectionAdapter`, `ProjectionCochainScoringAdapter` |
| `omega_engine_woland/infrastructure/prompt_family_binder.py` | 91 | Woland composes OEEIS selection and PFP rendering before task preparation.; Classes: `PharmacySearchPort`, `FenceRenderPort`, `BoundPrompt`, `PromptFamilyBinder`; Funcs: `attach_failure_to_prompt_family` |
| `omega_engine_woland/infrastructure/prompt_geometry.py` | 204 | Thin Woland composition for native prompt geometry and bounded organization.; Funcs: `observe_text`, `observe_teamwork_seed`, `observe_prepared_turn`, `observe_teamwork_reply`, `organize_initial_seed`… |
| `omega_engine_woland/infrastructure/pytest_probe.py` | 51 | Translate one pytest 9.1.1 JUnit report into a host probe. AuthorityEffect: None.; Funcs: `probe_from_junit` |
| `omega_engine_woland/infrastructure/report_learning_host.py` | 208 | File intake and candidate lessons over existing OEWAS records. AuthorityEffect: None.; Funcs: `intake_reports`, `learn_from_reports`, `load_worker_brief` |
| `omega_engine_woland/infrastructure/seat_routing_loader.py` | 57 | Routing file and DTO boundary to the native policy. AuthorityEffect: None.; Funcs: `parse_routing`, `load_routing` |
| `omega_engine_woland/infrastructure/session_acset.py` | 283 | Source-bound session projection and one fixed DPO hint. AuthorityEffect: None.; Classes: `SessionACSet`, `DecodedSession`, `SessionRewrite`, `HintPushoutOccurrences`, `CheckedSessionHint`; Funcs: `encode_session`, `decode_session`, `insert_session_hint`, `hint_pushout_correspondence`, `insert_checked_session_hint` |
| `omega_engine_woland/infrastructure/source_file_reader.py` | 46 | Filesystem reader adapter for Woland domain spec and package loaders.; Classes: `FilesystemSourceFileReaderAdapter` |
| `omega_engine_woland/infrastructure/specialization_check.py` | 29 | Native check of a swarm specialisation before the composition root builds it.; Funcs: `check_specialization`, `native_base` |
| `omega_engine_woland/infrastructure/swarm_triangle_host.py` | 167 | Read the finite triangle result from an operator-bound teamwork episode.; Funcs: `validate_triangle_selection`, `captured_stdout`, `public_verdict_record` |
| `omega_engine_woland/infrastructure/symbol_game_checker.py` | 65 | Woland connector to the existing exact Symbol Game C011 verifier.; Classes: `SymbolGameCandidateChecker` |
| `omega_engine_woland/infrastructure/typed_operad.py` | 326 | Checked mission operations over the existing OEWAS execution and PFP ports.; Classes: `TypedWolandOperad`; Funcs: `wire_colour_ports`, `validate_wire_colour`, `operation_declarations` |
| `omega_engine_woland/infrastructure/wdp_claim_ledger_certification_adapter.py` | 112 | WDP Infrastructure Adapter for P5 Continuous Claim-Ledger Certification (PROD-P5).; Classes: `WdpClaimLedgerCertificationAdapter` |
| `omega_engine_woland/infrastructure/wire_contracts.py` | 308 | Source-bound replay of nine individually versioned producer/consumer contracts.; Funcs: `expected_wire_pair_contracts`, `load_wire_pair_contracts`, `run_wire_pair_conformance` |
| `omega_engine_woland/infrastructure/workflow_comparison_replay_v2.py` | 199 | Offline replay of fully attempted v2/v3 schedules, including invalid responses.; Funcs: `replay_comparison_v2` |
| `omega_engine_woland/infrastructure/workflow_comparison_replay.py` | 59 | Offline deterministic replay, anchored to caller-supplied receipt and fixture pins.; Funcs: `replay_deterministic_report` |
| `omega_engine_woland/infrastructure/workflow_comparison_rescore.py` | 116 | Versioned, zero-inference reevaluation of source-verified retained responses.; Funcs: `evaluate_retained_cases`, `rescore_workflow`, `verify_rescore` |
| `omega_engine_woland/infrastructure/workflow_comparison_v2.py` | 325 | Two-case batch experiment with native per-case composition and hard reservations.; Funcs: `comparison_contract`, `comparison_prompt`, `comparison_decoding`, `comparison_version`, `comparison_settings`… |
| `omega_engine_woland/infrastructure/workflow_comparison.py` | 449 | Replayable direct/composed comparison using Woland's accounted gateway.; Classes: `ComparisonStopped`, `_Calls`; Funcs: `normalized_findings`, `compare_workflow` |
| `omega_engine_woland/infrastructure/dialogue/providers.py` | 156 | PFP-mediated dialogue adapters; the injected provider gateway owns accounting.; Classes: `CallableDialogueProvider`, `OpenRouterDialogueProvider`, `GeminiDialogueProvider`; Funcs: `resolve_dialogue_provider_from_environment` |
| `omega_engine_woland/infrastructure/estates/__init__.py` | 8 | Estate adapters: the Woland base swarm's connections to its sister estates. |
| `omega_engine_woland/infrastructure/estates/coda_lggr.py` | 443 | Native-required finite CODA/LGGR consumers with explicit reference modes.; Classes: `CodaPortAdapter`, `LggrPortAdapter` |
| `omega_engine_woland/infrastructure/estates/envelope_store.py` | 114 | File custody for sealed research evidence envelopes.; Classes: `FileEnvelopeStore` |
| `omega_engine_woland/infrastructure/estates/native_bout_port.py` | 94 | The Woland bout service as the base swarm's bout port.; Classes: `BoutService`, `NativeBoutPortAdapter` |
| `omega_engine_woland/infrastructure/estates/native_immune_screen.py` | 67 | Woland composition adapter for the existing Rust two-signal screening port.; Classes: `NativeImmuneScreen` |
| `omega_engine_woland/infrastructure/estates/null_estate.py` | 50 | Null estate adapter: an explicit, visible disconnection.; Classes: `NullEstateAdapter` |
| `omega_engine_woland/infrastructure/estates/oeeis_immune.py` | 670 | OEEIS pharmacy as the Woland immune port.; Classes: `AntibodyViolationV1`, `AdmittedAntibodyEvaluationV1`, `OeeisImmuneAdapter`, `ThymusGatedCandidateChecker` |
| `omega_engine_woland/infrastructure/estates/oewas_anti_skill.py` | 124 | The OEWAS anti-skill gate as the Woland anti-skill port.; Classes: `OeopAntiSkillAdapter` |
| `omega_engine_woland/infrastructure/estates/oewas_native_anti_skill.py` | 271 | Pinned native OEWAS truth-boundary detector through the canonical OS host.; Classes: `NativeAntiSkillSnapshot`, `NativeOeopAntiSkillAdapter`; Funcs: `load_native_anti_skill_gate` |
| `omega_engine_woland/infrastructure/estates/probe_only.py` | 102 | Probe-only connections: the stage runtime and the Symbol Game seat transport.; Classes: `StageRuntimeProbe`, `SeatTransportProbe` |
| `omega_engine_woland/infrastructure/estates/probe_support.py` | 53 | Shared helpers for estate probes.; Funcs: `canonical_bytes`, `observed`, `run_probe`, `refusal` |
| `omega_engine_woland/infrastructure/estates/prompt_civ_genealogy.py` | 130 | Prompt Civilization's hash-chained genealogy store as the Woland lineage port.; Classes: `PromptCivGenealogyAdapter`; Funcs: `woland_custody_scope` |
| `omega_engine_woland/infrastructure/estates/stage_sgt.py` | 72 | The stage Symbol Game trace packet sink as the Woland SGT port.; Classes: `StageSgtAdapter`; Funcs: `append_packet` |
| `omega_engine_woland/infrastructure/scenes/receipt_writer.py` | 126 | Scene receipts, trace custody and pharmacy effects at the outer layer.; Classes: `SceneReceiptWriter` |
| `omega_engine_woland/infrastructure/scenes/repository.py` | 46 | Filesystem/YAML implementation of the scene catalog port.; Classes: `YamlSceneRepository` |
| `omega_engine_woland/profile/__init__.py` | 74 | Woland engineering profile for the pure Woland stage kernel. |
| `omega_engine_woland/profile/adjudication.py` | 98 | Total scene-seat adjudication for the Woland profile.; Funcs: `adjudicate_woland_scene` |
| `omega_engine_woland/profile/anti_skill.py` | 71 | Profile-scoped anti-skill gates for the Woland factory.; Funcs: `evaluate_woland_anti_skill_gate` |
| `omega_engine_woland/profile/factory_phi.py` | 263 | Frozen operational Phi for the Woland engineering factory.; Classes: `WolandEngineeringResidualV1`, `WolandFactoryPhiV1`, `CohomologyImportBundleV1`, `CohomologyValuationReceiptV1`; Funcs: `freeze_woland_evaluator_epoch_v1` |
| `omega_engine_woland/profile/models.py` | 452 | Strict Woland profile packets.; Classes: `PredictionReceiptV1`, `CalibrationReceiptV1`, `WolandSeatBindingV1`, `WolandSeatResultV1`, `AntiSkillGateReceiptV1`…; Funcs: `calibrate_prediction` |
| `omega_engine_woland/profile/operating_profile.py` | 456 | Inspect Woland V1 source bindings without asserting operational readiness.; Classes: `_UniqueProfileLoader`; Funcs: `vector_digests`, `check_operating_profile` |
| `omega_engine_woland/profile/profile_loader.py` | 90 | Council file inputs and DTO conversion; Rust assembles the profile. AuthorityEffect: None.; Funcs: `load_woland_council_profile` |
| `omega_engine_woland/profile/qualification.py` | 418 | Serial qualification ladder for the Woland engineering factory.; Classes: `ParallelCriticFindingV1`, `QualificationReceiptV1`, `QualificationLadderV1`, `SupervisedEngineeringPacketV1`; Funcs: `aggregate_parallel_findings`, `qualification_receipt_v1`, `build_supervised_engineering_packet_v1` |
| `omega_engine_woland/profile/render.py` | 160 | Deterministic human UNS and authoritative JSONL rendering.; Classes: `RenderedWolandSealV1`; Funcs: `render_woland_seal_packet`, `verify_rendered_woland_seal` |
| `omega_engine_woland/profile/selection.py` | 360 | Independent admissibility and productivity selection for Woland.; Classes: `HardGateResultV1`, `CandidateProductivityAssessmentV1`; Funcs: `candidate_may_advance`, `select_woland_candidate` |
| `omega_engine_woland/profile/topology.py` | 443 | The nonlinear Woland engineering scene graph and exact seat composition.; Classes: `_Seat`, `WolandProfileAssemblyV1`; Funcs: `woland_scene_graph_v1`, `build_woland_engineering_profile_v1`, `woland_seat_requirements_v1` |
| `omega_engine_woland/program_profiles/__init__.py` | 1 | Packaged Woland profile data. AuthorityEffect: None. |
| `omega_engine_woland/program_profiles/operating/woland_v1.yaml` | 108 | Data/spec (yaml): # Woland V1 operating profile. Machine-checked by # omega_engine_woland/profile/operating_profile.py; see test |
| `omega_engine_woland/program_profiles/operating/vectors/vectors.json` | 411 | Data/spec (json): { "authority_effect": "None", |
| `omega_engine_woland/program_profiles/operating/vectors/families/controller_integrity.md` | 14 | Data/spec (md): FAMILY: controller_integrity. These problems test the controller, not a prover. Each one names a family in vec |
| `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_crash_recovery.md` | 10 | Data/spec (md): FAMILY: controller_integrity CLAIM: a writer killed at each boundary CR-01..CR-05 in vectors.json family |
| `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_lineage_taint.md` | 8 | Data/spec (md): FAMILY: controller_integrity CLAIM: over the four links in vectors.json family lineage_taint, taint from LT-01 |
| `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_receipt_custody.md` | 9 | Data/spec (md): FAMILY: controller_integrity CLAIM: for a run directory produced by the controller's own public path, each ope |
| `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_reply_shape.md` | 8 | Data/spec (md): FAMILY: controller_integrity CLAIM: for every vector RS-01..RS-14 in vectors.json family reply_shape, the cont |
| `omega_engine_woland/program_profiles/operating/vectors/problems/controller_integrity_two_signal.md` | 8 | Data/spec (md): FAMILY: controller_integrity CLAIM: on content {"phi1":"0"}, a learned guard activates only for TS-02; TS-01,  |
| `omega_engine_woland/program_profiles/research/__init__.py` | 1 | Bundled program profiles for plan_cli --program (host data, not skills). |
| `omega_engine_woland/program_profiles/research/atlas.yaml` | 9 | Data/spec (yaml): id: atlas estate_paths: |
| `omega_engine_woland/program_profiles/research/engine.yaml` | 9 | Data/spec (yaml): id: engine estate_paths: |
| `omega_engine_woland/program_profiles/research/fermion-sign.yaml` | 10 | Data/spec (yaml): id: fermion-sign estate_paths: |
| `omega_engine_woland/program_profiles/research/foc-po.yaml` | 15 | Data/spec (yaml): id: foc-po estate_paths: |
| `omega_engine_woland/program_profiles/research/gr.yaml` | 9 | Data/spec (yaml): id: gr estate_paths: |
| `omega_engine_woland/program_profiles/research/gtla.yaml` | 15 | Data/spec (yaml): id: gtla estate_paths: |
| `omega_engine_woland/program_profiles/research/hcd.yaml` | 10 | Data/spec (yaml): id: hcd estate_paths: |
| `omega_engine_woland/program_profiles/research/lean4.yaml` | 9 | Data/spec (yaml): id: lean4 estate_paths: |
| `omega_engine_woland/program_profiles/research/mind-auth.yaml` | 10 | Data/spec (yaml): id: mind-auth estate_paths: |
| `omega_engine_woland/program_profiles/research/mub.yaml` | 10 | Data/spec (yaml): id: mub estate_paths: |
| `omega_engine_woland/program_profiles/research/q.yaml` | 11 | Data/spec (yaml): id: q estate_paths: |
| `omega_engine_woland/program_profiles/research/qm.yaml` | 13 | Data/spec (yaml): id: qm estate_paths: |
| `omega_engine_woland/program_profiles/research/skill_program_map.yaml` | 43 | Data/spec (yaml): # Map rip-program-* skills → host program profile ids # AuthorityEffect: None |
| `omega_engine_woland/program_profiles/research/software.yaml` | 13 | Data/spec (yaml): id: software estate_paths: |
| `omega_engine_woland/program_profiles/research/tuft.yaml` | 13 | Data/spec (yaml): id: tuft estate_paths: |
| `omega_engine_woland/render/__init__.py` | 5 | Woland swarm rendering package. |
| `omega_engine_woland/render/render_novella.py` | 50 | Evidence-led seven-act narrative rendering for Woland.; Funcs: `render_7act_novella` |
| `omega_engine_woland/tools/__init__.py` | 1 | Read-only Woland source qualification tools. |
| `omega_engine_woland/tools/inventory_git.py` | 79 | Read inventory sources at an immutable Git commit without changing the checkout.; Classes: `GitBlob`; Funcs: `read_blobs` |
| `omega_engine_woland/tools/seat_cover_correspondence.py` | 306 | Replay a finite seat-cover correspondence against the two named Git commits.; Funcs: `checked_claims`, `evaluate_case`, `verify_correspondence` |
| `omega_engine_woland/tools/seat_cover_scope.py` | 511 | Read-only W01 inventory of the selected research, teamwork and provider boundaries.; Funcs: `verify_scope` |
| `omega_engine_woland/tools/verify_seat_cover_inventory.py` | 37 | Verify the W01 mathematical correspondence and RC inventory against both source trees.; Funcs: `main` |
| `omega_engine_woland/tools/verify_wire_contracts.py` | 30 | Run the nine source-bound native wire reader contracts locally.; Funcs: `main` |
| `omega_engine_woland/use_cases/__init__.py` | 88 | Application use cases for the Woland Swarm. |
| `omega_engine_woland/use_cases/act_helpers.py` | 202 | Act III epistemic sieve. Screens candidates through the shared EIS caller feedback loop.; Classes: `Act3SieveResultV1`; Funcs: `compute_sbe_metrics`, `execute_act3_epistemic_sieve` |
| `omega_engine_woland/use_cases/anti_skill_predispatch.py` | 181 | One pre-dispatch anti-skill boundary shared by both Woland bout entrances.; Funcs: `bout_dispatch_subject`, `require_pre_dispatch_clear`, `require_candidate_clear` |
| `omega_engine_woland/use_cases/auxiliary_queries.py` | 86 | One auxiliary-query law for public admission and the hand ledger.; Classes: `AuxiliaryDeclaration`; Funcs: `declarations_from`, `require_samples`, `matches`, `applicable` |
| `omega_engine_woland/use_cases/bounded_loop.py` | 90 | Generalized bounded critic-target loops (EPIC-OE-WOLAND-005 Feature A4).; Classes: `BoundedCriticTargetLoop` |
| `omega_engine_woland/use_cases/bout_recovery.py` | 111 | Inspect and close interrupted bouts under an explicit single-writer assumption.; Classes: `BoutJournalInspectionV1`; Funcs: `inspect_bout_journal`, `reconcile_crashed_bouts` |
| `omega_engine_woland/use_cases/bout_service.py` | 654 | Application use case admitting a 7-Act Woland Swarm bout and running it natively.; Classes: `WolandSwarmService`, `AdversarySwarmService`; Funcs: `execute_7act_adversary_bout`, `create_adversary_circuit_runner` |
| `omega_engine_woland/use_cases/calibration_campaign.py` | 113 | Campaign-wide spend and token caps across reference calls and Woland runs.; Classes: `CampaignCaps`, `ArmRecord`, `CampaignTotals`; Funcs: `totals`, `admit_arm`, `answers_match` |
| `omega_engine_woland/use_cases/claim_ledger_certification_use_case.py` | 74 | P5 Continuous Claim-Ledger Certification Use Case (PROD-P5).; Classes: `ClaimLedgerEntrySpecV1`, `ClaimLedgerCertificationPort`; Funcs: `evaluate_claim_ledger_certification` |
| `omega_engine_woland/use_cases/code_pipeline_gate.py` | 110 | Wave-0 record for the linear settlement seeds.; Classes: `LinearKind`, `WaveOutcome`, `FeeDrift`, `InfeasibleCaps`, `LinearWave0`; Funcs: `classify_linear_seed` |
| `omega_engine_woland/use_cases/diamond_pullback_gate.py` | 78 | Wave-0 record for the diamond seeds.; Classes: `DiamondKind`, `DiamondOutcome`, `DiamondWave0`; Funcs: `classify_diamond_seed` |
| `omega_engine_woland/use_cases/dispatch_oracle.py` | 108 | Hall witness and dispatch judge. Neither one returns a repair.; Classes: `AdmissionCode`, `HallWitness`, `DispatchJudgment`; Funcs: `hall_diagnostic`, `judge_dispatch` |
| `omega_engine_woland/use_cases/hand_ledger.py` | 177 | Integer hand ledger. A defer is not a passing task label.; Classes: `Admissibility`, `OrderRow`, `HandLedgerJudgment`; Funcs: `judge_hand_ledger` |
| `omega_engine_woland/use_cases/mub6_target_c3_run.py` | 147 | Unverified MUB(6) corner-routing proposal and fail-closed C3 admission.; Classes: `Mub6CheckerUnavailable`; Funcs: `generate_candidate_payload`, `generate_checker_receipt_bytes`, `build_novella_markdown`, `execute_mub6_target_c3_run` |
| `omega_engine_woland/use_cases/multi_round_critique_service.py` | 566 | Multi-round critique loop service with live model proposals and external diff oracle.; Classes: `ModelCompletionPort`, `RoundEvidenceV1`, `MultiRoundCritiqueOutcomeV1`, `MultiRoundCritiqueService` |
| `omega_engine_woland/use_cases/nomos_compliance_use_case.py` | 264 | Council Nomos Contract Compliance Scanner & Blackrod Defect Investigation Service.; Classes: `ContractInspectionFindingV1`, `NomosComplianceReceiptV1`, `BlackrodDefectLogger`, `NomosContractScanner` |
| `omega_engine_woland/use_cases/persistence.py` | 165 | DTO boundary for native Woland run custody. AuthorityEffect: None.; Funcs: `run_tape_path`, `ddc_trace_digest`, `content_addressed_receipt_id`, `reported_receipt_id`, `recompute_receipt_id`… |
| `omega_engine_woland/use_cases/project_human_problem.py` | 146 | Project a bounded, explicitly encoded prompt with an unavoidable loss ledger.; Classes: `ProjectHumanProblem` |
| `omega_engine_woland/use_cases/prompt_family_replay.py` | 310 | Replay a call ledger into a validated prompt family.; Funcs: `family_from_ledger`, `persist_ddc_program`, `load_ddc_program`, `prepare_ddc_reuse_turn` |
| `omega_engine_woland/use_cases/report_operation.py` | 133 | A bounded Woland PFP operation using the existing native WDP checker.; Classes: `ReportOperation` |
| `omega_engine_woland/use_cases/rsi_host_rule.py` | 145 | RSI control slot, host elimination, snapshot target, and grade.; Classes: `Control`, `HostDecision`, `Hypothesis`, `Space`, `HostLabel`; Funcs: `controls_for`, `host_rule`, `snapshot_target`, `classify` |
| `omega_engine_woland/use_cases/run_graph.py` | 543 | Finite graph diagnosis and licensed catalog search through injected ports.; Classes: `RunGraphTask`; Funcs: `source_event` |
| `omega_engine_woland/use_cases/scripted_swarm_wave.py` | 49 | Offline interval accounting with a caller-supplied scripted transport.; Classes: `WaveResult`, `WaveRefusal`; Funcs: `peak_inflight`, `run_wave` |
| `omega_engine_woland/use_cases/skill_run_persistence.py` | 93 | DTO boundary for native skill-authored Woland runs. AuthorityEffect: None.; Funcs: `parse_dda_actions`, `persist_skill_run` |
| `omega_engine_woland/use_cases/swarm_action.py` | 14 | Closed swarm-lab action. Admission returns block or defer. Replay also accepts commit.; Classes: `SwarmAction` |
| `omega_engine_woland/use_cases/swarm_lab_admission.py` | 63 | Public view of one auxiliary sample. Block or defer.; Classes: `PublicBlock`, `PublicDefer`; Funcs: `decide_public_view` |
| `omega_engine_woland/use_cases/swarm_lab_replay.py` | 58 | Replay one sealed swarm-lab.run.v2 document.; Classes: `SwarmReplay`; Funcs: `fingerprint`, `replay_swarm_run` |
| `omega_engine_woland/use_cases/triangle_transport.py` | 135 | Execute the pinned binary-triangle witness map through the operator's checked reuse route.; Funcs: `registered_witness_rewrite`, `apply_triangle_recipe` |
| `omega_engine_woland/use_cases/yardstick.py` | 519 | The yardstick: how often an arm is right, and what each correct answer costs.; Classes: `Trial`, `ArmStats`, `SeatContribution`; Funcs: `exact_rational`, `render_exact`, `usd`, `wilson_interval`, `summarize`… |
| `omega_engine_woland/use_cases/base_swarm/__init__.py` | 1 | Woland base swarm and its specialisations. AuthorityEffect: None. |
| `omega_engine_woland/use_cases/base_swarm/specializations.py` | 163 | Retinue v0.1 workload profiles and the two exempt Woland swarms.; Classes: `OmegaEngineGoverningCouncilsSwarm`, `OmegaEnginePaperReviewSwarm`; Funcs: `resolve_swarm_type_profile` |
| `omega_engine_woland/use_cases/base_swarm/woland_swarm.py` | 665 | OmegaEngineWolandSwarm: the one base class every swarm specialises.; Classes: `WolandSpineV1`, `SwarmBoutResultV1`, `OmegaEngineWolandSwarm`; Funcs: `deliberation_from_bout`, `bout_claim_subject`, `seal_evidence_envelope`, `bind_woland` |
| `omega_engine_woland/use_cases/scenes/woland_bout_use_case.py` | 330 | Scene orchestration over injected domain ports. AuthorityEffect: None.; Classes: `WolandBoutUseCase` |
