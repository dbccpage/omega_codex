# 05 — Rust Crates Review: Woland, Symbol Game, Sandbox, Replay & Runtime

**AuthorityEffect:** None.
**Milestone:** M3 (Rust Crates: Woland, Symbol Game, Sandbox, Replay & Runtime)
**Primary Source Baseline:** `dbccpage/anomalon` `main` @ `ea049b0a` (`anomalon_remote\omega_engine\crates_rs\`, tagged `[MAIN_ea049b0a]`)
**Local WIP Baseline:** `C:\Users\a343o\source\repos\anomalon\` `HEAD` @ `ac4370501c60a8c1dc61d41063eaecc88799a4b1` (11 commits behind `main`) + dirty working tree (tagged `[LOCAL_WIP]`)
**Scope Summary:** **12** workspace crates (**437** files) + **2** workspace/test manifests (`omega_engine/crates_rs/Cargo.toml`, `omega_engine/crates_rs/tests/Cargo.toml`) + **18** test subdirectories (**266** files) = **705** files total.

| Metric | Count | Breakdown |
|---|---:|---|
| In-scope crates | 12 | `omega_woland` (128), `omega_woland_bench` (29), `omega_symbol_game` (131), `omega_symbol_game_runtime` (80), `omega_sandbox` (5), `omega_replay` (20), `omega_task_harness` (7), `omega_id_run` (6), `omega_mcp_client` (5), `omega_context_verify` (4), `omega_intelligence` (7), `alpha_engine` (15) |
| Workspace & test manifests | 2 | `omega_engine/crates_rs/Cargo.toml`, `omega_engine/crates_rs/tests/Cargo.toml` |
| Integration test & fixture dirs | 18 | `omega_woland` (140), `omega_woland_bench` (12), `omega_symbol_game` (54), `omega_symbol_game_runtime` (27), `omega_context_verify` (2), `omega_replay` (8), `omega_task_harness` (1), `omega_sandbox` (3), `omega_mcp_client` (3), `alpha_engine` (2), `e2e_anomalon_pfp` (1), `adversarial` (2), `common` (2), `e2e` (1), `integration` (1), `probes` (4), `receipts` (1), `fix01_paired_fixtures` (2) |
| **Total covered files** | **705** | **437** crate files + **2** manifests + **266** test/fixture files |

---

## 1. Architectural & Dependency Map

### 1.1 Workspace Placement & Crate Dependency Topology

The Rust workspace at `omega_engine/crates_rs/Cargo.toml` defines **60** workspace members (**59** crates + `tests`, which hosts `omega_engine_tests` via `omega_engine/crates_rs/tests/Cargo.toml`). Within this workspace, the 12 M3 crates form the **execution host, model-access mediation, sandboxing, replay verification, intelligence custody, and research-harness layers** sitting on top of the M4 mathematical/contract/immune/PCIV foundation crates (`omega_types`, `omega_kernel`, `omega_contracts`, `omega_policy`, `omega_engines`, `omega_certifiers`, `omega_wdp`, `omega_operads`, `omega_operad_theory`, `omega_epistemic_immune_system`, `omega_prompt_civilization`, `omega_prompt_workbench`, `omega_local_green_global_red_lggr`, `omega_functional`, `omega_homology`, `omega_holonomy`, `omega_solvers`, `omega_linear_algebra`, `omega_number_theory`, `omega_sheaf_theory`, `omega_quantum_physics`, `omega_majorana`, `omega_category_theory`, `omega_pipelines`, `omega_lifts`).

```text
  Python Callers (omega_engine_operating_system -> rust_host/ffi.py)
     ├── omega_engine_pfp/ffi.py ──────────────────────┐
     ├── omega_engine_woland/infrastructure/native.py  │  (JSON over stdio / NDJSON daemon / MCP)
     └── omega_engine_woland/infrastructure/native_bout.py
                                                       ▼
  ┌───────────────────────────────────────────────────────────────────────────────────────────────┐
  │ omega_symbol_game (131) — Binary host, CLI, HTTP server, MCP stdio, NDJSON invoke-daemon      │
  │   ├── invoke.rs (RUNTIME_ACTIONS macro table) + invoke/*.rs + daemon.rs + mcp.rs + server.rs  │
  │   ├── woland_host.rs + woland_support.rs + woland_command.rs + research_host.rs + context/    │
  │   └── depends on: omega_woland, omega_symbol_game_runtime, omega_sandbox, omega_replay,       │
  │                   omega_task_harness, omega_intelligence, omega_epistemic_immune_system, ...    │
  └───────┬──────────────────────────┬───────────────────────────┬────────────────────┬───────────┘
          │                          │                           │                    │
          ▼                          ▼                           ▼                    ▼
  ┌───────────────────┐  ┌──────────────────────────┐  ┌─────────────────┐  ┌─────────────────────┐
  │ omega_woland (128)│  │ omega_symbol_game_runtime│  │ omega_sandbox(5)│  │ omega_replay (20)   │
  │  - stage/ (OEAS)  │  │  (80) [bin: symgam]      │  │  - windows.rs   │  │  - run_folder.rs    │
  │  - providers/     │  │  - f2, rational, cochain │  │  - posix.rs     │  │  - record_log.rs    │
  │  - research_loop/ │  │  - prompt_artifact, turn │  │  - main.rs      │  │  - t3_authority.rs  │
  │  - primary_gates  │  │  - pfp_task_turn, driver │  │   (Job Objects) │  │  - retention.rs     │
  │  - intergates     │  │  - rewriting/, pfp_gate/ │  └─────────────────┘  └──────────▲──────────┘
  │  - council, mam   │  │  - lean_verify, paper_*  │                                │
  │  - gateway/pfp_*  │  │  - stabilizer/           │                                │
  └────────▲──────────┘  └────────────▲─────────────┘                                │
           │                          │                                              │
  ┌────────┴──────────┐               │                 ┌────────────────────────────┴──────────┐
  │omega_woland_bench │               │                 │ Separate / Offline / Sibling Binaries │
  │ (29) [woland_bench│───────────────┘                 │  - omega_context_verify (4) [RPL-01]    │
  │  Exam lane 1 Z2]  │                                 │  - omega_mcp_client (5) [ENV-02/N16]    │
  └───────────────────┘                                 │  - omega_task_harness (7) [OEOS tasks]  │
  ┌───────────────────┐                                 │  - omega_intelligence (7) [custody]     │
  │ alpha_engine (15) │──(optional real_api)───────────▶│  - omega_id_run (6) [ID-calculus run]   │
  │ [Paper 6 harness] │  (default: omega_wdp only)      └───────────────────────────────────────┘
  └───────────────────┘
```

### 1.2 Sovereign Single-Seam Rules Observed in Code

1. **Single HTTP Provider Stack (`omega_woland::providers::transport`):** Verified by `omega_engine/crates_rs/tests/omega_woland/providers/post_caller_census.rs`, `reqwest::` appears **only** in `omega_engine/crates_rs/omega_woland/src/providers/transport.rs` (4 occurrences), and `VerifiedHttpClient::new(` is restricted to 6 pinned callers across the entire workspace (`alpha_engine/src/proposer.rs`, `omega_symbol_game/src/anthropic_host.rs`, `omega_symbol_game/src/server.rs`, `omega_symbol_game/src/woland_host.rs`, `omega_woland/src/providers/transport.rs`, `omega_woland_bench/src/model_port.rs`). Every outbound call in `VerifiedHttpClient::post_with_status` passes through `verified_body(body)` (`ar_008`: PFP turn verification before opening a socket) with redirects disabled (`Policy::none()`).
2. **Process-Isolated Verifier Seam (`omega_context_verify`):** `omega_engine/crates_rs/omega_context_verify/Cargo.toml` explicitly forbids linking `omega_symbol_game`; it spawns the implementation binary as a child process (`context-replay`) with an empty environment so no provider key reaches it, and links `omega_wdp::observation_cost::verify_certificate_json` directly to verify answers independently.
3. **One Runtime Dispatch Table (`omega_symbol_game::invoke`):** `omega_engine/crates_rs/omega_symbol_game/src/invoke.rs` defines the `runtime_actions!` macro (`RUNTIME_ACTIONS`), and `--describe-runtime` derives both `advertised_adapters()` and `describe_actions()` directly from that table so callers (`omega_engine_pfp/ffi.py` via `omega_engine_operating_system/adapters/rust_host/ffi.py`) do not maintain duplicate action/binding tables.
4. **Uniform `AuthorityEffect: None` Boundary:** Every crate in M3 emits `AuthorityEffect: None` on its outcomes, receipts, and diagnostics. Only `omega_replay/src/t3_authority.rs` wires an admitted `T3Verifier` replay (`m_primal == m_dual` over `BigRational`) into `omega_types::authority::DescentWitness::from_verified_replay` (`AuthorityTerminal::ExactRuleDerived`), explicitly scoped as family-local (AUTH-023) rather than general C4 soundness.

---

## 2. Subsystem-by-Subsystem Deep Notes

### 2.1 `omega_woland` (`128` files)

`omega_woland` is no longer just a thin routing crate: it has absorbed two formerly separate crates—`omega_stage` (now `omega_woland/src/stage/`) and `omega_providers` (now `omega_woland/src/providers/`)—and implements the native Rust counterparts to most of `omega_engine_woland` (`specialization`, `council`, 22 primary + 3 empirical + 10 intergate specs, `research_loop`, `gateway`/`pfp_gateway`, `teamwork`, `dialectic`, `novella`, `mam`, `gluing_wal`, `run_persistence`, `journal`, `routing`).

- **Generic Lore-Free Arena Layer (`omega_woland/src/stage/` — 21 files):**
  - `stage/scheduler.rs`: `DeterministicScheduler` enforces `max_parallelism == 1` (`OEAS_SCHEDULER_CONFIGURATION_REFUSED`), validates `SwarmDefinition`/`SwarmProfile`/`SceneGraph`/`LicensedWorkflowPlan` composition (`OEAS_COMPOSITION_REFUSED`, cross-scene seat independence), and owns the canonical `select_transition` rule shared with `scene_plan.rs`.
  - `stage/run_swarm.rs`: `SwarmRuntime` drives circuit steps purely through injected ports (`ModelPort`, `SchedulerPort`, `ValuatorPort`, `ContinuationPort`, `EmitterSuite`, `OscillationDetector`), requiring a producer-supplied `DdcStep` (`DDA_STEP_REQUIRED`) and binding valuation receipts back to frozen `EvaluatorEpoch` probe IDs and weights.
  - `stage/ddc_tape_evaluator.rs`: `DDCTapeDFA` validates DDC letter-algebra tapes across three dialects (`LegacyV1`, `OearsV1`, `ExperimentalZV1`), tracks hash-chained `StepReceipt`s (`parent_sha256 == prev_head`) over `Rational64`, and maintains checkpoint rollback / compensation branch logs.
  - `stage/numpy_rng.rs` & `stage/numpy_ziggurat.rs` & `stage/synthetic_diagnostic.rs`: Bit-exact Rust port of NumPy MT19937/Ziggurat streams to keep synthetic diagnostic generation (`NativeSbeDiagnostic`) identical to Python `omega_engine_woland` fixtures.
  - `stage/mod.rs`: `ChallengeClosureWitness` enforces the closed `CHALLENGE_KINDS` vocabulary and exact positive `BigRational` stake roundtrip.

- **Single Provider & Budget Layer (`omega_woland/src/providers/` — 13 files):**
  - `providers/transport.rs`: `OpenRouterTransport`, `VerifiedHttpClient` (`reqwest::blocking`, `Policy::none()`, `MAX_REPLY_BYTES = 1 MiB`), and `OversizeReceipt` (`SWARM_PROVIDER_REPLY_TOO_LARGE`).
  - `providers/direct.rs`: `DirectTransport` and `DirectRouter` (`OpenAi`, `Groq`, `Cerebras`), using `max_completion_tokens` and refusing unsupported OpenRouter fields (`grammar`) rather than silently stripping them.
  - `providers/anthropic/`: `AnthropicMessagesTransport`, `AdvisorPairings`, `DirectoryRawSink`, `MicrosBudget`, `tool_round.rs`, `response.rs`. Paid dispatch is off unless a cost ceiling is granted; every reply is persisted raw before parsing.
  - `providers/credentials.rs` & `providers/budget.rs` & `providers/request.rs`: `ApiKey` / `AnthropicApiKey` wrappers (redacted `Debug`), `PriceTable` / `PricingObservation`, `admit_microusd_quote` checked integer arithmetic.

- **Research Loop Controller (`omega_woland/src/research_loop/` — 11 files):**
  - Implements the host controller for `WF_RESEARCH_PFP` (`produce -> freeze -> evaluate -> challenge -> repair` across 8 PFP stages where stage 5 is strictly `Executor::Host`, enforced by `phase.rs::stage_executor_is_allowed`).
  - `research_loop/mission.rs`: Enforces the 14 `mission_required` fields of `researcher_workflow.pfp.yaml` and 13 exact integer `Limits` (`max_cost_microusd = 0` disables paid dispatch).
  - `research_loop/budget.rs`: `BudgetLedger` implements a single never-reset reservation ledger with `Pending -> Settled | Reconciled | Released` states. `Release` returns tokens/cost only when the request never left the host while still incrementing `model_calls` so reserve/release loops cannot run indefinitely; `Reconcile` charges the full reservation on ambiguous timeouts/crashes.
  - `research_loop/routing.rs`: Computes 11 host `Disposition` variants from host facts only (ignoring model stage-8 advisory outputs), projects them many-to-one onto `omega_types::routing::RoutingTerminal`, and documents 6 explicit departures from the Python oracle (`tools/replay_loop.py`) in `tests/omega_woland/research_loop_replay.rs` (e.g., checking stalls before budget exhaustion per CODA_GTLA witness dominance).
  - `research_loop/invalidation.rs`: `plan_repair` uses Kahn's algorithm to refuse cyclic `DependencyGraph`s and returns conservative full recomputation when coverage is unknown.

- **Retinue, Specialization, Gates & Teamwork (`omega_woland/src/*.rs` + `teamwork/` + `bin/`):**
  - `specialization.rs`: Defines `SwarmSpecialization` with the closed 11-variant `PortName` enum (`WolandRuntime`, `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`), 7-act `I..VII` ordering, `authority_effect == "None"`, and `validate_within` narrowing enforcement against `woland.base`.
  - `council.rs`: `RetinueMode::Core` (5 seats: `seat_begemot`, `seat_koroviev`, `seat_margarita`, `seat_woland`, `seat_the_master`) vs `RetinueMode::Full` (8 scene seats from `council_layout_v1.json`) assembled from `wolands_retinue.yaml` and the 10 scenes of `scenes.yaml`.
  - `primary_gates.rs` & `intergates.rs` & `native_gate_summary.rs`: Compile-time `include_bytes!` embedding of all **22 primary + 3 empirical** YAML gates (`PFP-01-HELLA` through `PFP-22-RATSLAYER` and `PFP-EMP-GATE-001..003`) and all **10 intergates** (`PFP-IG-01-FLOW-BAND` through `PFP-IG-10-TERMINAL-REALITY-TETHER`) from `omega_engine_pfp/infrastructure/yaml/gates/`. Evaluates exact decimal rationals (`BigRational`) over `model_json::GATE_PAYLOAD` (duplicate keys refused, numerals preserved as text).
  - `gateway.rs` & `pfp_gateway.rs`: `RoutedSeatExecutor` and `PfpSeatExecutor` enforce two-phase `RESERVED`/`SETTLED` ledger rows (`PFP_ACCOUNTING_UNRESOLVED`, `PFP_USAGE_UNAVAILABLE`, `PFP_REPLAY_BINDING_MISMATCH`) and single ` ```machine ` block extraction (`AUTHORITY_EFFECT`, `RESIDUAL_COLOUR` in `{Open, Closed, Exact}`, `DISPOSITION`, `DDC_LETTER`).
  - `oewas_oeeis_bridge.rs`: `OeeisImmuneAdapter` implements `omega_operads::immune_ports::ImmuneScreenPort` via `omega_epistemic_immune_system` (`TwoSignalDangerGate`, `AllostericConsensusGate`, `ThymusGate`, `TregSupervisor`), and `WolandOeopBoutBridge` binds `SwarmSpecialization` stage ports to `omega_operads` substitution.
  - `gluing_wal.rs` & `teamwork/gluing_checkpoint.rs` & `bin/woland_gluing_check.rs`: Fsync-ed, hash-chained Write-Ahead Log (`WalGluingLedger`) with `.writer.lock` file-lock sidecar checking presheaf constant gluing (`GluingStatus::Compatible | Obstruction`) and `ReportQueryProblem` (`f o E = q`) factorization collisions.
  - `out_of_model_guard.rs`, `seat_cover.rs`, `sign_gauge_endpoints.rs`: Exact F2 cohomology / carrier parity checks (`GraphCohomologyF2`, `GaugeBoard`) verifying that distributed seat sections agree with text-grounded edge evidence.
  - `check_output_gate.rs` & `bin/woland_check_gate.rs`: Wraps external verifiers under `omega.woland.check-output-contract.v1` using Unix process groups (`waitid(WNOWAIT)` + `killpg` + Linux subreaper) or Windows Job Objects (`KILL_ON_JOB_CLOSE`), post-exit `equals_sha256_of_file` binding, and optional Stage A/B `descent_gate.rs` verification.
  - `dialectic.rs` & `bin/woland_dialectic.rs` & `novella.rs` & `mam.rs`: 7-act dialectic kernel (depth capped at `MAX_DEPTH = 5`) and deterministic `MamBook` (`mam.md`, `mam.tex`, `mam.pdf`) renderer using `mam_voices_v1.json`.

### 2.2 `omega_woland_bench` (`29` files)

Implements **Omega Exam Lane 1** (`woland_bench` binary + library): finite $\mathbb{Z}_2$ sign/gauge problems wrapped in four domain disguises (`math`, `physics`, `alliances`, `ledger`) plus Condorcet voting controls, graded by the host via `omega_homology` and `GaugeBoard` over Woland's direct transport (`DirectTransport<VerifiedHttpClient>`).

- **Protocol & Arms (`arms.rs`, `runner.rs`, `disguise.rs`, `composite.rs`, `grade.rs`):**
  - Compares four arms: `PlainCheap` (single call + witness), `WCold` (model extracts carrier `DDC C`, host validates carrier shape without key, allows at most 1 repair, solves via `host_solve`, terminalizes `T`), `WWarm` (`WCold` + up to 3 admitted operands within 1,200 tokens), and `HostOnly` (exact reference grade).
  - Schedules mixed-radix test suites (`T3` clean, `T4` defects, `T5` physics learning curve, `T6` cross-disguise transfer, `T7` Condorcet control, `T9a` zero-call composite reuse).
  - Grades responses into six classes (`CORRECT_WITNESSED`, `CORRECT_UNWITNESSED`, `WRONG`, `MALFORMED`, `REFUSED_JUSTIFIED`, `REFUSED_UNJUSTIFIED`), classifying unsupported correct guesses as bluffs (`CORRECT_UNWITNESSED`).
- **Commit-Reveal, Ledger & Learning (`manifest.rs`, `ledger.rs`, `replay.rs`, `learn/`):**
  - `freeze` emits public `manifest.json` + sealed `keys.sealed.jsonl`; keys open only after each instance's triples settle.
  - `ledger.rs` maintains a hash-chained JSONL ledger (`intent` + worst-case reservation -> raw reply bytes -> settled call); unclosed intents become `AmbiguousHold` and are never resent.
  - `learn/` (`mine.rs`, `formulary.rs`, `transport.rs`, `warm.rs`, `reuse.rs`): Mines W failures into candidate operands, screens against `self_panel`, gates admission behind `manifest::ADMISSION_RULE_A_SHA256` (`config/admission_rule_a.json`, bypassable only under `#[cfg(feature = "bench-test-rule")]`), and performs mechanical `relation_roles` word rewriting for T6 transfer.
  - **Adversarial Script Personas (`script.rs`):** Generates deterministic offline test runs using five scripted behaviors: `perfect`, `bluffer`, `misreader`, `parrot`, and `stumbler`.

### 2.3 `omega_symbol_game` (`131` files)

`omega_symbol_game` is the **primary sovereign Rust host binary and protocol front-end** for both PFP and Woland.

- **Multi-Transport Front-Ends (`main.rs`, `daemon.rs`, `mcp.rs`, `server.rs`, `workbench_routes.rs`):**
  - `invoke` & `invoke-daemon`: `invoke.rs` (`lines 284-496`, `runtime_actions!`) exposes **211 actions across 71 unique adapters** (`advertised_adapters()`, `RUNTIME_ACTIONS`) under `RuntimeRequestV1` (`v1` string errors vs `v2` typed `RuntimeRefusalV1 { code, message, locus, details }`). `daemon.rs` runs a persistent NDJSON stdio loop (`MAX_LINE_BYTES = 12 MiB + 4096`) with `catch_unwind` panic containment (`PANIC_UNCAUGHT`) and attaches `request_id_sha256`, `input_digest` (`UNIVERSAL_INPUT_DOMAIN`), and `binary_sha256` to every `RuntimeOutcomeV2`.
  - `--mcp` (`mcp.rs`): JSON-RPC 2.0 stdio server supporting protocol versions `["2025-06-18", "2025-03-26", "2024-11-05"]` (unknown versions refused with `UNSUPPORTED_PROTOCOL_VERSION`, never downgraded), exposing `tool_actions()` (which strips filesystem-mutating `run_folder_seal`, `run_folder_verify`, `public_run_replay`) plus `omega_prime_host`, with deterministic `tool_set_digest` (`omega.canonical_json.v1`).
  - `serve` (`server.rs`, `work.rs`, `workbench_routes.rs`, `public_runs.rs`): `tiny_http` HTTP server (`POST /v1/analyze`, `/v1/workbench/*`, `/v1/review/*`, `/v1/context/*`, `GET /healthz`) authenticated by `PFP_ENGINE_TOKEN` (`>= 24` chars) + `X-Anomalon-User`, enforcing `PFP_ENGINE_MODEL` free-model pin (`SPONSOR_FREE_ONLY`), an allowlisted `guarded_work_call` Anthropic lane, and `context/` (`admission.rs`, `attestation.rs`, `limits.rs`, `observation_cost.rs`, `record.rs`, `replay.rs`, `registry.rs`) with `Idempotency-Key` deduplication and `context-replay` CLI support.
  - `woland` (`woland_command.rs`, `woland_host.rs`, `woland_checker.rs`, `woland_live_admission.rs`, `woland_support.rs`, `woland_custody.rs`, `woland_scoring.rs`): Hosts `omega_symbol_game woland run-bout`, `woland_bout` runtime action (7-act native Woland composition root with `NativeC011Checker`, `verify_live_execution_binding`, `LiveAdmission`, `TurnGeometry` prompt-density observation via `omega_engines::quantum::prompt_density`), and `woland_support` (`woland_support_file` for <= 64 MiB digest-bound files) exporting ~70 Woland, research-loop, yardstick, CODA, LGGR, and scene-plan operations.
- **Challenge Commit-Reveal & Epics (`challenge.rs`, `epics/`, `invoke/workflow.rs`, `report_operation.rs`, `build.rs`):**
  - `challenge.rs`: Enforces `JudgeCommitmentV1` -> `FreezeRecordV1` -> `ParticipantPacketV1` / `JudgePacketV1` -> `omega_sandbox::run_sandboxed` -> `evaluate_dual_checkers` (`DisjointOutcome::CheckerDefectPause` ensures checker disagreements or exceptions are never scored as `Wrong`).
  - `epics/` (16 files including `bytecode/`): Houses `coda`, `dda`, `debate`, `grammar`, `guard`, `library`, `manifold`, `modular`, `ooutwire`, `probing`, `retraction`, `transport`, and `bytecode/{compile,machine}`.
  - `build.rs`: Generates compile-time `contract_shape_checks.rs` and `contract_serde_tests.rs` from `omega_engine_governance/contracts/contracts_packets/symbol_game/` so packet drift fails compilation.
  - `report_operation.rs`: Composes `omega_wdp::genesis_report_runtime` + `omega_pipelines::report_route` + `omega_policy::LicensingBoundary` + `omega_engines::licensed_commit::commit` against `genesis_report_operation.contract.yaml`.

### 2.4 `omega_symbol_game_runtime` (`80` files)

`omega_symbol_game_runtime` is the **transport-independent round loop, exact domain evaluator, prompt compiler, and gate-port library** (also exposing the `symgam` binary via `src/main.rs` + `src/interface.rs`).

- **Dual Canonical Encodings (explicitly documented in `src/lib.rs`):**
  - `omega-sorted-json-no-float-v1` (from `omega_operad_theory::kernel::canonical`, used by `packets::RoundRecord::seal` and `symgam --describe`).
  - `omega-canonical-v1` (`canonical.rs`: tagged tree distinguishing exact integers, rationals, and lists with length-delimited `framed_sha256` domain digests, pinned against `golden_canonical_vectors.json`).
  - Plus `jcs.rs` (RFC 8785) and `pfp_task_turn.rs::sorted_ascii_json` (`json.dumps(sort_keys=True, ensure_ascii=True, separators=(',', ':'))` for Python `task_turn` parity) and `packet_wire.rs` (`sorted_json_bytes` for request IDs).
- **Prompt & Turn Engines (`driver.rs`, `pfp_task_turn.rs`, `prompt_artifact.rs`, `prompt_turn.rs`, `immune_fence.rs`, `operand.rs`, `operad.rs`):**
  - `driver.rs`: Real model-in-the-loop turn driver (U05) requiring strict lexicographic descent on `(Phi1, Gamma2, defects)` with unverified or non-descending moves routed to `CemeteryRowV1`.
  - `pfp_task_turn.rs`: `PreparedTaskTurn` mirrors Python `task_turn` and enforces `safe_context` (refusing hidden answer keys `held_out_terms`, `ground_truth`, `expected_*`, `*_expected`, and code-fence example blocks in `system`) while stripping bare `expected` matching Python `stimulus()`.
  - `prompt_artifact.rs`: Content-addressed prompt compiler refusing `passed`, `verified`, `promotion_eligible`, and `trusted` authority-smuggling fields (`FORBIDDEN_AUTHORITY_FIELD`).
- **Exact Solvers, Checkers & Ports (`f2.rs`, `rational.rs`, `cochain.rs`, `scoring_frontier.rs`, `stabilizer/`, `rewriting/`, `lean_verify.rs`, `pfp_gate/`, `paper_rules/`, `aggregate_rules/`, `code_change/`, `diff_parser.rs`):**
  - `f2.rs` (`GaugeBoard`, `GaugeVerdict`: `BoardInvalid`, `LocalCurvature`, `GaugeExact`, `GlobalH1Obstruction`) and `interface.rs` (`symgam classify-board` / `detect`).
  - `lean_verify.rs`: Lexer-level Lean 4 source scanner (`scan_lean_sources`, `DEFAULT_FORBIDDEN_CONSTRUCTS` + `MANDATORY_FORBIDDEN_CONSTRUCTS = ["run_cmd", "run_elab", "run_meta", "run_tac"]` that cannot be dropped by caller-supplied lists, `reserved_identifiers` for Attack A prelude shadowing) and `audit_lean_verification` supporting optional/required `kernel_axiom_census` (B1 cross-check against `#print axioms`) and `type_equality_by_declaration` (c041 independent clean-file check).
  - `rewriting/` (`peak.rs`, `reduction.rs`, `permutation.rs`): Bounded BFS joinability checker (`ExhaustionBasis::ClosedReachableSets`) keeping producer `steps_inspected` separate from host `host_expansions` (`BoundedWithUnjoinedPeak`), using `PresentationPins` (explicitly lacking `Deserialize` so producers cannot forge pinned presentations) and tagging unpinned rules as `SELF_CONSISTENT_ONLY`.
  - `pfp_gate/` (`mod.rs`, `host_stages.rs`, `pyval.rs`, `text.rs`): Native Rust port of Python `FailClosedRefusalGate` (`PFP-01..05` + graph/observer checkers, hype-token & delimiter-imbalance audit, `FALSE_CERTAINTY` / `UNEARNED_VERDICT` refusal) and `host_stages` (stages 1, 8, 9), operating on a tagged `PyVal` AST to preserve exact Python type distinctions (`bool` vs `int` vs `str`).
  - `paper_rules/` (13 files) & `aggregate_rules/` (5 files): Port of `omega_codex/atlas/research/domain/rules` and `code_change` / `llm_turn` golden evaluators.

### 2.5 `omega_sandbox` (`5` files)

Provides process isolation (`run_sandboxed`, `run_sandboxed_observed`, `omega-sandbox-run` binary) for challenge deliverables and untrusted scripts.

- **`windows.rs` (`[MAIN_ea049b0a]` vs `[LOCAL_WIP]`):**
  - In `[MAIN_ea049b0a]` (895 lines), spawns via `std::process::Command` with `CREATE_SUSPENDED | CREATE_NO_WINDOW`, assigns to a Windows Job Object (`JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`, `JOB_OBJECT_LIMIT_PROCESS_MEMORY`, `JOB_OBJECT_LIMIT_JOB_MEMORY`, `JOB_OBJECT_LIMIT_ACTIVE_PROCESS`), locates the sole initial thread via `CreateToolhelp32Snapshot`, checks deadline, calls `ResumeThread`, enforces `max_output_bytes` + HMAC framing (`@@RESULT@@`), and queries `peak_job_memory_limit` (`windows_job_peak_committed_bytes`).
  - Note: `tests/probes/rust_audit_source_sandbox_probe.rs` specifically tests a late-output inherited-pipe bug in `windows.rs` where a grandchild writing after the root exited could report empty stdout.
- **`posix.rs`:** Deliberately **unimplemented** (`SandboxOutcome::IsolationUnavailable("POSIX resource and process isolation is not implemented")`), failing closed rather than running unisolated.

### 2.6 `omega_replay` (`20` files)

Owns immutable execution traces, run-folder custody, secret scrubbing, retention classification, and T3 replay-to-authority bridging.

- `run_folder.rs`: Seals and verifies `RunFolderV1` under `_intelligence/symbol_game/runs/<utc>_<trigger>_<task>_<id>/` (`MANIFEST_SCHEMA_V1`, `RECEIPT_SCHEMA_V1`, closed `RunTrigger` enum).
- `record_log.rs` & `append_log.rs`: Hash-chained append-only logs (`RecordLog`, `Completeness`, `AppendLogV1`) used by `omega_symbol_game/src/context/` and `omega_context_verify`.
- `replay_harness.rs` & `t3_authority.rs`: `T3Verifier` recomputes the $\Phi_1$ primal-dual identity ($m_{\text{primal}} = m_{\text{dual}}$, $d_0^T \phi = 0$, $\|\phi\|_\infty \le 1$) over exact `BigRational`; `t3_authority::witness_from_t3_replay` maps **only** `VerificationStatus::Admitted` into `DescentWitness::from_verified_replay(AuthorityTerminal::ExactRuleDerived, ...)`.
- `secret_scrubber.rs` & `retention.rs` & `otlp_projection.rs` & `dual_trace_memory.rs` & `subtree_cache.rs`: Pre-persistence secret redaction, `RetentionPolicy` (`Retain`, `HeldPastWindow`, `Redact` with `LegalHold`), OTLP semantic convention pin (`data/semconv_genai_pin.json`), and dual-trace memory/retrospective emission.

### 2.7 `omega_task_harness`, `omega_id_run`, `omega_mcp_client`, `omega_context_verify`, `omega_intelligence`, `alpha_engine`

- **`omega_task_harness` (`7` files):** Extracted out of `omega_kernel` unchanged (`task_machine.rs`, `harness_event_v1.rs`, `receipt.rs`, `route_binding.rs`, `arena.rs`, `TaskPathWitness`). Enforces the OEOS task state machine (`SUBMITTED -> ADMITTED -> EXECUTING -> terminal`) and hash-chained `SkillUseEventV1` lifecycles (`GENESIS_EVENT_DIGEST`).
- **`omega_id_run` (`6` files):** End-to-end ID-Calculus runner (`bin/omega_id_run.rs`, `seed.rs`, `run.rs`, `deposit.rs`) executing `Seed -> invariant-defect discovery -> GeneratorTape -> exact obstruction-wall certificate -> citation-ready deposit` (`H^1`, $\Gamma_2$, `StabilizedSurvivor`) over `omega_homology`, `omega_solvers`, `omega_functional`, `omega_certifiers`, and `omega_policy`.
- **`omega_mcp_client` (`5` files):** Client-side MCP `tools/list` verifier (`bin/mcp_listing_check.rs`, `listing.rs`, `stdio.rs`) checking server tool catalogs against an Ed25519-signed `VerifiedRegistry` (`omega_epistemic_immune_system::capability_registry`). Blocks three named attacks: `UNREGISTERED` (tool poisoning), `RUG_PULL` (`capability_digest_mismatch` on `{name, description, inputSchema, outputSchema, annotations}`), and `SHADOWED` / `CROSS_REFERENCE` (tool name collisions or cross-server description references).
- **`omega_context_verify` (`4` files):** Separate offline verifier (`RPL-01`, `bin/omega_context_verify.rs`, `offline_bundle.rs`) implementing three non-mixed modes (`HISTORICAL`, `EVIDENCE`, `CROSS_VERSION`) across seven independent status axes (chain/freshness, ENV-01 Ed25519 envelope, EXE-03 build attestation, replay material, `context-replay` subprocess agreement, `omega_wdp::observation_cost::verify_certificate_json`, and copied manifest proof status).
- **`omega_intelligence` (`7` files):** Native custody, transfer, certification, and retention policy crate (`lifecycle.rs`, `manifest.rs`, `retention.rs`, `port.rs`, `refusal.rs`) enforcing the `DigestionState` progression (`Collected -> Sealed -> Extracted -> Absorbed -> Discharged | Blocked | Quarantined`) and `LIFECYCLE_CERTIFICATE_SCHEMA` (`v2`).
- **`alpha_engine` (`15` files):** Rust reimplementation of the Paper 6 replayable harness (`bin/alpha.rs`, `engine.rs`, `pipeline.rs`, `claim_gate.rs`, `candidates.rs`, `iso.rs`, `grades.rs`, `proposer.rs`, `receipt.rs`, `branch.rs`, `web.rs`), running on `omega_wdp::primitives` (`omega_wdp::primitives::kernel` replaced earlier private copies). Strictly separates **Proposal**, **Evaluation**, and **Authorization** (`License`), retains tied equivalence classes without auto-picking, and cross-checks byte-for-byte against `src/receipts/alpha_engine_receipt.json` (`tests/alpha_engine/crosscheck.rs`). Network (`real_api` via `omega_woland`) and HTTP (`web`) are off in the default offline build.

### 2.8 Shared Integration Harnesses (`tests/` — 18 Subdirectories, 266 Files)

- **`tests/omega_woland` (`140` files):** Comprehensive Rust-vs-Python parity fixtures (`fixtures/python_*.json`, `stage/fixtures/python_*.json`, `providers/fixtures/python_*.json`), 18-check `research_loop_replay.rs`, `test4_descent_gate.rs`, `cogwar_*` reserve/acceptance tests, and `providers/post_caller_census.rs`.
- **`tests/omega_woland_bench` (`12` files):** Tests `generator`, `grader`, `manifest`, `ledger_port`, `runner`, `reuse`, `learning` (`bench-test-rule`), `replay`, `dry_run`, `review_repairs`, `external_review`.
- **`tests/omega_symbol_game` (`54` files) & `tests/omega_symbol_game_runtime` (`27` files):** Contract parity tests across `context_*`, `challenge_commit_reveal`, `lean_verify`, `woland_host`, `woland_ic_routing`, `report_operation`, `turn_driver_prompt_contract`, `stabilizer_*`, `paper_rules_golden`, `pfp_task_turn`, `canonical_parity`.
- **`tests/e2e_anomalon_pfp` (`1` file) & `tests/adversarial` (`2` files):** End-to-end `invoke-daemon` NDJSON protocol, per-request cryptographic bindings (`request_id_sha256`, `input_digest`, `binary_sha256`), sandbox execution, 23-category adversarial mutation parity (`adversarial_mutation_parity.rs`), and daemon latency benchmark (`daemon_latency_benchmark.rs`).
- **`tests/fix01_paired_fixtures` (`2` files):** Offline static paired-fixture suite (`N4`, `N13`, `N25`, `B10-15`) explicitly reporting `CAUGHT` vs `NOT_CAUGHT` (recording that trace and STALE families remain `NOT_CAUGHT` until `SNK-01` and `WH-20` are implemented).
- **`tests/probes` (`4` files):** Source-level audit probes (`row_value_order_green.rs`, `row_value_order_red.rs`, `rust_audit_source_phase_probe.rs`, `rust_audit_source_sandbox_probe.rs`).
- **`tests/{common,e2e,integration,receipts}` (`5` files) & crate test dirs (`tests/{omega_context_verify,omega_replay,omega_task_harness,omega_sandbox,omega_mcp_client,alpha_engine}` — `19` files):** Subprocess fixture helpers, workspace E2E (`omega_wdp`/`omega_homology`/`omega_operad_theory`), lifecycle parity (`oewas_native_lifecycle_evidence_20261010_initial_test.rs`), and crate-specific integration suites.

---

## 3. Unusual LLM Communication, Elicitation & Containment Strategies

1. **Disguised $\mathbb{Z}_2$ Sign/Gauge Benchmarks & Role-Role Operand Transport (`omega_woland_bench`):** Wraps identical mathematical 1-cochain obstruction tasks in four domain disguises (`math`, `physics`, `alliances`, `ledger`) plus Condorcet controls. Tests whether an operand mined from a `WCold` failure in physics transfers to other disguises (`T6`) when the host mechanically rewrites relation words (`relation_roles`), separating extraction (`DDC C`) from host exact solving (`host_solve`) and catching fluent bluffs (`CORRECT_UNWITNESSED`, `parrot`).
2. **Untrusted Proposer / Strict Host Prompt-Turn Isolation (`pfp_task_turn`, `driver`, `prompt_artifact`):** `PreparedTaskTurn` forbids hidden keys (`held_out_terms`, `ground_truth`, `expected_*`, `*_expected`) and fenced example blocks in `system` while stripping bare `expected` matching Python `stimulus()`. `prompt_artifact.rs` rejects `passed`, `verified`, `promotion_eligible`, and `trusted` keys in incoming objects (`FORBIDDEN_AUTHORITY_FIELD`). `driver.rs` forces monotonic descent on `(Phi1, Gamma2, defects)` and archives failed moves to `CemeteryRowV1`.
3. **Research Loop Host Sovereignty (`omega_woland::research_loop`):** Models and IDE agents can only submit typed stage occurrences for stages `1–4` and `6–8`. Stage `5` (`Delta`) is exclusively `Executor::Host`, model stage-8 route suggestions are ignored by `routing::route`, stall keys hash only required claims + unresolved predicates + verified evidence IDs (ignoring prose rewrites), and `BudgetLedger` never resets across rounds or repairs.
4. **Dual-Checker Defect Pause & Commit-Reveal (`omega_symbol_game::challenge`):** Splits `ParticipantPacketV1` from `JudgePacketV1` behind `JudgeCommitmentV1` and `FreezeRecordV1`. Checker crashes or disagreements map to `DisjointOutcome::CheckerDefectPause` rather than penalizing the candidate as `Wrong`.
5. **Prompt Geometry Density Observation (`woland_host.rs`):** Computes ordered SHA-256 spectral density (`omega_engines::quantum::prompt_density::observe`) over `pfp.system`, `pfp.user`, and `provider_wire` bytes for every seat turn as an observational telemetry channel (`AuthorityEffect: None`).
6. **25 Primary/Empirical + 10 Intergate Character Gates (`primary_gates.rs`, `intergates.rs`):** Encodes behavioral anti-cognitive-warfare and epistemic-hygiene checks (Nocebo Plunge `PFP-02-KOROVIEV`, 9-Dot Gauge Break `PFP-03-BEGEMOT`, Anti-Hype Razor `PFP-09-BENGALSKY`, Boundary Fuzzing `PFP-10-ANNUSHKA`, Anti-Cowardice `PFP-12-PILATE`, etc.) as deterministic JSON exact-rational predicates embedded directly from the PFP YAML specifications.

---

## 4. Observed Smells, Duplication, Drift, Open Residuals & `[LOCAL_WIP]` Analysis

### 4.1 Python-vs-Rust Duplication & Serialization Drift

- **Multi-Encoding Surface (`omega_symbol_game_runtime` + `omega_woland`):** The workspace maintains **four** distinct canonical JSON encodings across Rust-Python seams:
  1. `omega-sorted-json-no-float-v1` (`omega_operad_theory::kernel::canonical`),
  2. `omega-canonical-v1` (`omega_symbol_game_runtime::canonical`),
  3. `JCS` RFC 8785 (`omega_symbol_game_runtime::jcs`, `omega_woland::jcs`), and
  4. `sorted_ascii_json` (`omega_symbol_game_runtime::pfp_task_turn` + `omega_woland::wire_json::python_ascii_json`).
  In addition, `omega_woland::council` and `omega_woland::evidence_parse` reproduce Python-specific whitespace/trimming (`'\u{1c}'..='\u{1f}'`) and `python_value_repr` semantics to stay byte-compatible with legacy Python fixtures (`tests/omega_woland/fixtures/python_*.json`).
- **Dual Port/Dispatcher Layers in `omega_symbol_game`:** `omega_symbol_game` exposes **both** `RUNTIME_ACTIONS` (`invoke.rs` / `invoke-daemon` / `--mcp`) **and** the legacy multiplexed `woland_support` dispatcher (`woland_support.rs`, itself a single action inside `PORT_HOST_ACTIONS`) plus `woland_domain` (`invoke/woland_domain.rs`), `woland_bout` (`woland_host.rs`), and `POST /v1/context/<op>` (`context/mod.rs`). This leaves multiple overlapping entry conventions (`RuntimeOutcomeV1` string errors vs `RuntimeOutcomeV2` `RuntimeRefusalV1` vs `woland_support` `{refusal, outcome}` vs `ContextOutcome`).
- **Cross-Repo Hardcoded Relative `include_bytes!` Paths:** `omega_woland/src/primary_gates.rs`, `intergates.rs`, and `scene_plan.rs` embed files via `../../../../omega_engine_pfp/...` and `../../../../omega_engine_woland/...`, while `omega_symbol_game/src/report_operation.rs` embeds `omega_engine_governance/contracts/...` via `CARGO_MANIFEST_DIR`. These crates cannot be built standalone outside the full monorepo directory layout.
- **Mechanical L4 Boilerplate (`BoundaryRecord<hex>` / `CheckedInvariantExt_<hex>`):** Dozens of modules in `omega_woland`, `omega_symbol_game`, `omega_symbol_game_runtime`, `omega_replay`, `omega_sandbox`, `omega_id_run`, and `omega_intelligence` carry appended generated `BoundaryRecord<hex>` / `l4_boundary_tests_<hex>` blocks or `CheckedInvariantExt_<hex>` helper traits (converting `Option`/`Result` failures to `unreachable!` panic). Notice that `CheckedInvariantExt_*` only wraps supposedly infallible serialization calls, yet introduces `unreachable!` sites that could panic if an invariant is ever broken.

### 4.2 Open Residuals & Incomplete Implementations

1. **`omega_sandbox::posix` Unimplemented (`OPEN_RESIDUAL`):** `omega_engine/crates_rs/omega_sandbox/src/posix.rs` fails closed with `IsolationUnavailable` on all non-Windows hosts; real OS sandboxing exists only on Windows (`windows.rs`).
2. **`omega_sandbox/src/windows.rs` Inherited-Pipe Late-Output Defect (`[MAIN_ea049b0a]`):** Documented by `tests/probes/rust_audit_source_sandbox_probe.rs` — an escaped grandchild writing late output over an inherited stdout pipe after the root process exits can be misreported in `[MAIN_ea049b0a]`.
3. **Unkeyed Research-Loop Checkpoint Digest (`omega_symbol_game/src/research_host.rs`):** Explicitly documented in module header: the checkpoint digest is unkeyed, catching accidental corruption only; any writer to the run folder can recompute and forge a checkpoint.
4. **Sequential-Only Scene Plan (`omega_woland/src/scene_plan.rs`):** Refuses `max_parallel != 1`; fork/join execution under LGGR remains deferred.
5. **Untyped MCP Tool Input Schemas (`omega_symbol_game/src/mcp.rs`):** `payload_schema` returns generic `{"type": "object"}` for almost all 211 actions (comment notes `N44 generates them from the contract triangle later`).
6. **Rule A Learning Gate & Mechanical T6 Transfer (`omega_woland_bench`):** Under production builds (without `bench-test-rule`), operand admission requires `manifest::ADMISSION_RULE_A_SHA256` over `config/admission_rule_a.json`. T6 `relation_roles` transfer is explicitly noted in `README.md` as host-supplied lexical mapping, not model-learned transfer.
7. **`tests/fix01_paired_fixtures/suite.rs` (`NOT_CAUGHT` Families):** Trace-injection and STALE semantic-conflict paired fixtures remain `NOT_CAUGHT` pending `SNK-01` and `WH-20`.

### 4.3 Baseline Drift (`ac437050` vs `[MAIN_ea049b0a]`) & `[LOCAL_WIP]` Diffs

Inspection of `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\` (`HEAD` `ac437050`, 11 commits behind `ea049b0a`, plus dirty working tree) identifies two distinct sets of differences:

1. **Commits landed on `[MAIN_ea049b0a]` after `ac437050` (5 M3 files + `omega_engine/crates_rs/Cargo.lock` differ between `ac437050` and `ea049b0a`):**
   - `omega_engine/crates_rs/omega_woland/Cargo.toml`, `omega_engine/crates_rs/omega_symbol_game/Cargo.toml`, `omega_engine/crates_rs/omega_context_verify/Cargo.toml`: Pin `ed25519-dalek = "=3.0.0"` (upgraded/pinned from `2.2` in `omega_context_verify/Cargo.toml`).
   - `omega_engine/crates_rs/omega_context_verify/src/lib.rs`: Adds `ParentDir` (`..`) path-traversal rejection in `copy_tree` before copying bundle directories.
   - `omega_engine/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs` (`#1778`): Adds `"run_elab"`, `"run_meta"`, and `"run_tac"` to `DEFAULT_FORBIDDEN_CONSTRUCTS` and enforces `MANDATORY_FORBIDDEN_CONSTRUCTS = ["run_cmd", "run_elab", "run_meta", "run_tac"]` in `scan_lean_sources` regardless of caller-supplied lists.
   - `omega_engine/crates_rs/Cargo.lock`: Post-`ac437050` lockfile updates on `[MAIN_ea049b0a]` (`#1784`/`#1785`, `75,959 -> 78,950` bytes), distinct from the `[LOCAL_WIP]` dirty addition of `"hmac"` (`0.12`) under `omega_policy`.

2. **Uncommitted `[LOCAL_WIP]` Dirty-Tree Edits (9 M3 files in `C:\Users\a343o\source\repos\anomalon\`):**
   - `[LOCAL_WIP]` `omega_engine/crates_rs/omega_sandbox/src/windows.rs` (**+987 lines**): Replaces `std::process::Command` spawning with a full **Windows Restricted Token + Explicit Handle-List** launcher (`restrict_current_token` via `CreateRestrictedToken` with `SANDBOX_INERT`, `WIN_BUILTIN_ADMINISTRATORS_SID` set `SE_GROUP_USE_FOR_DENY_ONLY`, deleting all privileges except `SeChangeNotifyPrivilege`, restricting to user + enabled groups + `WIN_RESTRICTED_CODE_SID`; `StartupInfoExW` + `UpdateProcThreadAttribute(PROC_THREAD_ATTRIBUTE_HANDLE_LIST)` so only stdin/stdout/stderr pipes are inherited; `CreateProcessAsUserW(..., CREATE_SUSPENDED | CREATE_NO_WINDOW | CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT, ...)` + `RestrictedChild` handle lifecycle).
   - `[LOCAL_WIP]` `omega_engine/crates_rs/omega_symbol_game/src/challenge.rs`, `omega_engine/crates_rs/omega_symbol_game/src/invoke/workflow.rs`, `omega_engine/crates_rs/omega_symbol_game/src/invoke/tests.rs`, `omega_engine/crates_rs/tests/omega_symbol_game/challenge_commit_reveal.rs`: Adds `canonical_hidden_case_manifest` / `hidden_case_manifest_sha256` and `verify_challenge_commitment_binding`, closing a commit-reveal gap where `run_challenge_score` previously did not bind `JudgePacketV1.hidden_cases` back to `JudgeCommitmentV1.manifest_sha256` or check `committed_at_utc`/`operator`/`version`.
   - `[LOCAL_WIP]` `omega_engine/crates_rs/omega_symbol_game/src/report_operation.rs`: Replaces direct `LicensingBoundary.mint(&proposal, &invariants)` with `EvaluatorKeyStore` (`REPORT_EVALUATOR = "omega_wdp::genesis_report_runtime::verify"`), producing a MAC-certified packet (`keys.certify(...)`) before `LicensingBoundary.mint(keys, &packet)` and `commit(&mut current, &post, &license, &keys)` (paired with M4 `[LOCAL_WIP]` changes in `omega_policy` and `omega_engines`).
   - `[LOCAL_WIP]` `omega_engine/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs`: Adds `run_tac`, `run_elab`, `run_meta` enforcement into `DEFAULT_FORBIDDEN_CONSTRUCTS` and `scan_lean_sources` (note: `[MAIN_ea049b0a]` already resolved this same defect class via `MANDATORY_FORBIDDEN_CONSTRUCTS` including `run_cmd` + `run_elab` + `run_meta` + `run_tac`, so the local WIP patch will conflict on rebase with `ea049b0a`).
   - `[LOCAL_WIP]` `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/peak.rs` & `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/reduction.rs`: Adds hard host caps `HOST_PEAK_STEP_BUDGET = 10_000`, `HOST_PEAK_TERM_CHARS = 8_192`, and a 256-rule cap in `collect_rule_obligations` so producer-supplied `step_budget` or exponential rewrite expansions cannot exhaust host memory/CPU.

---

## 5. Explicit File Inventory

### 5.1 Workspace & Test Manifests (2 files)

| File | Role |
|---|---|
| `omega_engine/crates_rs/Cargo.toml` | Workspace manifest (60 members: 59 crates + `tests`, resolver v2, release overflow checks) |
| `omega_engine/crates_rs/tests/Cargo.toml` | `omega_engine_tests` manifest (`e2e_tests`, `integration_tests`) |

### 5.2.1 Crate `omega_woland` (128 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_woland/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_woland/src/abstention_receipt.rs` | Typed receipts, witnesses, and number-free JSON envelopes for the Woland report-descent and F_2 parity obstruction gate. |
| `omega_engine/crates_rs/omega_woland/src/act_capture.rs` | Shared source-owned seat provenance and checked candidate-list witness bytes. |
| `omega_engine/crates_rs/omega_woland/src/action_observation_checker.rs` | Woland checker over the v2 action-set owner. The request is host-supplied and trusted; |
| `omega_engine/crates_rs/omega_woland/src/algorithm_metadata.rs` | Scoped exact cochain metadata validation; no claim about a global cover. |
| `omega_engine/crates_rs/omega_woland/src/authorization.rs` | Act VII selection and authorization over checked evidence and injected sinks. This gate consumes checker facts; authenti |
| `omega_engine/crates_rs/omega_woland/src/bin/woland_check_gate.rs` | Run a verifier under a declared check-output contract. AuthorityEffect: None. Usage: |
| `omega_engine/crates_rs/omega_woland/src/bin/woland_dialectic.rs` | Stdin command, stdout local-profile JSON receipt plus LF. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/bin/woland_gluing_check.rs` | Host interface for the teamwork gluing checkpoint. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/bout_auxiliary.rs` | Source sieve diagnostics, unverified sandbox reporting and re-entry genealogy. |
| `omega_engine/crates_rs/omega_woland/src/bout_boundary.rs` | Journal/custody boundary around injected acts. This is not the seven-act runner. |
| `omega_engine/crates_rs/omega_woland/src/bout_claim_terms_gate.rs` | Live Woland bout bridge into 'omega_solvers::cert_claim_terms_gate::run_non_lying_solver_gate' |
| `omega_engine/crates_rs/omega_woland/src/candidate_checks.rs` | Ordered candidate-check application flow and exact audit-step emission. |
| `omega_engine/crates_rs/omega_woland/src/candidate_proposals.rs` | Act III: immutable content-bound proposals and source cheap-gate history. |
| `omega_engine/crates_rs/omega_woland/src/carrier.rs` | Exact JSON carrier admission; topology data delegates computation to scoring ports. |
| `omega_engine/crates_rs/omega_woland/src/carrier_digits.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_woland/src/carrier_framing.rs` | Act I: carrier admission precedes history and synthetic perception. |
| `omega_engine/crates_rs/omega_woland/src/check_output_gate.rs` | Typed check output: a declared contract over the verifier's stdout receipt. Woland's host acceptance check used to read  |
| `omega_engine/crates_rs/omega_woland/src/checker_ports.rs` | Checker contracts owned by Woland. Concrete host checkers are injected. |
| `omega_engine/crates_rs/omega_woland/src/claim_terms.rs` | Engine claims with terms and a receipt, checked by the DAG terms rules. Port of omega_codex DER-13000 ('lean4/Reasoning/ |
| `omega_engine/crates_rs/omega_woland/src/complete_bout.rs` | Seven-act application controller. IO and independent checks are injected. |
| `omega_engine/crates_rs/omega_woland/src/council.rs` | Council YAML assembly over existing immutable Arena records. |
| `omega_engine/crates_rs/omega_woland/src/council_layout_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland/src/custody.rs` | Seat custody with write-ahead guards. No infrastructure dependencies. |
| `omega_engine/crates_rs/omega_woland/src/descent_gate.rs` | Authoritative Stage A / Stage B report-descent and F_2 parity obstruction gate. Live collapse sites governed by this mod |
| `omega_engine/crates_rs/omega_woland/src/dialectic.rs` | Seven-act dialectic kernel. Depth is capped at 5. AuthorityEffect: None. This is not the live bout runner in 'complete_b |
| `omega_engine/crates_rs/omega_woland/src/evidence.rs` | Exact carrier measurements and byte-bound candidate checks. Certificate/verdict facts come from injected checkers; these |
| `omega_engine/crates_rs/omega_woland/src/evidence_parse.rs` | Semantic admission of checker receipts and fenced critic findings. A parsed receipt states a verdict; reproduction/authe |
| `omega_engine/crates_rs/omega_woland/src/exact.rs` | Exact wire integers and quoted rationals; no floating-point money path. |
| `omega_engine/crates_rs/omega_woland/src/gateway.rs` | Ordered model attempts and exact admission; transports, ledger and clock are injected. |
| `omega_engine/crates_rs/omega_woland/src/gauge_break.rs` | Act IV: bounded diagnostic stagnation triggers a cochain-preserving lift. |
| `omega_engine/crates_rs/omega_woland/src/gluing_wal.rs` | Crash-recoverable, fsynced, hash-chained Write-Ahead Log (WAL) for cross-layer presheaf constant gluing and 'ReportQuery |
| `omega_engine/crates_rs/omega_woland/src/independent_witness.rs` | Act V: byte-bound critic turns and ordered candidate elimination. Model findings remain unverified; a reported authority |
| `omega_engine/crates_rs/omega_woland/src/instruction_plan.rs` | Bounded, non-authorizing transport for exact ordered OEWAS instruction bodies. Native host verifies signed admission bef |
| `omega_engine/crates_rs/omega_woland/src/intergates.rs` | Bounded native port of the existing ten PFP diagnostic predicates. Numeric JSON tokens are compared as exact decimal rat |
| `omega_engine/crates_rs/omega_woland/src/intergates_source_contract.rs` | Finite source-contract profile; legacy diagnostics remain in intergates.rs. Observations are supplied by the host. Signa |
| `omega_engine/crates_rs/omega_woland/src/jcs.rs` | RFC 8785 subset: sorted objects, no insignificant whitespace, no IEEE numbers. |
| `omega_engine/crates_rs/omega_woland/src/journal.rs` | Pure write-ahead vocabulary and ordered crash inventory. Single writer. |
| `omega_engine/crates_rs/omega_woland/src/journal_store.rs` | Fsynced JSONL adapter. Reads damaged lines without promoting them to events. |
| `omega_engine/crates_rs/omega_woland/src/kernel_observation.rs` | Authenticated, source-bound Lake execution; the existing native audit owns axiom parsing. |
| `omega_engine/crates_rs/omega_woland/src/ledger.rs` | Explicit append-only JSONL ledger. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/lib.rs` | Woland specialization over generic Arena ports. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/literature_receipt.rs` | Bibliographic binding receipt. AuthorityEffect: None. Digests bind the pipe-joined fields and local-profile bibliographi |
| `omega_engine/crates_rs/omega_woland/src/mam.rs` | MAM: the Retinue's story of one run, as Markdown, LaTeX and PDF. The story is a deterministic function of the bundle's ' |
| `omega_engine/crates_rs/omega_woland/src/mam_voices_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland/src/model_json.rs` | Strict decoder for JSON that arrives in model text (ticket WH-05). One duplicate-key screen, moved here from 'intergates |
| `omega_engine/crates_rs/omega_woland/src/native_gate_summary.rs` | Native gate summary: coverage, residuals and the all-pass verdict derived from retained native envelopes. This is the si |
| `omega_engine/crates_rs/omega_woland/src/novella.rs` | Evidence-led rendering with exact captured text and source-order records. |
| `omega_engine/crates_rs/omega_woland/src/observation_identity.rs` | Count the same observation once (port of omega_codex DER-13001). Engine form of omega_codex 'lean4/Reasoning/Observation |
| `omega_engine/crates_rs/omega_woland/src/obstruction_identification.rs` | Act II: exact scorer delegation and source-ordered obstruction audit. |
| `omega_engine/crates_rs/omega_woland/src/oears_job.rs` | The OEARS job state machine of the Woland research host. 'omega_engine_woland.domain.research.job' transition table and  |
| `omega_engine/crates_rs/omega_woland/src/oewas_oeeis_bridge.rs` | Sovereign Rust bridge connecting 'omega_epistemic_immune_system' (OEEIS), 'omega_operads' (OEWAS), and 'omega_woland' (O |
| `omega_engine/crates_rs/omega_woland/src/out_of_model_guard.rs` | An extraction that copies real tokens onto the wrong pair is not caught here. The guard grants nothing and calls no prov |
| `omega_engine/crates_rs/omega_woland/src/pfp_gateway.rs` | Active native model boundary: PFP task turns over the existing route/account ledger. |
| `omega_engine/crates_rs/omega_woland/src/pinned_derivation_dag_17dab78b.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland/src/primary_gates.rs` | Executable bounded predicates for 22 primary and three empirical PFP gates. Missing finite witnesses HOLD. The optional  |
| `omega_engine/crates_rs/omega_woland/src/process_observation.rs` | Finite owning-host process observations authenticated relative to configured EIS trust. |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/mod.rs` | Anthropic Messages API transport with the advisor and code-execution server tools and |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/raw_store.rs` | Write-once custody for raw provider replies. Every reply, success or error, is written before it is parsed, so no model  |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/request.rs` | Messages API request bodies, including the advisor and code-execution server tools. |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/response.rs` | Messages API replies: typed blocks for what the host reads, raw blocks for history. |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/tool_round.rs` | Returning client tool results for a turn that requested several tools at once. The reply to an assistant turn with 'tool |
| `omega_engine/crates_rs/omega_woland/src/providers/anthropic/transport.rs` | The Anthropic Messages transport: quote, gate, send, persist, parse. Order of operations for one call: |
| `omega_engine/crates_rs/omega_woland/src/providers/budget.rs` | Integer micro-USD quotes bound to effective, observed and expiring price evidence. |
| `omega_engine/crates_rs/omega_woland/src/providers/credentials.rs` | Explicit file first, inherited environment second; no directory search or environment writes. |
| `omega_engine/crates_rs/omega_woland/src/providers/direct.rs` | Direct OpenAI-compatible chat transport for OpenAI, Groq and Cerebras. 'provider', 'grammar') and sends 'max_completion_ |
| `omega_engine/crates_rs/omega_woland/src/providers/mod.rs` | Provider credentials and bounded transport. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/providers/provider_output_schema_cases.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland/src/providers/request.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_woland/src/providers/transport.rs` | HTTP lives only here. TLS verification and inherited proxy configuration stay enabled. |
| `omega_engine/crates_rs/omega_woland/src/receipt.rs` | Fail-closed receipt. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/recovery.rs` | Startup closure through a domain port; no cause or cost is inferred. |
| `omega_engine/crates_rs/omega_woland/src/render_record.rs` | Source-ordered presentation data; never canonical certificate or money data. |
| `omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs` | The one host-owned budget ledger for a research run. Every dispatch reserves its worst case before anything is sent: one |
| `omega_engine/crates_rs/omega_woland/src/research_loop/canonical.rs` | Canonical JSON bytes and 'sha256:' digests for loop artifacts. The byte form matches the pack's Python oracle, |
| `omega_engine/crates_rs/omega_woland/src/research_loop/invalidation.rs` | Dependency-aware invalidation for incremental repair. The evidence graph maps each node (source, claim, report, review)  |
| `omega_engine/crates_rs/omega_woland/src/research_loop/mission.rs` | Mission admission: the fixed contract a research run is held to. The fourteen 'mission_required' fields of 'researcher_w |
| `omega_engine/crates_rs/omega_woland/src/research_loop/mod.rs` | Host controller for the WF_RESEARCH_PFP research loop. The loop runs produce → freeze → evaluate → challenge → repair ov |
| `omega_engine/crates_rs/omega_woland/src/research_loop/occurrence.rs` | Execution occurrences: one attempt at one stage of one round. The prompt tree is fixed containment; rounds and retries a |
| `omega_engine/crates_rs/omega_woland/src/research_loop/pack.rs` | The research workflow folder, checked against this controller. The folder ('omega_engine_education/documentation/030_... |
| `omega_engine/crates_rs/omega_woland/src/research_loop/phase.rs` | The nine loop phases and the PFP stages each one runs. |
| `omega_engine/crates_rs/omega_woland/src/research_loop/response_schema.rs` | A bounded JSON Schema 2020-12 validator for model responses. It covers the keywords the research packets' response schem |
| `omega_engine/crates_rs/omega_woland/src/research_loop/routing.rs` | Host routing: the disposition of a completed round. The model's stage 8 output is an advisory evidence plan; nothing in  |
| `omega_engine/crates_rs/omega_woland/src/research_loop/state.rs` | The research-loop state machine. One round runs the eight PFP stages in order. Models and IDE agents deliver stages 1–4 |
| `omega_engine/crates_rs/omega_woland/src/research_policy.rs` | Research repair policy for the Woland paper run graph. 'omega_engine_woland.domain.services.paper_run', 'domain.research |
| `omega_engine/crates_rs/omega_woland/src/residual_ledger.rs` | Act VI: residual declaration and injected failure-history updates. Recorded history is not host-reproduced antibody admi |
| `omega_engine/crates_rs/omega_woland/src/residual_licensing.rs` | Residual laws and the licensing boundary of the Woland residual algebra. 'omega_engine_woland.domain.residual_algebra' m |
| `omega_engine/crates_rs/omega_woland/src/routing.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_woland/src/run_folder_store.rs` | Filesystem adapter for historical bundles and consolidated UNS/DDC/UTS/MAM bundles. |
| `omega_engine/crates_rs/omega_woland/src/run_persistence.rs` | Content-addressed run custody through an injected artifact transaction port. |
| `omega_engine/crates_rs/omega_woland/src/run_reporting.rs` | Deterministic UNS/UTS projections of captured run history, never new verdicts. |
| `omega_engine/crates_rs/omega_woland/src/scene_orchestration.rs` | Bounded request-bound PFP scenes between the mandatory seven acts. Every visit calls actual seats and replays its gate.  |
| `omega_engine/crates_rs/omega_woland/src/scene_plan.rs` | Declared scene plans: the order of a run as finite data that the host walks. A plan is an existing 'omega.oeas.scene-gra |
| `omega_engine/crates_rs/omega_woland/src/scoring_ports.rs` | Woland-owned carrier scoring port; concrete certifiers are injected. |
| `omega_engine/crates_rs/omega_woland/src/seat_cover.rs` | Host-declared seat cover. NoGlue is a seat-section result and not an instance obstruction. |
| `omega_engine/crates_rs/omega_woland/src/sign_gauge_endpoints.rs` | E2 and E3 read 'GuardedVerdict' and 'parity_certificate'. They do not solve the instance by a second method. |
| `omega_engine/crates_rs/omega_woland/src/skill_run.rs` | Skill-authored run validation and byte-bound persistence. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/soundness.rs` | Woland's live LGGR soundness decision. The recorded verdict is ['lggr_v::check_soundness'] on the carrier |
| `omega_engine/crates_rs/omega_woland/src/specialization.rs` | 'SwarmSpecializationV1': the contract every Woland swarm declares. A specialisation names its ancestry (Woland first), i |
| `omega_engine/crates_rs/omega_woland/src/stage/canonical.rs` | Canonical identities for the pure Arena domain. No authority is granted. |
| `omega_engine/crates_rs/omega_woland/src/stage/ddc.rs` | Arena DDC actions reuse the sovereign calculus alphabet directly. |
| `omega_engine/crates_rs/omega_woland/src/stage/ddc_tape_evaluator.rs` | Discrete Difference Calculus (DDC) Tape Evaluator in compiled Rust. Enforces: - Exact integer/rational step differential |
| `omega_engine/crates_rs/omega_woland/src/stage/diagnostics.rs` | Synthetic SBE reports are diagnostics, never certificates or authority. |
| `omega_engine/crates_rs/omega_woland/src/stage/emission.rs` | Ordered Intelligence Spine emission. Concrete sinks and the clock are injected. |
| `omega_engine/crates_rs/omega_woland/src/stage/evaluation.rs` | Frozen evaluator coordinates and exact weighted valuation, with no authority effect. |
| `omega_engine/crates_rs/omega_woland/src/stage/exact.rs` | Exact quoted rational wire values shared by Arena and its specializations. |
| `omega_engine/crates_rs/omega_woland/src/stage/file_adapters.rs` | Concrete single-process history and lossless cemetery storage. Failure counts are observations; they do not admit immune |
| `omega_engine/crates_rs/omega_woland/src/stage/genealogy.rs` | Immutable cemetery, failure-count and lineage metadata. These records do not verify defects, admit detectors or mint aut |
| `omega_engine/crates_rs/omega_woland/src/stage/mod.rs` | The stage that runs a Woland bout: the generic arena contracts formerly in 'omega_woland'. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/stage/numpy_rng.rs` | Narrow NumPy 2.5.3 SeedSequence(u32), PCG64 and double normal compatibility. BSD-3-Clause / PCG MIT notices are retained |
| `omega_engine/crates_rs/omega_woland/src/stage/numpy_ziggurat.rs` | NumPy 2.5.3 double ziggurat constants; exact IEEE-754 bit encodings. Source: numpy/random/src/distributions/ziggurat_con |
| `omega_engine/crates_rs/omega_woland/src/stage/oscillation.rs` | Proposal-token similarity and per-scene circuit breaking; distances carry no authority. |
| `omega_engine/crates_rs/omega_woland/src/stage/packets.rs` | Immutable packets used by the deterministic scheduler. |
| `omega_engine/crates_rs/omega_woland/src/stage/ports.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_woland/src/stage/receipt_replay.rs` | Strict run receipt ingress and independent scheduler replay. |
| `omega_engine/crates_rs/omega_woland/src/stage/run.rs` | Bounded progress, stop conditions and causally ordered run state. |
| `omega_engine/crates_rs/omega_woland/src/stage/run_swarm.rs` | Generic circuit execution through injected ports; no invented evaluation or DDC evidence. |
| `omega_engine/crates_rs/omega_woland/src/stage/scheduler.rs` | Deterministic N=1 causal scheduler and replay, independent of provider or character lore. |
| `omega_engine/crates_rs/omega_woland/src/stage/synthetic_diagnostic.rs` | Concrete deterministic synthetic SBE adapter; no verification or authority. NumPy 2.5.3 random-stream compatibility, sha |
| `omega_engine/crates_rs/omega_woland/src/stage/topology.rs` | Immutable topology records. Deserialization checks content before binding identity. |
| `omega_engine/crates_rs/omega_woland/src/supplied_time.rs` | Caller-supplied time text ('now_utc') at the Woland ingress. Empty means the caller supplied no time, and the compositio |
| `omega_engine/crates_rs/omega_woland/src/teamwork/finding.rs` | Typed, scoped teamwork findings (Woland review 2026-11-12, F11). A finding is a record '{claim, scope, evidence_ref}'. T |
| `omega_engine/crates_rs/omega_woland/src/teamwork/gluing_checkpoint.rs` | Checks declared teamwork constants in a replayable ledger. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/teamwork/mod.rs` | Teamwork measurement and scheduling, exact. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland/src/teamwork/mt19937.rs` | The Mersenne Twister as CPython's 'random.Random(int)' seeds and draws it. Thompson draws must replay bit for bit from t |
| `omega_engine/crates_rs/omega_woland/src/teamwork/seat_marginal.rs` | Exact leave-one-out of host-reproduced findings per model seat. This is accounting on the statuses the caller already re |
| `omega_engine/crates_rs/omega_woland/src/teamwork/yardstick.rs` | The yardstick: how often an arm is right, and what each correct answer costs, exactly. |
| `omega_engine/crates_rs/omega_woland/src/wire_json.rs` | Pure source-compatible sorted, spaced ASCII JSON for durable wire records. |

### 5.2.2 Crate `omega_woland_bench` (29 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_woland_bench/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_woland_bench/config/admission_rule_a.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland_bench/config/phase1_spec.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_woland_bench/README.md` | Pinned fixture/data/spec (md) |
| `omega_engine/crates_rs/omega_woland_bench/src/answer.rs` | The typed answer every arm returns. AuthorityEffect: None. The answer travels as a strict JSON object inside the PFP 'an |
| `omega_engine/crates_rs/omega_woland_bench/src/arms.rs` | Prompt texts for each arm and the host's keyless carrier check. the sealed key reaches a model. |
| `omega_engine/crates_rs/omega_woland_bench/src/bin/woland_bench.rs` | 'woland_bench': freeze, estimate, run, replay, report and dry-run scripts for the Omega Exam lane 1 bench. AuthorityEffe |
| `omega_engine/crates_rs/omega_woland_bench/src/composite.rs` | T9a composites: prompts holding marked sub-prompts, some seen before. instance with its own sealed key. Seen parts are b |
| `omega_engine/crates_rs/omega_woland_bench/src/ddc_rows.rs` | DDC rows for one bench attempt: C (model reads the carrier), E or M (host solves or refuses), T (host terminalizes). Aut |
| `omega_engine/crates_rs/omega_woland_bench/src/disguise.rs` | Five wordings of one family: four share the Z2 obstruction, Condorcet is the out-of-family control. AuthorityEffect: Non |
| `omega_engine/crates_rs/omega_woland_bench/src/error.rs` | Typed bench refusals. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland_bench/src/grade.rs` | Exact host grading: six outcome classes plus extraction. AuthorityEffect: None. Grading reads the instance truth only af |
| `omega_engine/crates_rs/omega_woland_bench/src/host_solve.rs` | Host solves on an extracted carrier: two independent F2 code paths. (over 'omega_number_theory::gf2'); 'host_solve_indep |
| `omega_engine/crates_rs/omega_woland_bench/src/instance.rs` | Seeded Z2 sign graphs, information defects and Condorcet controls. instance; the grader re-derives it independently. Gen |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/formulary.rs` | The bench formulary under admission rule A. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/mine.rs` | Turn one settled W failure into a proposed operand. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/mod.rs` | The learning loop: mine a W failure into an operand, screen it against a sealed self panel, admit it under rule A, slot  |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/reuse.rs` | The T9a reuse index: exact part text to a checked earlier answer. sees the same index. Only host-checked W answers grade |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/transport.rs` | Host transport of a learned operand into another disguise. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland_bench/src/learn/warm.rs` | The W-warm learner, wired into the runner as hooks. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_woland_bench/src/ledger.rs` | The bench ledger: a hash-chained append-only log with closed record kinds. the run id and the manifest digest, so a reco |
| `omega_engine/crates_rs/omega_woland_bench/src/lib.rs` | Omega Exam lane 1: finite Z2 sign/gauge problems in disguise. exactly with 'omega_homology' and an independent 'GaugeBoa |
| `omega_engine/crates_rs/omega_woland_bench/src/manifest.rs` | The frozen run manifest and the sealed per-instance answer keys. instance texts, model pin, caps, one SHA-256 commitment |
| `omega_engine/crates_rs/omega_woland_bench/src/model_port.rs` | The one door to a model: a live direct router or a scripted stand-in. prices and grades nothing. Keys are held by the tr |
| `omega_engine/crates_rs/omega_woland_bench/src/replay.rs` | Offline replay: recompute every settled call, triple, grade, reuse hit and admission from the stored bytes, with no mode |
| `omega_engine/crates_rs/omega_woland_bench/src/report.rs` | Raw-count report of one replayed run. Integers only: every ratio is a '[quotient, remainder]' pair. AuthorityEffect: Non |
| `omega_engine/crates_rs/omega_woland_bench/src/runner.rs` | The resumable bench runner: one triple (instance, arm, sample) at a time. and an 'intent' record; every reply's bytes ar |
| `omega_engine/crates_rs/omega_woland_bench/src/script.rs` | Dry-run scripts: canned model replies built from the sealed keys, so the whole pipeline runs with no network and no spen |
| `omega_engine/crates_rs/omega_woland_bench/src/seed.rs` | Deterministic integer stream from a seed. AuthorityEffect: None. Word 'i' is the first eight bytes, little-endian, of |

### 5.2.3 Crate `omega_symbol_game` (131 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_symbol_game/build.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_symbol_game/context/observation_cost.codex_pin.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game/src/anthropic_host.rs` | The Anthropic Messages transport as a Symbol Game host action. The outcome says what happened to the request, which deci |
| `omega_engine/crates_rs/omega_symbol_game/src/anti_skill_host.rs` | Closed compiled truth-boundary detector snapshot; never admission evidence. The adapter validates the existing semantic  |
| `omega_engine/crates_rs/omega_symbol_game/src/architecture_dag.rs` | Read current repository artifacts before accepting an ownership DAG record. |
| `omega_engine/crates_rs/omega_symbol_game/src/arms.rs` | Matched Arms Harness and Statistics Validator (U08). Enforces: - Matched arms comparison invariant: |
| `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi2.rs` | JSON line adapter for the canonical finite rational Phi2 (degree-2 obstruction) verifier. |
| `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi3.rs` | JSON line adapter for the canonical finite rational Phi3 (degree-3 obstruction & Bianchi) verifier. |
| `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_phi4.rs` | JSON line adapter for the canonical finite rational Phi4 (degree-4 obstruction & Pontryagin/curvature) verifier. |
| `omega_engine/crates_rs/omega_symbol_game/src/bin/verify_wall_functionals.rs` | Replay only the exact functional claims in an omega_id_run wall deposit. This is designed to pair with independent struc |
| `omega_engine/crates_rs/omega_symbol_game/src/certifiers.rs` | Sovereign certifier integrations bridging omega_certifiers into the Symbol Game host. |
| `omega_engine/crates_rs/omega_symbol_game/src/challenge.rs` | Challenge Packet Runner with Commit-Reveal (U07). Enforces: - Commit-reveal protocol: JudgeCommitmentV1 before FreezeRec |
| `omega_engine/crates_rs/omega_symbol_game/src/coda.rs` | Input-bound CODA-CODA_GTLA pipeline evaluation across the runtime seam. Grounded in CODA-CODA_GTLA (Definitions D01/D02, |
| `omega_engine/crates_rs/omega_symbol_game/src/context/admission.rs` | Raw-byte admission for context requests (ticket EC-09a). The body is admitted in one pass by the shared screen ('jcs_sub |
| `omega_engine/crates_rs/omega_symbol_game/src/context/attestation.rs` | Build attestation at the context seam (ticket EXE-03). At start the host hashes its own executable and compares it with  |
| `omega_engine/crates_rs/omega_symbol_game/src/context/limits.rs` | Accepted limits for context operations (CTX-03). The pilot runs synchronously within its finite caps. It enforces one |
| `omega_engine/crates_rs/omega_symbol_game/src/context/mod.rs` | Computation-context seam: one typed path from raw request bytes to a defined operation and a total 'ContextOutcome' (mil |
| `omega_engine/crates_rs/omega_symbol_game/src/context/observation_cost.rs` | The pilot operation: priced observation cost (P4, Codex GEN-WDP-47, WDP section 14.6), with its input contract IC-1 to I |
| `omega_engine/crates_rs/omega_symbol_game/src/context/record.rs` | Execution records at the context seam (ticket EXE-01). With records configured, every context request writes one |
| `omega_engine/crates_rs/omega_symbol_game/src/context/refusal.rs` | The closed refusal vocabulary of context operations (CTX-01). |
| `omega_engine/crates_rs/omega_symbol_game/src/context/registry.rs` | The computation-context operation contract and its closed registry (CTX-01). An operation declares its owner, effects, b |
| `omega_engine/crates_rs/omega_symbol_game/src/context/replay.rs` | Offline replay entry for the separate verifier (ticket RPL-01). 'omega_symbol_game context-replay <operation>' reads rec |
| `omega_engine/crates_rs/omega_symbol_game/src/continuum.rs` | Input-bound finite continuum/meta-theory receipts. Arithmetic lives in native owners. |
| `omega_engine/crates_rs/omega_symbol_game/src/coupled_relational_operad.rs` | Native exact verification of coupled bipartite ('D_2 x D_3', 'D_3 x D_3') and tripartite ('D_3 x D_3 x D_3') pure relati |
| `omega_engine/crates_rs/omega_symbol_game/src/daemon.rs` | Persistent stdio daemon for high-speed NDJSON runtime invocation. |
| `omega_engine/crates_rs/omega_symbol_game/src/ddc.rs` | DDC tape verification runtime action. Evaluates the 8-letter DDC tape automaton against letter step laws, |
| `omega_engine/crates_rs/omega_symbol_game/src/decode_v2.rs` | Byte-level validation for the declared finite output language. V1 is unchanged. This receipt does not prove provider-sid |
| `omega_engine/crates_rs/omega_symbol_game/src/derivation_dag_witnesses.rs` | Exact finite and rational computational witnesses for the Pre-Genesis to Finite-QM |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/compile.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/machine.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/mod.rs` | Symbolic bytecode register machine and its grammar compiler. 'EPIC-OE-SYMGAM-002' asks for a closed opcode set, a bounde |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/bytecode/tests.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/coda.rs` | CODA layer bridges and the quarantine for speculative adapters. 'EPIC-OE-SYMGAM-014' states one invariant that does all  |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/dda.rs` | Discrete Deformation Calculus composition and the Meron cluster sign solver. 'EPIC-OE-SYMGAM-004' asks for DDA compositi |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/debate.rs` | Adversarial disagreement localization over a precommitment DAG. 'EPIC-OE-SYMGAM-007' asks for a 'PrecommitmentDAG' of im |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/grammar.rs` | Incremental token frontiers and grammar-aligned decoding. 'EPIC-OE-SYMGAM-003' asks for a token trie with dynamic maskin |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/guard.rs` | Rejection receipts and learned guard rails. The Cemetery keeps every refused candidate losslessly. This module reads it |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/library.rs` | Research-library custody: the census, the evidence ceiling, and the deduplication invariant. |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/manifold.rs` | Constraint pressure, thermodynamic annealing, and grammar termination. 'EPIC-OE-SYMGAM-008' asks for a 'ConstraintPressu |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/mod.rs` | Epic modules for the Symbol Game. |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/modular.rs` | Integer modular arithmetic shared by Rust-side Symbol Game re-derivations. |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/ooutwire.rs` | The Ooutwire ingestion manifest and the glyph game registry. 'EPIC-OE-SYMGAM-016'. Both YAML files this epic names are * |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/probing.rs` | Prompt topology probing: discrete curvature, exactly. 'EPIC-OE-SYMGAM-013' asks for local curvature, defect cartography, |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/retraction.rs` | The seven-act retraction engine, its descent validator, and the Cemetery. 'EPIC-OE-SYMGAM-005' asks for a seven-act stat |
| `omega_engine/crates_rs/omega_symbol_game/src/epics/transport.rs` | Functorial carrier transport with exact loss accounting. 'EPIC-OE-SYMGAM-006' asks for 'SimplicialMorphism', functorial  |
| `omega_engine/crates_rs/omega_symbol_game/src/foundation/dda.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/foundation/extension.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/foundation/packet.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/foundation/repair.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/foundation.rs` | Primitive-first, exact finite foundation for the Symbol Game. This module is deliberately additive. It does not particip |
| `omega_engine/crates_rs/omega_symbol_game/src/functional.rs` | Input-bound exact functional evaluation across the runtime seam. CODA-FOC Layer 1 at the process boundary. A caller send |
| `omega_engine/crates_rs/omega_symbol_game/src/genesis.rs` | Genesis stratification 'G0 -> G1 -> G2', observer regimes, and the Landau quiz. The point of stratifying is to stop a la |
| `omega_engine/crates_rs/omega_symbol_game/src/genesis_reports.rs` | Bounded native transport for Genesis admission reports. No filesystem I/O. |
| `omega_engine/crates_rs/omega_symbol_game/src/genesis_resolution.rs` | Bounded, input-bound Genesis potential certificates from the existing exact solver. |
| `omega_engine/crates_rs/omega_symbol_game/src/glyph_trajectory.rs` | Bounded native execution of declared glyph-game turns. Registry metadata chooses an allowlisted native verifier, never a |
| `omega_engine/crates_rs/omega_symbol_game/src/graph.rs` | Bound graph evaluation on the existing projection and LGGR rails. |
| `omega_engine/crates_rs/omega_symbol_game/src/host/frontier.rs` | Replayed guard compilation and exact candidate fingerprint masking. |
| `omega_engine/crates_rs/omega_symbol_game/src/host/intake.rs` | Request profile validation and explicit source-evidence binding grades. |
| `omega_engine/crates_rs/omega_symbol_game/src/host/prime_execution.rs` | Exact Prime 0/1/2 execution, witness commitments and typed mathematical refusals. |
| `omega_engine/crates_rs/omega_symbol_game/src/host.rs` | Prime-host orchestration. Intake fences precede exact execution and evidence sealing. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/council.rs` | OEGOV003 council decision actions. AuthorityEffect: None. 'council_standard_decision' decides 'standard-proposal-v1' and |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/decode_controls.rs` | C005 decode-control checks through the runtime seam. AuthorityEffect: None. 'c005_verify_consistency', 'c005_verify_cycl |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/evidence.rs` | Candidate-bound evidence, patch admission and source/Lean audit dispatch. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/exact.rs` | Native exact mathematics and certificate verification; no transport or host I/O. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/level_engine.rs` | Level Engine checks through the runtime seam. AuthorityEffect: None. 'level_engine' takes '{"family": "ladder" / "bind"  |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/majorana_math.rs` | Bounded wire adapters for the paper's native math owners. No local solvers. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_functional.rs` | Bounded transport to canonical finite functional calculations. Inputs and results use canonical rational strings; no ari |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_homology.rs` | Wire validation for the canonical exact homological-perturbation owner. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/native_matrix.rs` | Bounded wire adapters to the canonical exact matrix implementations. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/normal_forms.rs` | Relational, topological, cancellation and boundary normal-form checks, and finite DPO rewriting. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/oeos.rs` | OEOS harness-event chain verification. AuthorityEffect: None. 'oeos_verify_event_chain' replays a task's harness-event c |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/operads.rs` | Skill-operad decisions through the runtime seam. AuthorityEffect: None. 'operad_compose' answers the smallest typed op t |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/paper_rules.rs` | Runtime wire for the research-paper rules. AuthorityEffect: None. The rules, text probes and review adjudication live in |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_aggregates.rs` | PFP run-root decision rules through the runtime seam. AuthorityEffect: None. Each action takes the flat request that |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_cochain.rs` | Tree-cochain repair and PFP retraction evidence through the runtime seam. Each action hands its payload to 'omega_homolo |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_gate.rs` | PFP fail-closed gate through the runtime seam. AuthorityEffect: None. 'pfp_fail_closed_gate' takes '{"operation": ..., . |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_immune.rs` | Legacy PFP immune turn loop through the runtime seam. AuthorityEffect: None. 'pfp_immune_turn_loop' takes one request wi |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_math.rs` | PFP mathematics actions moved out of Python. AuthorityEffect: None. - 'ast_dependency_complex_build': the exact dependen |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pfp_tower.rs` | PFP MSS-N tower actions through the runtime seam. AuthorityEffect: None. - 'pfp_tower_parse' takes '{"text", "profile":  |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/policy.rs` | Local-CI gate evaluation through the runtime seam. AuthorityEffect: None. 'local_ci_gate_evaluate' takes '{"request": "< |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/ports.rs` | Explicit host effects: provider, filesystem, Woland and subsystem adapter dispatch. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/pr_audit.rs` | PR-audit REFUTE/VERIFY decisions through the runtime seam. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/presentations.rs` | Build-bound rewrite presentations. Candidate inputs cannot replace these pins. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/qddc.rs` | Strict wire conversion for finite QDDC. Mathematical operations are native. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/qm_classical.rs` | Bounded experiment wire format; mathematics stays in sovereign owners. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/requests.rs` | Strict invocation DTOs and refusal encoding at the JSON boundary. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/tests.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/wire.rs` | Exact wire encodings and their declared digest profiles; no host I/O. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/woland_domain.rs` | Woland domain laws through the runtime seam. AuthorityEffect: None. 'woland_domain' takes '{"operation": <name>, ...}' a |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke/workflow.rs` | Sequential search, descent, composition and challenge orchestration over supplied values. |
| `omega_engine/crates_rs/omega_symbol_game/src/invoke.rs` | Unified runtime invocation dispatcher for cross-language FFI seam. |
| `omega_engine/crates_rs/omega_symbol_game/src/jcs.rs` | The bounded JSON byte screen shared with omega_woland and omega_policy. The context seam admits request bodies through ' |
| `omega_engine/crates_rs/omega_symbol_game/src/lggr.rs` | LGGR runtime actions for Symbol Game. Exposes exact evaluator-defect classification ('lggr_classify') and exact |
| `omega_engine/crates_rs/omega_symbol_game/src/lib.rs` | Atomic, evidence-only host for Symbol Game candidates. The host keeps 'SolveReceipt', 'ReplayedSolve', 'ControlState', a |
| `omega_engine/crates_rs/omega_symbol_game/src/main.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/mcp.rs` | Bounded MCP stdio transport. All tools execute the existing native owners. Transport success never promotes an outcome's |
| `omega_engine/crates_rs/omega_symbol_game/src/measurement_certificate.rs` | Input-bound finite measurement certificates for PO-000 section 7.8. This protocol checks declared arithmetic assumptions |
| `omega_engine/crates_rs/omega_symbol_game/src/model.rs` | One call to a free OpenRouter model through the repository's single call site ('omega_woland::providers::transport::Open |
| `omega_engine/crates_rs/omega_symbol_game/src/mssn_sn_stages.rs` | S(n) tower stage checks S(0) to S(6), moved from PFP 'sn_tower/sn_core.py'. These are the small finite models the PFP de |
| `omega_engine/crates_rs/omega_symbol_game/src/mssn_tower.rs` | MSS-N tower grammar, level activation and the pinned stage table. Moved from the PFP Python modules 'mathematics/tower/g |
| `omega_engine/crates_rs/omega_symbol_game/src/mssn_tower_tests.rs` | Golden parity for the MSS-N tower grammar and stage table. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game/src/pinned_permutation.rs` | Host-side finite permutation observations over compiled governance pins. The runtime dispatcher supplies the named prese |
| `omega_engine/crates_rs/omega_symbol_game/src/policy.rs` | Who may spend what, and what the engine remembers between requests. Three small pieces, all in memory, all behind a mute |
| `omega_engine/crates_rs/omega_symbol_game/src/port_host.rs` | Input-bound native application endpoints over existing domain crates. |
| `omega_engine/crates_rs/omega_symbol_game/src/prime.rs` | Prime 000 admission and replay runtime actions. |
| `omega_engine/crates_rs/omega_symbol_game/src/projection.rs` | Prompt-bound declared finite carrier projection. No semantic inference. |
| `omega_engine/crates_rs/omega_symbol_game/src/prompt_geometry_host.rs` | Wire adapter for the existing numerical density engine. No provider I/O. |
| `omega_engine/crates_rs/omega_symbol_game/src/protocol.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game/src/public_runs.rs` | Retention of public runs: every authorized request the website sends to 'serve' is kept as one sealed 'RunFolderV1', and |
| `omega_engine/crates_rs/omega_symbol_game/src/reply_control.rs` | Untrusted machine-block parsing and residual declaration checks. This preserves the swarm-facing Python contract, which  |
| `omega_engine/crates_rs/omega_symbol_game/src/report_operation.rs` | Runtime composition of the report checker, detached operator, policy and licensed engine. Persistent host custody remain |
| `omega_engine/crates_rs/omega_symbol_game/src/research_host.rs` | Research-loop operations on the 'woland_support' host surface. The loop's state is a checkpoint the caller holds and pas |
| `omega_engine/crates_rs/omega_symbol_game/src/review.rs` | Paper review v0: a bounded producer–critic loop over a paper's sections. 'plan' segments the paper (sections and paragra |
| `omega_engine/crates_rs/omega_symbol_game/src/run.rs` | One beta run: seed -> operad mining and QM reading -> PFP template -> one free-model proposal -> checks on the proposal. |
| `omega_engine/crates_rs/omega_symbol_game/src/server.rs` | HTTP front for the engine: 'POST /v1/analyze', 'POST /v1/workbench/*', 'POST /v1/review/*' (off unless 'PFP_REVIEW_ENABL |
| `omega_engine/crates_rs/omega_symbol_game/src/signed_transport.rs` | Bounded signed-gauge wire adapter over the sovereign holonomy certifier. |
| `omega_engine/crates_rs/omega_symbol_game/src/wdp_kernel.rs` | Existing host seam for the bounded WDP application certificate checker. |
| `omega_engine/crates_rs/omega_symbol_game/src/wdp_observation.rs` | Host seam for the bounded priced-observation planner 'omega_wdp::observation_cost' (ticket ANOM-INT-041). |
| `omega_engine/crates_rs/omega_symbol_game/src/wdp_packet.rs` | Host wire boundary for source-bound finite WDP packets. No filesystem reads. |
| `omega_engine/crates_rs/omega_symbol_game/src/wire_limits.rs` | Bounded transport preflight for programmatically supplied JSON values. Depth, node count and decoded text bytes are chec |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_checker.rs` | Host-owned finite C011 verification over exact candidate bytes. A checked finite primal/dual certificate is evidence; it |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_checker_tests.rs` | Native C011 composition contracts. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_command.rs` | 'omega_symbol_game woland run-bout' calls the in-process host. |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_custody.rs` | Woland's versioned storage cutover, independent of caller path claims. Activation binds custody metadata only; it grants |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_host.rs` | Native Woland composition root. Domain execution stays behind its owned ports. |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_live_admission.rs` | Verify and consume the operator's existing signed instruction decision before live IO. |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_scoring.rs` | Concrete exact carrier scorer over the existing native projection solver. |
| `omega_engine/crates_rs/omega_symbol_game/src/woland_support.rs` | Native boundaries for Woland's public Python DTO callers. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game/src/work.rs` | The work lane: host-funded Anthropic calls for real work. A workbench call may ask for 'provider: "anthropic"'. It is se |
| `omega_engine/crates_rs/omega_symbol_game/src/workbench_routes.rs` | 'POST /v1/workbench/{prepare,call,check,package,cancel}'. The pure work (task family, facts, operations, prompts, bindin |

### 5.2.4 Crate `omega_symbol_game_runtime` (80 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_symbol_game_runtime/build.rs` | Compile-time enforcement of the governance packet contracts. Every packet type and every user-defined type inside a pack |
| `omega_engine/crates_rs/omega_symbol_game_runtime/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/code_change.rs` | Code-change candidate rules: path fences, budgets, gate receipts, terminal. Ported from 'evaluate_code_change_candidate' |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/code_change_goldens.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/llm_turn.rs` | LLM-turn candidate rules: reply machine block, binding, budgets, terminal. Ported from 'evaluate_llm_turn_candidate', 'p |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/llm_turn_goldens.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules/tests.rs` | Golden parity with the Python decision cores, frozen before the port. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/aggregate_rules.rs` | Decision rules of the PFP code-change and LLM-turn run roots. The Python packet types ('omega_engine_pfp/domain/aggregat |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/answer.rs` | Checks on the model's answer string. These read what the model wrote; a DISCHARGED line is the model's own claim, never  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/canonical.rs` | Strict canonical encoding and length-delimited domain digests. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/prompt_operads.v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/review_checks.v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog/work_prices.v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/catalog.rs` | The prompt anti-pattern / healthy-operation catalog, read from JSON. The data lives in 'catalog/prompt_operads.v1.json'  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs` | Prompt-to-Cochain execution and evaluation contract (Architecture Review 16). Mathematical profile: oriented finite cell |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/commands.rs` | Sequential create, submit and candidate-bound gate evaluation commands. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/tests.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change/validation.rs` | Pure input, path-list and budget validation for code-change admission. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/code_change.rs` | Code Change Proposal, Patch candidate submission, and Gate validation. # What the run root binds, and what it cannot |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/curriculum.rs` | Curriculum and Self-Play Instance Generators (U23). Generates certified instances along declared difficulty axes: |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/decode_control.rs` | Exact decode control and logit-level intervention receipt verifier. Enforces: - Verification of carrier masks: all gener |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/density.rs` | The byte-feature density reading of a text: 'omega_engines::quantum::prompt_density'. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/diff_parser.rs` | Strict unified diff parser and security path validation. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/driver.rs` | Real Model-in-the-Loop Engine Turn Driver (U05). Enforces: - Strict descent contract: Frontier advances iff (Phi1, Gamma |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/f2.rs` | Exact finite 𝔽₂ linear algebra and the gauge trichotomy. Implements the decision procedure in merge spec section 4.5. Gi |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/homology_holonomy.rs` | Homology boundary closure and discrete holonomy loop evaluation. Sovereign delegation to 'omega_homology' and 'omega_hol |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/immune_fence.rs` | Render admitted, reviewed guidance without copying detector fixtures into prompts. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/interface.rs` | Transport-independent 'symgam' request boundary. Classifiers and detectors operate on caller-supplied bytes. Neither thi |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/jcs.rs` | Bounded local encoding profile; not a full RFC 8785/JCS conformance claim. Implements UTF-16 key sorting in the parser/v |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs` | Lean 4 Source Scanner and Axiom Audit Engine (U17). Provides lexer-level source scanning for forbidden constructs (skipp |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/lib.rs` | The Symbol Game round loop and its exact domain adapters. The Symbol Game is not a cochain engine. It is a typed search  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/main.rs` | Thin sequential stdin/stdout adapter for the transport-independent 'symgam' interface. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/mine.rs` | Mine a seed prompt into a planar coloured operad tree and find anti-pattern witnesses, each paired with a healthy operat |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/modular.rs` | Integer modular arithmetic shared by Rust-side Symbol Game re-derivations. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/operad.rs` | Categorical Coloured Operad Prompt Architecture. Mathematical representation: Planar Coloured Operad over text spans |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/operand.rs` | Skill Operand Registry, Filtering, and Prompt Composition (U04). Invariants: - Operands are injected into prompts if and |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/packet_wire.rs` | Python-compatible omega-canonical-v1 packet wire checks. This is the host packet codec. Digest envelopes stay in |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/packets.rs` | Candidate packets, host round records, and frontier state. Merge spec sections 6.3–6.5. The separation those sections de |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/code_tests.rs` | Python code and test layout rules. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/deposit.rs` | Deposit-consistency rules from the 2026-10-12 review of the MUB(6) deposit. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/latex.rs` | LaTeX and PDF rules. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/lean.rs` | Lean 4 package rules. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/math_claims.rs` | Mathematical-model and claim-hygiene rules over the manuscript prose. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/mod.rs` | Research-paper package gate rules. AuthorityEffect: None. Ported from 'omega_codex/atlas/research/domain/rules'. Each ru |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/notebooks.rs` | Companion-notebook rules. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/package.rs` | A paper package as the rules see it: relative posix path -> bytes. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/packaging.rs` | Packaging rules: manifests, paths, directories, verifiers, witnesses. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/pandoc.rs` | Pandoc and XeLaTeX build-hygiene rules and their text probes. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/review.rs` | Adversarial paper-review adjudication over declared attestations. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/supplement.rs` | Supplement republication review rules C01-C17 (PO-000 remediation). AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/paper_rules/text.rs` | Python string and 're' behaviour the rules relied on. AuthorityEffect: None. The Python patterns used look-around and ba |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/golden.v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/host_stage_golden.v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/host_stages.rs` | Host stage rules of the staged PFP pipeline. AuthorityEffect: None. Ported from the Python 'host_stages' module: stage 1 |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/mod.rs` | PFP fail-closed refusal gate for the pilot checkers. AuthorityEffect: None. Ported from the Python 'FailClosedRefusalGat |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/pyval.rs` | Python value trees for the PFP fail-closed gate. AuthorityEffect: None. The Python adapter sends each value as a tagged  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/tests.rs` | Golden parity with the Python gate it replaced. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_gate/text.rs` | Text scans of the PFP fail-closed gate. AuthorityEffect: None. Hand-written equivalents of the Python patterns the gate  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/pfp_task_turn.rs` | Native string-answer profile of Python PFP task_turn, not a task-specific judge. The wire has the same four fields and s |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/prompt_artifact.rs` | Python-compatible prompt artifact compilation and strict wire verification. This content-addressed profile is separate f |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/prompt_turn.rs` | Prompt compilation, turn execution, and obstruction elimination receipts. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rational.rs` | Exact rational certificates: LP duality and the L¹ quotient distance. Two adapters from merge spec sections 4.2–4.4, bot |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/refusal.rs` | The refusal every Symbol Game and Woland port returns. AuthorityEffect: None. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/research_evidence.rs` | Research source artifacts, intake bundles, claim packets, and evidence verification. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/mod.rs` | Structural checks for rewrite presentations and critical peaks. Merge spec section 4.6. This module deliberately does ** |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/operation_tests.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/peak.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/permutation.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/reduction.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/rewriting/tests.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/scoring_frontier.rs` | Discrete coboundary scoring, frontier ranking, and residual evaluation. **Exact throughout.** Masses, drops, costs and e |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/scratch_board.rs` | Host Scratch Space and Working Memory (U12). Tracks blackboard state and detects AM-4 stationary attractors across turn  |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/certificate.rs` | Candidate-bound total certificate verification; solver output is not caller authority. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/input.rs` | Total JSON admission for the bounded Q40 Hamiltonian contract. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/mod.rs` | Exact quantum stabilizer Hamiltonian solver and total certificate checker. Provides: |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/stabilizer/solver.rs` | Deterministic phase-tracked GF(2) decomposition and exact energy search. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/strict_json.rs` | Bounded JSON with duplicate-key rejection and exact number lexemes. |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/symbol_game_host.rs` | Symbol Game Minimal Host & Three-Layer Verification Protocol. Provides the trusted host interface for the Symbol Game so |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/synthesis_dag.rs` | Program Synthesis Loop v2: Module DAG and Stateful Retraction (U10). Invariants: - A module may only transition to Ready |
| `omega_engine/crates_rs/omega_symbol_game_runtime/src/turn.rs` | Wrap a seed prompt in the PFP prompt template and response template. The seed goes through 'omega_prompt_civilization::f |

### 5.2.5 Crate `omega_sandbox` (5 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_sandbox/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_sandbox/src/lib.rs` | Sandboxed execution seam for the Symbol Game (U09). Enforces OS process boundaries, Job Objects (Windows) and resource l |
| `omega_engine/crates_rs/omega_sandbox/src/main.rs` | omega-sandbox-run CLI binary (U09). Takes SandboxConfig JSON over stdin and prints SandboxOutcome JSON to stdout. |
| `omega_engine/crates_rs/omega_sandbox/src/posix.rs` | POSIX sandbox boundary. AuthorityEffect: None. The former runner capped captured output and elapsed time but did not enf |
| `omega_engine/crates_rs/omega_sandbox/src/windows.rs` | Windows Job Object implementation for process sandboxing (U09). |

### 5.2.6 Crate `omega_replay` (20 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_replay/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_replay/data/semconv_genai_pin.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/omega_replay/src/append_log.rs` | Append-only hash-chained JSONL decision log ('AppendLogV1'). One record per line; each record seals '{sequence, parent_s |
| `omega_engine/crates_rs/omega_replay/src/dual_trace_memory.rs` | S09-001 append-only trace, replay-derived narrative, and bounded memory. |
| `omega_engine/crates_rs/omega_replay/src/lib.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_replay/src/otlp_projection.rs` | OTLP projection of a record log (ticket EXP-02, plan 'https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef5 |
| `omega_engine/crates_rs/omega_replay/src/record_log.rs` | Record log with an independently retained head (ticket EXE-02, plan 'https://github.com/dbccpage/anomalon/blob/df5dacccb |
| `omega_engine/crates_rs/omega_replay/src/replay_harness.rs` | T3 primal-dual identity replay over exact rationals. The packet carries a complete claim: 'd0', 'omega', the repair 'alp |
| `omega_engine/crates_rs/omega_replay/src/replay_hash.rs` | § 10 Item 10: Replay Hash Re-exports the upstream 'ReplayHash' from 'linear_algebra::proof'. |
| `omega_engine/crates_rs/omega_replay/src/retention.rs` | Retention: age out trace CONTENT while keeping the hash ledger auditable. # Why redaction cannot be an in-place edit |
| `omega_engine/crates_rs/omega_replay/src/run_folder.rs` | Sealed, content-addressed RunFolderV1 for the Symbol Game. Every execution produces exactly one sealed RunFolderV1 under |
| `omega_engine/crates_rs/omega_replay/src/run_trace.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_replay/src/secret_scrubber.rs` | Credential redaction for trace payloads. ORDERING IS LOAD-BEARING. The scrubber must run BEFORE |
| `omega_engine/crates_rs/omega_replay/src/subtree_cache.rs` | Typed subtree cache on execution records (ticket SH-09a, plan 'https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf |
| `omega_engine/crates_rs/omega_replay/src/t3_authority.rs` | Family-local adapter wiring an **Admitted** ['T3Verifier'] replay result into the SOLE authority constructor |
| `omega_engine/crates_rs/omega_replay/src/trace.rs` | Replay-side trace containers. The trace-artifact **vocabulary** ('TraceArtifact' and its marker family, |
| `omega_engine/crates_rs/omega_replay/src/trace_config.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_replay/src/trace_paths.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_replay/src/trace_policy.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_replay/src/trace_writer.rs` | Append-only dual-trace artifact writer for the '.intelligence/.traces/' convention (['crate::trace_policy::build_trace_p |

### 5.2.7 Crate `omega_task_harness` (7 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_task_harness/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_task_harness/src/arena.rs` | Solver arena policy domain models and lifecycle governance. Invariants: - Every competitor and corpus case binds exact i |
| `omega_engine/crates_rs/omega_task_harness/src/harness_event_v1.rs` | OEOS harness-event chain verifier: the one owner of 'omega.oeos.harness-event.v1'. |
| `omega_engine/crates_rs/omega_task_harness/src/lib.rs` | OEOS task harness, moved out of omega_kernel unchanged: the task state machine, harness run receipts, route binding and  |
| `omega_engine/crates_rs/omega_task_harness/src/receipt.rs` | Cryptographic receipts and payload sealing for OEOS task verification. |
| `omega_engine/crates_rs/omega_task_harness/src/route_binding.rs` | Governed route planning and monotonic skill lifecycle evidence models. |
| `omega_engine/crates_rs/omega_task_harness/src/task_machine.rs` | Governed OEOS task lifecycle typestate machine. Enforces zero-cost compile-time prevention of illegal state transitions: |

### 5.2.8 Crate `omega_id_run` (6 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_id_run/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_id_run/src/bin/omega_id_run.rs` | 'omega_id_run' CLI: run the ID-calculus pipeline on a seed and emit a deposit. Usage: |
| `omega_engine/crates_rs/omega_id_run/src/deposit.rs` | The deposit emitter: write a citation-ready certified-obstruction-wall bundle in the shape a competitor hand-builds (Zen |
| `omega_engine/crates_rs/omega_id_run/src/lib.rs` | 'omega_id_run' — the ID-calculus end-to-end run. Wires the existing scattered obstruction machinery into one pipeline: |
| `omega_engine/crates_rs/omega_id_run/src/run.rs` | The ID-calculus run: wire the obstruction-discovery seams on a seed. Corrected direction ('invariant_discovery_theory.md |
| `omega_engine/crates_rs/omega_id_run/src/seed.rs` | The seed of the ID-calculus run: an obstruction problem presented as a finite cochain complex over 'Q' plus a residual t |

### 5.2.9 Crate `omega_mcp_client` (5 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_mcp_client/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_mcp_client/src/bin/mcp_listing_check.rs` | Check MCP tool listings against a signed capability registry. mcp_listing_check --registry REGISTRY.dsse.json --trust-po |
| `omega_engine/crates_rs/omega_mcp_client/src/lib.rs` | The client side of MCP, held to the capability registry (ENV-02; N11, N12, N16, N57). |
| `omega_engine/crates_rs/omega_mcp_client/src/listing.rs` | 'tools/list' results checked against a verified capability registry. |
| `omega_engine/crates_rs/omega_mcp_client/src/stdio.rs` | A minimal MCP client over stdio: newline-delimited JSON-RPC 2.0 to a child process. It does 'initialize', 'notifications |

### 5.2.10 Crate `omega_context_verify` (4 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_context_verify/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_context_verify/src/bin/omega_context_verify.rs` | Offline verifier for a context record bundle (RPL-01). omega_context_verify --mode HISTORICAL/EVIDENCE/CROSS_VERSION |
| `omega_engine/crates_rs/omega_context_verify/src/lib.rs` | Separate offline verifier for context execution records (ticket RPL-01; C32, N27; EXE-01, EXE-02, EXE-03). |
| `omega_engine/crates_rs/omega_context_verify/src/offline_bundle.rs` | Offline replay bundle: its envelopes verify with zero network (ticket RPL-02; C33, B06-05). |

### 5.2.11 Crate `omega_intelligence` (7 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/omega_intelligence/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/omega_intelligence/src/lib.rs` | Shared native owner for intelligence intake, transfer, certification, and retention policy. Mathematical verification an |
| `omega_engine/crates_rs/omega_intelligence/src/lifecycle.rs` | Scoped transfer and closure predicates. |
| `omega_engine/crates_rs/omega_intelligence/src/manifest.rs` | Immutable source manifests with unambiguous binary framing. |
| `omega_engine/crates_rs/omega_intelligence/src/port.rs` | JSON DTO entrypoint for supervised hosts. |
| `omega_engine/crates_rs/omega_intelligence/src/refusal.rs` | Rust module / test target |
| `omega_engine/crates_rs/omega_intelligence/src/retention.rs` | Storage transitions remain independent from source transfer status. |

### 5.2.12 Crate `alpha_engine` (15 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/alpha_engine/Cargo.toml` | Crate/workspace manifest |
| `omega_engine/crates_rs/alpha_engine/src/bin/alpha.rs` | 'alpha' — the command-line interface to the Alpha Engine. Subcommands: run                  Emit the demonstration recei |
| `omega_engine/crates_rs/alpha_engine/src/branch.rs` | Declared branch exploration. No demand or authority is generated here. |
| `omega_engine/crates_rs/alpha_engine/src/candidates.rs` | Declared local candidate grammar: two-item (NewForm, NewInst). Independent reimplementation of '../code/candidates.py''s |
| `omega_engine/crates_rs/alpha_engine/src/claim_gate.rs` | Finite claim schemas. Uncheckable cosmic claims are refused. Independent reimplementation of '../code/claim_gate.py'; sa |
| `omega_engine/crates_rs/alpha_engine/src/engine.rs` | Three-phase engine: proposal, evaluation, authorization. Independent reimplementation of '../code/engine.py', on the sha |
| `omega_engine/crates_rs/alpha_engine/src/grades.rs` | Grades, not vibes. A claim may be made at or below the grade its evidence attains. Independent reimplementation of '../c |
| `omega_engine/crates_rs/alpha_engine/src/iso.rs` | The retain-all quotient of evaluated deltas. Isomorphism is the shared kernel's ('omega_wdp::primitives::canonical'): pr |
| `omega_engine/crates_rs/alpha_engine/src/jsonfmt.rs` | A tiny JSON value + pretty-printer that reproduces CPython's 'json.dumps(obj, indent=2, sort_keys=True)' byte-for-byte f |
| `omega_engine/crates_rs/alpha_engine/src/lib.rs` | The Alpha Engine: a Rust implementation of the Paper 6 harness. 'AuthorityEffect: None.' The harness, its paper and its  |
| `omega_engine/crates_rs/alpha_engine/src/pipeline.rs` | The proposal pipeline: propose → evaluate → (license) → refuse → replay. Given an untrusted proposal, it produces a mach |
| `omega_engine/crates_rs/alpha_engine/src/proposer.rs` | The proposal boundary. A proposer — a mock, or a real language model — sits ONLY here. It emits an untrusted 'RawProposa |
| `omega_engine/crates_rs/alpha_engine/src/receipt.rs` | The deterministic demonstration receipt. Reproduces, from independent Rust, the field values of 'src/receipts/alpha_engi |
| `omega_engine/crates_rs/alpha_engine/src/receipts/alpha_engine_receipt.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/alpha_engine/src/web.rs` | A tiny local web view over the same engine (feature 'web'). It serves one page: paste a proposal, pick a reading, option |

### 5.3 Shared & Per-Crate Test Subdirectories (266 files across 18 dirs)

#### `tests/omega_woland` (140 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_woland/authenticated_kernel_gate.rs` | Synthetic signed execution fixtures. The Python owner exercises actual Lake processes. |
| `omega_engine/crates_rs/tests/omega_woland/authenticated_process_gates.rs` | Signed synthetic process records; real subprocess capture is exercised by the owning Python host. |
| `omega_engine/crates_rs/tests/omega_woland/authorization_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/bout_auxiliary_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/bout_claim_terms_gate.rs` | End-to-end live 7-act Woland bout integration tests for 'bout_claim_terms_gate' ('omega_codex@df6553db' Milestone 10: 'D |
| `omega_engine/crates_rs/tests/omega_woland/candidate_check_custody.rs` | Host-side byte binding, independent of the frozen single-artifact parity cases. |
| `omega_engine/crates_rs/tests/omega_woland/candidate_check_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/carrier_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/check_output_gate.rs` | The check gate decides from the verifier's typed receipt, not its exit code. Each test names the defect it exists to cat |
| `omega_engine/crates_rs/tests/omega_woland/claim_terms.rs` | Engine claims on their terms (port of omega_codex DER-13000). Defects each test exists to catch: a claim admitted on an  |
| `omega_engine/crates_rs/tests/omega_woland/cogwar_acceptance.rs` | cognitive_warfare golden inputs through the Woland checker port. Source: the pinned zip named in fixtures/cogwar/provena |
| `omega_engine/crates_rs/tests/omega_woland/cogwar_programme_citations.rs` | Bind each cognitive_warfare claim-row citation to one zip entry. The path universe is the pinned zip. Read failures stay |
| `omega_engine/crates_rs/tests/omega_woland/cogwar_reserve_acceptance.rs` | Count unsupported reserve acceptances from a live replay of the pinned zip. The count is the bin's stdout. results.json  |
| `omega_engine/crates_rs/tests/omega_woland/complete_bout_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/council_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/dialectic_kernel.rs` | Dialectic kernel: depth 5, exact rationals, local-profile receipts. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland/direct_transport.rs` | Direct OpenAI / Groq / Cerebras seat transport. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland/domain_laws_parity.rs` | Python-frozen golden cases for the Woland residual laws and research policy. |
| `omega_engine/crates_rs/tests/omega_woland/evidence_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/evidence_parser_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/exact_wire.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/citation_red_list.md` | Pinned fixture/data/spec (md) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/feed_item_provenance_residual_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/institution.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/provenance.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/woland_binding.md` | Pinned fixture/data/spec (md) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/council_fixture_versions.md` | Pinned fixture/data/spec (md) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_ascii_casefold_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_authorization_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_bout_auxiliary_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_candidate_checks_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_carrier_acceptance_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_carrier_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_complete_bout_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_council_before_native_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_council_catalog_v2.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_council_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_evidence_parsers_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_evidence_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_journal_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_novella_acceptance_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_novella_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_obstruction_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_oears_job_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_perception_lift_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_persistence_acceptance_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_persistence_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_proposal_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_residual_ledger_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_routing_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_storage_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_witness_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/python_woland_domain_laws_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/research_loop/replay_traces.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/research_loop/replay_validation.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/skill_run.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/test4_descent_benchmark/benchmark_expected_labels.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/test4_descent_benchmark/benchmark_inputs.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/test4_descent_benchmark/benchmark_manifest_sha256.txt` | Pinned fixture/data/spec (txt) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/test4_descent_benchmark/jcs_frozen_vectors.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/fixtures/wh01_strict_rows_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/gateway_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/gateway_reply_recovery.rs` | Public gateway regressions authored after the clean native live bundle. Scripted transports exercise the real router/cus |
| `omega_engine/crates_rs/tests/omega_woland/gluing_check_bin.rs` | Real subprocess checks for gluing receipts. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland/joint_kernel_soundness.rs` | Woland records LGGR V soundness from 'lggr_v::check_soundness'. A path-kernel product is a different function and is not |
| `omega_engine/crates_rs/tests/omega_woland/journal_acceptance.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/journal_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/novella_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/observation_identity.rs` | The same observation is counted once (port of omega_codex DER-13001). Defect caught: a second name, digest or session fo |
| `omega_engine/crates_rs/tests/omega_woland/obstruction_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/oewas_oeeis_bridge.rs` | Integration tests for the OEWAS + OEEIS -> OEWOLAND bridge ('oewas_oeeis_bridge'). |
| `omega_engine/crates_rs/tests/omega_woland/out_of_model_guard.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/perception_lift_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/persistence_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/pfp_gateway.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/proposal_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/providers/anthropic_fixture.rs` | Anthropic transport against a fixture HTTP client. No provider is contacted; every |
| `omega_engine/crates_rs/tests/omega_woland/providers/budget_policy.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/providers/fixtures/budget_policy.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/providers/fixtures/python_message_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/providers/fixtures/python_provider_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/providers/local_http.rs` | Local protocol tests use public dummy headers and never contact a provider. |
| `omega_engine/crates_rs/tests/omega_woland/providers/message_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/providers/post_caller_census.rs` | ar_008 STORY-003: pin which 'src' files construct the one real provider client and |
| `omega_engine/crates_rs/tests/omega_woland/providers/python_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/providers/settlement_contract.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/providers/verified_client_pfp.rs` | ar_008 STORY-001: the one production HTTP client refuses a POST body that is not a |
| `omega_engine/crates_rs/tests/omega_woland/registered_checker.rs` | ENV-02 in Woland: checkers admitted through the signed registry, and the C20 key-isolation census over every seat, model |
| `omega_engine/crates_rs/tests/omega_woland/reporting_projection.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/research_loop_replay.rs` | The research pack's eighteen offline replay checks, one named test each, run against |
| `omega_engine/crates_rs/tests/omega_woland/research_pack.rs` | Retained research workflow data, checked against the Rust controller. |
| `omega_engine/crates_rs/tests/omega_woland/residual_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/resource_observation_gate.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/retinue_modes.rs` | Core and full retinue modes of the Woland council. |
| `omega_engine/crates_rs/tests/omega_woland/routing_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/scene_plan.rs` | Scene plans: admission, the walk against the shared transition rule, the shipped default plans, and the Know/Owe ledger. |
| `omega_engine/crates_rs/tests/omega_woland/seat_cover.rs` | Seat cover: typed seat sections, gluing verdicts, receipts. |
| `omega_engine/crates_rs/tests/omega_woland/sign_gauge_endpoints.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/skill_run.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/source_contract_intergates.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/specialization.rs` | The Woland swarm specialisation contract. |
| `omega_engine/crates_rs/tests/omega_woland/stage/challenge_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/ddc_tape_evaluator_falsification.rs` | Falsification tests for DdcTapeEvaluator in omega_woland::stage. Validates: 1. Exact integer/rational step evaluation ov |
| `omega_engine/crates_rs/tests/omega_woland/stage/diagnostic_projection_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/emission_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/exact_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/file_adapters.rs` | File-backed the city stores: genealogy hash chain and antibody sighting history. |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_challenges_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_emission_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_exact_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_genealogy_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_oscillation_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_receipt_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_record_validation_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_run_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_sbe_points_projection_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_sbe_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_scheduler_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_seat_ports_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_terminal_replay_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/fixtures/python_valuation_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_woland/stage/genealogy_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/oscillation_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/oscillation_rational_falsification.rs` | Falsification tests for rationalized oscillation.rs in omega_woland::stage. Validates: |
| `omega_engine/crates_rs/tests/omega_woland/stage/python_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/receipt_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/record_validation_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/run_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/scheduler_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/support/numpy_stream_cases.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/synthetic_diagnostic_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/terminal_replay_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/stage/valuation_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/storage_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/support/candidate_audit_identity_v2.rs` | Explicit v1 historical-call to v2 council-audit identity expectation. Frozen fixture bytes, payloads, hashes and every o |
| `omega_engine/crates_rs/tests/omega_woland/support/carrier_integer_cases.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_woland/support/strict_flags_v1.rs` | WH-01 overlay for the frozen Python parity vectors. The Python Woland read ablation and admission flags by truthiness, s |
| `omega_engine/crates_rs/tests/omega_woland/support/time_v1.rs` | How the frozen Python v1 fixtures' times are replayed. The Python source wrote two clock texts that are not canonical UT |
| `omega_engine/crates_rs/tests/omega_woland/test4_descent_gate.rs` | Test 4 ('H_transfer'): Live engine transfer of report-descent and F_2 parity obstruction gates with zero new terms, froz |
| `omega_engine/crates_rs/tests/omega_woland/witness_parity.rs` | Rust module / test target |

#### `tests/omega_woland_bench` (12 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_woland_bench/common/mod.rs` | Shared test fixtures. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/dry_run.rs` | Zero-cost dry run of the six Phase 1 tests on the committed spec, through the dry-run scripts, then replay and report. R |
| `omega_engine/crates_rs/tests/omega_woland_bench/external_review.rs` | Falsifiers for the external review of 2026-11-16 (head e6fb379f7). AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/generator.rs` | Generator and disguise falsifiers. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/grader.rs` | Grader falsifiers: each wrong witness must fail. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/learning.rs` | Learning-loop falsifiers. Run with '--features bench-test-rule'. |
| `omega_engine/crates_rs/tests/omega_woland_bench/ledger_port.rs` | Ledger, scripted port and DDC row falsifiers. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/manifest.rs` | Manifest and sealed-key falsifiers. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/replay.rs` | Replay falsifiers: every recomputed record must match, and each kind of tamper is caught and named. Scripted port only.  |
| `omega_engine/crates_rs/tests/omega_woland_bench/reuse.rs` | T9a reuse falsifiers. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/review_repairs.rs` | Falsifiers for the whole-branch review of 2026-11-16 (findings 1-5, 7, 8). Scripted port only. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_woland_bench/runner.rs` | Runner falsifiers, all on the scripted port (no network, no spend). |

#### `tests/omega_symbol_game` (54 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_symbol_game/anti_skill_host.rs` | Actual runtime exposure of the closed native truth-boundary snapshot. |
| `omega_engine/crates_rs/tests/omega_symbol_game/architecture_dag.rs` | Actual-file commitment and host-dispatch tests on a private finite fixture. |
| `omega_engine/crates_rs/tests/omega_symbol_game/arms_matching_validation.rs` | Tests for Matched Arms Validation (U08). Enforces: - Comparison reported iff control parameters are identical across arm |
| `omega_engine/crates_rs/tests/omega_symbol_game/challenge_commit_reveal.rs` | Test suite for U07 Challenge Packet Runner with Commit-Reveal. Validates: - Commit-reveal pre-requisites |
| `omega_engine/crates_rs/tests/omega_symbol_game/challenge_suite.rs` | CHL-01: the challenge suite and its report (B07-02, N47; defect SD4). Ten injections against a real host's record bundle |
| `omega_engine/crates_rs/tests/omega_symbol_game/coda_contract.rs` | Contract tests for the CODA three-layer seam and the adapter quarantine. 'EPIC-OE-SYMGAM-014'. Fourth consecutive epic w |
| `omega_engine/crates_rs/tests/omega_symbol_game/common/mod.rs` | Shared test rig: a provider spy that counts dispatches and a host-key spy that counts reads, plugged into the real 'App' |
| `omega_engine/crates_rs/tests/omega_symbol_game/context_build_attestation.rs` | EXE-03 acceptance: the build attestation at the context seam. A real rebuild is not run here. A rebuilt binary with one  |
| `omega_engine/crates_rs/tests/omega_symbol_game/context_execution_record.rs` | EXE-01 acceptance: one execution record per context request, sealed as an ENV-01 envelope, with replay material kept apa |
| `omega_engine/crates_rs/tests/omega_symbol_game/context_observation_cost.rs` | M1 acceptance through the real seam: raw request bytes into 'App::route'. Sections follow the tickets: EC-09a (byte admi |
| `omega_engine/crates_rs/tests/omega_symbol_game/context_offline_verify.rs` | RPL-01 acceptance: the separate offline verifier replays recorded context requests with the implementation binary, never |
| `omega_engine/crates_rs/tests/omega_symbol_game/context_request_key.rs` | EXE-02 at the HTTP seam (#1580 deviation 4): an 'Idempotency-Key' header on a context request is served at most once per |
| `omega_engine/crates_rs/tests/omega_symbol_game/coupled_relational_operad.rs` | Native contract and runtime dispatch tests for Stages 1-7 single-carrier, coupled bipartite ('D_2 x D_3', 'D_3 x D_3'),  |
| `omega_engine/crates_rs/tests/omega_symbol_game/data/chl01_challenges.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/data/qm_classical.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/derivation_dag_witnesses.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/fixtures/ddc_paper_demos.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/fixtures/pfp_tower_golden.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/fixtures/runtime_actions_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/foundation_contract.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/genesis_contract.rs` | Contract tests for the genesis stratification, observer regimes, and the Landau quiz. |
| `omega_engine/crates_rs/tests/omega_symbol_game/glyph_trajectory.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/guard_contract.rs` | Contract tests for rejection receipts and learned guard rails. 'EPIC-OE-SYMGAM-012'. Like 'SYMGAM-011', this epic states |
| `omega_engine/crates_rs/tests/omega_symbol_game/host_contract.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/invoke_contract.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/lean_verify.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/lggr_joint_kernel_host.rs` | The LGGR V joint-kernel soundness verdict as Python reaches it through 'woland_support'. |
| `omega_engine/crates_rs/tests/omega_symbol_game/library_contract.rs` | Contract tests for research-library custody. 'EPIC-OE-SYMGAM-015'. The corpus this epic indexes is **not in this |
| `omega_engine/crates_rs/tests/omega_symbol_game/live_policy.rs` | The live-call policy on the routes that existed before the workbench: '/v1/analyze' and '/v1/review/*'. Provider calls a |
| `omega_engine/crates_rs/tests/omega_symbol_game/mcp_listing_client.rs` | The MCP client (omega_mcp_client) against Omega's own stdio server ('omega_symbol_game --mcp'): nothing is exposed until |
| `omega_engine/crates_rs/tests/omega_symbol_game/mcp_transport.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/modular_residue_contract.rs` | Cross-language parity for the pinned modular-residue convention. |
| `omega_engine/crates_rs/tests/omega_symbol_game/native_cli_intake.rs` | Actual native-process intake witnesses, not a reimplementation of main. The five-second deadline and concurrent I/O make |
| `omega_engine/crates_rs/tests/omega_symbol_game/native_permutation_order.rs` | Host dispatch witnesses over the real compiled c5/c6 catalogue. Expected records and framing inputs are specified here i |
| `omega_engine/crates_rs/tests/omega_symbol_game/native_ports.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/native_wdp_packet.rs` | Exercise the current compiled executable, including a changed source file. |
| `omega_engine/crates_rs/tests/omega_symbol_game/ooutwire_contract.rs` | Contract tests for the Ooutwire manifest and the glyph game registry. 'EPIC-OE-SYMGAM-016', last of the symgam series. B |
| `omega_engine/crates_rs/tests/omega_symbol_game/pressure_cooling.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/private_wire_unknown_fields.rs` | Strict unknown-field probes for epic wire types whose private state prevents complete generated shape contracts. |
| `omega_engine/crates_rs/tests/omega_symbol_game/probing_contract.rs` | Contract tests for prompt topology probing. 'EPIC-OE-SYMGAM-013'. Third of the six epics whose acceptance criteria name |
| `omega_engine/crates_rs/tests/omega_symbol_game/public_runs.rs` | Retention of public runs: each authorized public request becomes one sealed run folder, 'run_folder_verify' accepts it,  |
| `omega_engine/crates_rs/tests/omega_symbol_game/qm_classical.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/reply_control_contract.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/report_operation.rs` | The real native composition: original task, finite repair, policy and engine. |
| `omega_engine/crates_rs/tests/omega_symbol_game/research_host.rs` | The research loop and the Anthropic transport through the runtime dispatcher, as Python |
| `omega_engine/crates_rs/tests/omega_symbol_game/retained/fixtures/ddc_paper_demos.custody.md` | Pinned fixture/data/spec (md) |
| `omega_engine/crates_rs/tests/omega_symbol_game/retained/fixtures/ddc_paper_demos.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game/scoring_migration.rs` | Strict native scoring requests and exact residual decisions. |
| `omega_engine/crates_rs/tests/omega_symbol_game/stationary_attractor.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game/turn_driver_prompt_contract.rs` | Native driver action controls; these are not Python artifact wire-parity tests. |
| `omega_engine/crates_rs/tests/omega_symbol_game/woland_host.rs` | A local injected transport exercises the actual production composition. |
| `omega_engine/crates_rs/tests/omega_symbol_game/woland_ic_routing.rs` | Actual native composition path routing; all fixture bouts remain unauthorized. |
| `omega_engine/crates_rs/tests/omega_symbol_game/work_lane.rs` | The two funded lanes, through the real 'App'. The mining lane: sponsored calls dispatch free OpenRouter models only. The |
| `omega_engine/crates_rs/tests/omega_symbol_game/workbench_api.rs` | '/v1/workbench/*' through the real 'App'. The provider is a spy that counts dispatches; the host key is a spy that count |

#### `tests/omega_symbol_game_runtime` (27 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/canonical_parity.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/cochain_tests.rs` | Integration and falsification tests for Prompt-to-Cochain execution and evaluation contract. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/colour_admission_tests.rs` | Slice 7: prompt colours are admitted only through the operad colour catalog. - The built-in 'PromptColour' variants are  |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/curriculum.rs` | Curriculum Generator and Fixed-Judge Invariant Tests (U23). |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/digest_is_canonical.rs` | The round-record digest must be what the host says it is. 'main.rs' advertises 'canonicalization_profile: "omega-sorted- |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/engine_turn_driver.rs` | Integration tests for Real Model-in-the-Loop Engine Turn Driver (U05). Enforces: - Strict descent invariant: Frontier ad |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/f2_shape_invariant.rs` | 'F2Matrix''s shape invariant must survive serialization. The fields were briefly public so the struct could derive 'Seri |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/fixtures/cochain_constructor_vectors.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/fixtures/pfp_task_turn_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/fixtures/python_paper_rules_golden_v1.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/host_interface.rs` | The reusable host boundary must preserve the binary's mathematics, refusal vocabulary, inclusive byte fence and raw dete |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/immune_fence.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/jcs_vectors.rs` | Selected local encoding-profile vectors; not exhaustive conformance verification. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/modular_residue_contract.rs` | Cross-language parity for the pinned modular-residue convention. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/operad_tests.rs` | Integration and falsification tests for Categorical Coloured Operad Prompt. Covers Milestone 3 requirements: |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/operand_injection.rs` | Integration tests for SkillOperandV1 filtering and prompt injection (U04). Invariants tested: |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/paper_rules_golden.rs` | The Rust paper rules against the frozen Python behaviour. AuthorityEffect: None. 'fixtures/python_paper_rules_golden_v1. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/permutation_order.rs` | Independent finite witnesses for exact permutation order, not pin authority. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/pfp_task_turn.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/private_wire_unknown_fields.rs` | Strict unknown-field probes for serde targets whose private state prevents complete generated shape contracts. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/prompt_artifact_parity.rs` | Native contract witnesses for the Python prompt-artifact wire profile. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/stabilizer.rs` | Targeted integration test suite for Rust stabilizer solver and total checker. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/stabilizer_certificate_binding.rs` | Compact certificates bind identities and coordinate rows, not [scoped] lengths. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/stabilizer_energy_width.rs` | Exact arithmetic seam regressions for the bounded stabilizer runtime. |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/stabilizer_phase_reconciliation.rs` | End-to-end controls for the incoming phase-carrying runtime reconstruction. Staged only; root applies at the final exclu |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/synthesis_dag.rs` | Integration tests for Program Synthesis Loop v2 (U10). Invariants tested: - Module DAG scheduling enforces dependency or |
| `omega_engine/crates_rs/tests/omega_symbol_game_runtime/wp6_expectation_corpus.rs` | WP-6 expectation corpus — the peak surface (cases 1-3). Every assertion is transcribed from '_ooutwire/wp6_expectation_c |

#### `tests/omega_context_verify` (2 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_context_verify/offline.rs` | RPL-01 crate-level checks that need no implementation binary. |
| `omega_engine/crates_rs/tests/omega_context_verify/offline_bundle.rs` | RPL-02 acceptance: the offline bundle's envelopes verify with zero network; a dropped envelope line is caught by the log |

#### `tests/omega_replay` (8 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_replay/dual_trace_memory.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_replay/otlp_projection.rs` | EXP-02 acceptance: the OTLP projection of a record log is one-way and deterministic. Two exports of one log are byte-ide |
| `omega_engine/crates_rs/tests/omega_replay/record_log.rs` | EXE-02 acceptance: the record log with an independently retained head. Crashes are injected by stopping between the docu |
| `omega_engine/crates_rs/tests/omega_replay/retention_security_test.rs` | PKT-20260722-M2-EPOCH15: refusal-path auditing, credential scrubbing, and retention with legal hold, exercised through t |
| `omega_engine/crates_rs/tests/omega_replay/run_folder_v1.rs` | Integration tests for RunFolderV1 sealing and verification. |
| `omega_engine/crates_rs/tests/omega_replay/subtree_cache.rs` | SH-09a acceptance: leaf edits reuse cached siblings with an exact count, an edit feeding every later node is "full re-ru |
| `omega_engine/crates_rs/tests/omega_replay/t3_exact_admission.rs` | A nonzero primal-dual defect is not admitted, including one far below 1e-9. An exact rational identity is admitted. |
| `omega_engine/crates_rs/tests/omega_replay/trace_writer_roundtrip.rs` | Roundtrip and failure-path lanes for 'omega_replay::trace_writer' (PKT-20260721-M0-EPOCH1 supporting evidence). |

#### `tests/omega_task_harness` (1 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_task_harness/falsification_tests.rs` | Falsification tests for OEOS TaskMachine, RouteBinding, ArenaLifecycle, and Receipts. |

#### `tests/omega_sandbox` (3 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_sandbox/hostile_scripts.rs` | Hostile script tests for omega_sandbox (U09). |
| `omega_engine/crates_rs/tests/omega_sandbox/resource_observation.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/omega_sandbox/windows_capture.rs` | Native Windows process/pipe regressions: no interpreter or scratch dependency. |

#### `tests/omega_mcp_client` (3 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/omega_mcp_client/listing_check.rs` | MCP client acceptance: tools/list checked against the signed capability registry for tool poisoning, rug pull and shadow |
| `omega_engine/crates_rs/tests/omega_mcp_client/stdio_portable.rs` | Portable MCP transport acceptance checks. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/omega_mcp_client/stdio_transport.rs` | The stdio client against scripted servers: initialize, paging, a server request answered with an error, list_changed, an |

#### `tests/alpha_engine` (2 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/alpha_engine/crosscheck.rs` | Cross-check + injection tests. The headline test is that the Rust harness, running on the shared kernel 'omega_wdp::prim |
| `omega_engine/crates_rs/tests/alpha_engine/driver_a.rs` | Driver A in Rust: contracts A1-A5 as typed refusals. AuthorityEffect: None. |

#### `tests/e2e_anomalon_pfp` (1 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/e2e_anomalon_pfp/e2e_tests.rs` | Native Rust End-to-End Integration Tests for Anomalon PFP Findings Upgrade. Verifies: |

#### `tests/adversarial` (2 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/adversarial/adversarial_mutation_parity.rs` | Native Rust Parity Falsification Suite for All 23 Categories. Exercises Category 0 (Positive Control Gate) and Categorie |
| `omega_engine/crates_rs/tests/adversarial/daemon_latency_benchmark.rs` | Native Rust Daemon Latency Benchmark & [scoped] Bindings Test. Benchmarks: 1. 100 consecutive request/response turns ove |

#### `tests/common` (2 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/common/fixtures/subprocess.rs` | Native subprocess behavior fixtures. AuthorityEffect: None. |
| `omega_engine/crates_rs/tests/common/process_fixture.rs` | Native subprocess fixture shared by transport regression tests. |

#### `tests/e2e` (1 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/e2e/e2e_tests.rs` | End-to-end integration tests for omega_engine workspace. |

#### `tests/integration` (1 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/integration/integration_tests.rs` | Integration tests for omega_engine cross-crate functionality. |

#### `tests/probes` (4 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/probes/row_value_order_green.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/probes/row_value_order_red.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/probes/rust_audit_source_phase_probe.rs` | Rust module / test target |
| `omega_engine/crates_rs/tests/probes/rust_audit_source_sandbox_probe.rs` | Rust module / test target |

#### `tests/receipts` (1 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/receipts/oewas_native_lifecycle_evidence_20261010_initial_test.rs` | Lifecycle metadata parity only; evidence authenticity and execution authority are separate. |

#### `tests/fix01_paired_fixtures` (2 files)

| File | Role / Header Summary |
|---|---|
| `omega_engine/crates_rs/tests/fix01_paired_fixtures/fixtures.json` | Pinned fixture/data/spec (json) |
| `omega_engine/crates_rs/tests/fix01_paired_fixtures/suite.rs` | FIX-01: static paired fixtures for seven injection families plus the STALE semantic-conflict and oracle-message fixtures |

