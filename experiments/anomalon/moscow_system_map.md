# Moscow System Map: Seven-Component Architecture & Woland-to-PFP LLM Plumbing

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Observed Commits:** `omega_codex_1@0f84e12180`, `anomalon@5b766e181b8d00f8dcfd88a8e36a2a45ca412497` (`#1790`), `code/rust/anomalon/inventory.tsv` SHA-256 baseline.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This architectural map has force only on its declared inspection **terms** (`holds_on`: direct read-only inspection of `c:\Users\a343o\source\repos\omega_codex_1` — `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md` through `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md`, `experiments/woland/`, `education/anomalon/`, `code/rust/Cargo.toml`, `code/rust/core/contracts/enforcement_governance_woland.rs`, `code/rust/runtime/symbol_host_runtime/`, `code/rust/protocol/`, `experiments/pfp/ops/adversary/` — and `C:\Users\a343o\source\repos\anomalon` at `5b766e181b8d00f8dcfd88a8e36a2a45ca412497` [`origin/main` `#1790`, `2026-12-08T00:43:21Z`, superseding Stage-1 baseline commit `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`]; `supplies_terms`: a static source-correspondence map of all 7 Moscow components across World A/B/C and the target call-chain trace of where Woland plugs into PFP to communicate with LLMs). Prose carries zero enforcement authority; operational boundaries hold only in compiled Rust and checked test suites.

> **Post-Opposition Qualification (`EXTERNAL_OPPOSITION_REVIEW.md` `OPP-01`, `OPP-07`):**
> - **Static Trace Only:** Section 3 traces *static source correspondence*, not an currently executable end-to-end World C runtime path: `omega_engine_woland/infrastructure/live_openrouter_transport.py` line `9` fails import on `from omega_engine_pfp.domain.contracts.pfp_runtime` (`[ABSENT_ON_DISK]`, Wave-0 P0 blocker).
> - **Target Layer 2 Sovereignty:** Layer 2 sovereignty in `omega_codex_1` (World B) is a *target posture pending defect closure*: active leaks `OBS-05` (`operand.rs`), `OBS-09`/`CHAL-09` (`prompt_artifact.rs` + `driver.rs`), `OBS-10` (`skill_garden.rs`), `#1778` (`lean_verify.rs`), and `OBS-07`/`OBS-11` (`pfp_turn_loop.rs` / `pfp_immune`) remain unpatched in Phase 1, while `enforcement_governance_woland.rs` currently executes only inside Rust contract tests (`checks_g08`/`checks_g09`) with zero Python-to-Rust runtime callers.

---

## 1. Five-Layer Sovereignty & Seven-Component Moscow Overview

Across World A (`experiments/pfp/` + `experiments/woland/`), World B (live `code/rust/` in `omega_codex_1`), and World C (`C:\Users\a343o\source\repos\anomalon`), the seven Moscow components compose into a **five-layer sovereignty architecture** in which Python layers and LLM responses carry `AuthorityEffect: None`, while exact arithmetic, wire canonicalization, immune gating, and HTTP provider dispatch are owned by compiled Rust:

```text
+======================================================================================+
| LAYER 5 — Thin Python Orchestration, Retinue Coordination & Human Promotion Firewall |
|  AuthorityEffect: None | Zero ambient LLM sockets | Stage10Response.authorized_by  |
|  : Literal[None]                                                                     |
|  - woland:   OmegaEngineWolandSwarm (World C) / AdversarySwarm (World A)             |
|  - pfp:      omega_engine_pfp (World C) / experiments/pfp/pfp + pfp_core (World A)   |
|  - cog_ops:  omega_engine_cognitive_operations probes -> WolandBoutRequestV1         |
|  - pciv/eis: PromptGenomeV1 / caller_feedback / PharmacySeeder catalog adapters      |
+==========================================+===========================================+
                                           |
     OEOS Single Process Seam (operating_system: RustSymbolGameHost / SymgamHost)
     World C: omega_symbol_game (--mcp / invoke-daemon / provider_http_file / woland)
     World B: code/rust/runtime/symbol_host_runtime/ + pfp_operad + pfp_immune
                                           v
+======================================================================================+
| LAYER 2 — Sovereign Execution Host, Provider Transport & OS Sandbox (Rust)           |
|  - World C: omega_symbol_game + omega_woland (VerifiedHttpClient, BudgetLedger,      |
|             PfpSeatExecutor) + omega_symbol_game_runtime (PreparedTaskTurn) +        |
|             omega_sandbox (Windows Restricted Token/Job Object; POSIX fail-closed)   |
|  - World B: code/rust/runtime/symbol_host_runtime/ (SymbolHost, pfp_task_turn.rs,    |
|             pfp_gate/, prompt_artifact.rs, driver.rs, operad.rs, operand.rs,         |
|             immune_fence.rs, lean_verify.rs) + code/rust/protocol/sandbox/ (BOTH     |
|             posix.rs and windows.rs fail closed with IsolationUnavailable)           |
+==========+===============================+===============================+===========+
           |                               |                               |
           v                               v                               v
+---------------------+   +---------------------------------+   +----------------------+
| LAYER 1 — Contracts |   | LAYER 3 — Exact Math, WDP &     |   | LAYER 4 — Autopoietic|
| & Replay Custody    |   | Cohomological Substrate         |   | Pillars              |
| - World B: code/rust|   | - World B: code/rust/runtime/   |   | - operads:           |
|   /core/contracts/  |   |   pipelines/, state/, lifts/,   |   |   operad_canon,      |
|   enforcement_      |   |   runtime/; protocol/           |   |   operads,           |
|   governance_       |   |   obstruction_transfer/;        |   |   pfp_operads,       |
|   woland.rs (->     |   |   solvers/, functional/, wdp/   |   |   operad_theory      |
|   Blackrod), core/  |   | - World C: omega_wdp,           |   | - eis:               |
|   policy/, replay/, |   |   omega_pipelines, omega_state, |   |   epistemic_immune_  |
|   intelligence/,    |   |   omega_lifts, omega_solvers,   |   |   system, pfp_immune |
|   checks_g08, g09   |   |   omega_local_green_global_     |   | - pciv:              |
| - World C: +        |   |   red_lggr (omega_epk),         |   |   prompt_            |
|   omega_context_    |   |   omega_terminalizers           |   |   civilization,      |
|   verify,           |   |                                 |   |   omega_prompt_      |
|   omega_certifiers  |   |                                 |   |   workbench (World C)|
+---------------------+   +---------------------------------+   +----------------------+
```

---

## 2. How the Seven Moscow Components Fit Together Across Worlds A, B, and C

| Moscow Component | World A (`experiments/pfp/` & `experiments/woland/`) | World B (Live `code/rust/` in `omega_codex_1`) | World C (`[EXTERNAL_ANOMALON]`) | Primary Interactions with Sibling Components |
|---|---|---|---|---|
| **1. `operating_system` (OEOS)** | `experiments/pfp/ops/operating_system/` (`33` files); `experiments/woland/05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md` & `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md` (`[NONE_DIRECT]` for a standalone OEOS dir in `experiments/woland/`) | `code/rust/protocol/sandbox/` (`omega_sandbox`, **fail-closed `IsolationUnavailable` on both POSIX & Windows**), `code/rust/protocol/intelligence/`, `code/rust/runtime/symbol_host_runtime/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\` (`adapters/rust_host/ffi.py`, `adapters/intelligence_custody/`), `omega_sandbox` (Windows Restricted Token + Job Objects; POSIX fail-closed), `omega_intelligence`, `omega_task_harness` | Owns the **sole process/FFI seam** (`RULE_FFI_SEAM_ISOLATION_001`: `RustSymbolGameHost`, `SymgamHost`, `RustSandboxHost`) between Python (`woland`, `pfp`, `operads`) and Rust (`omega_symbol_game` / `symbol_host_runtime`), plus DPAPI/CAS custody and process sandboxing. Never owns math or authority (`AuthorityEffect: None`). |
| **2. `pfp` (Proposal Fidelity Protocol)** | `experiments/pfp/pfp/`, `experiments/pfp/pfp_core/`, `experiments/pfp/pfp_lab/`, `experiments/pfp/workflows/` (`wf01`–`wf57`), `experiments/pfp/pfp_data/` (`35` files), `experiments/pfp/plans/` (`17` files), `experiments/pfp/docs/` (`01`–`08`) | `code/rust/runtime/symbol_host_runtime/` (`SymbolHost`, `pfp_task_turn.rs`, `pfp_gate/`, `prompt_artifact.rs`, `driver.rs`, `lean_verify.rs`, `rewriting/`, `stabilizer/`, `paper_rules/`, `aggregate_rules/`), `code/rust/protocol/pfp_operads/` (`42` `wf*` modules) | `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\` (`ffi.py`, `projection.py`, `shelf.py`, `gate.py`, `infrastructure/seat_transport/`, `infrastructure/estimated_gateway.py`, `use_cases/pfp_prompt.py`, `use_cases/pfp_proposal.py`), `omega_symbol_game`, `omega_symbol_game_runtime` | Supplies the untrusted-proposer / sovereign-host wire protocol: `HIDDEN_KEYS` blinding (`stimulus` / `PreparedTaskTurn`), `CompactContextV1` (`1300` chars), `PromptShapeShelf`, `SYMBOL_GAME_PROTOCOL_V2` seat transport contract, `DurableRunGateway`, `CheckPfpTaskTurnUseCase`, and `Stage10Response.authorized_by: Literal[None]`. |
| **3. `woland` (Retinue Swarm & Host)** | `experiments/pfp/ops/adversary/` (`AdversarySwarm`, `SwarmSpecializationV1`, `AdversarySpineV1`), `experiments/pfp/code/rust/core_adversary/`, `experiments/woland/` (`00_INDEX.md`–`90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `design/`) | `code/rust/core/contracts/enforcement_governance_woland.rs` (`DiagnosticFunctor`, `Woland::enforce()` fail-closed -> Blackrod), `code/rust/checks/checks_g08/`, `code/rust/checks/checks_g09/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\` (`runtime.py`, `use_cases/base_swarm/woland_swarm.py`, `the_master_and_margarita/`, `use_cases/providers/completion.py`, `infrastructure/live_openrouter_transport.py`, `infrastructure/providers/http.py`), `omega_woland`, `omega_woland_bench` | Coordinates multi-role critique (`22` primary seats + `3` empirical + `10` intergates), plugs into PFP's `SYMBOL_GAME_PROTOCOL_V2` + `LiveOpenRouterSymbolGameTransport` + `VerifiedHttpClient` to mediate all LLM calls, consumes `operads` (`SkillOperandV1` + anti-skill gates), `eis` (antibody composting), `pciv` (genealogy), and `cog_ops` (`WolandBoutRequestV1`), and remains diagnostic-only. |
| **4. `operads` (Coloured Operads & Reuse)** | `experiments/pfp/operads/` (`2,190` files: `v0.0` `C_10` Lean/Python/Rust + deposited tree), `experiments/pfp/pfp_core/workflow_families/` (`48` classes), `experiments/woland/design/02_EXACT_OPERADS_AND_REUSE.md` & `P2_EXACT_OPERADS_AND_REUSE.md` | `code/rust/protocol/operad_canon/` (`C_10`, `DdcOp`), `code/rust/protocol/operads/` (`OperationalWorkflowQuotient`, `skill_garden`, `immune_ports`), `code/rust/protocol/pfp_operads/` (`42` `wf*`), `code/rust/protocol/obstruction_transfer/` (`L1..L5`), `code/rust/math/operad_theory/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\` (`ffi.py` `RustOperadHost`, `application/typed_workflow_compiler.py`, `application/anti_skill/`, `domain/anti_skills/anti_skill_v2.py`), `omega_operad_canon`, `omega_operads`, `pfp_operads`, `omega_operad_theory` | Supplies typed 3-stratum colour/operation discipline ($\mathcal{C}_{10}$ + `DdcOp`, 5-tier algebra, `PromptColour` / `OperadTree` / `NullTree`), `Promoted`-only `SkillOperandV1` injection (`<= 3` operands / `1200` tokens), `OperationalWorkflowQuotient` (`A o A = A`), and 4-stage `AntiSkillGatePort` gating inside `WolandSpineV1`. |
| **5. `eis` (Epistemic Immune System)** | `experiments/pfp/eis/` (`282` files: `ATL-P006-009` slice + deposited EIS), `experiments/pfp/pfp_core/immunity.py`, `immune_host.py`, `caller_feedback.py`, `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md` & `P3_PCIV_AND_EIS_LIFECYCLE.md` | `code/rust/protocol/epistemic_immune_system/` (`ThymusGate`, `TwoSignalDangerGate`, `AllostericConsensusGate`, `TregSupervisor`, `authorization_envelope.rs`), `code/rust/protocol/pfp_immune/`, `code/rust/runtime/symbol_host_runtime/immune_fence.rs` | `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\` (`antibodies/`, `antiskills/`, `domain/`, `use_cases/`, `receipts/`), `omega_epistemic_immune_system`, `pfp_immune` | Provides stateless per-turn `[IMMUNE_FENCE]` screening (`max_items <= 3`, `max_bytes <= 2048`), central tolerance (`ThymusGate` `256`-char, non-vacuity floor), Matzinger 4-conjunct `TwoSignalDangerGate` (`TWO_SIGNAL_COLLAPSE` guard), exact `BigRational` Hill consensus (`1..=16`), 129-bit `BigUint` `TregSupervisor` (`FDP <= 1/10`), and `EPIC-OE-PHARMACY-001` external support (`>= 3` MIS, `>= 2` distinct observations). |
| **6. `pciv` (Prompt Civilization)** | `experiments/pfp/pciv/` (`7`-line stub `README.md` + `143` deposited files), `experiments/pfp/pfp_data/` (`5` `.yaml` seeds + witnesses), `experiments/pfp/pfp_core/civilization.py`, `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md` & `P3_PCIV_AND_EIS_LIFECYCLE.md` | `code/rust/protocol/prompt_civilization/` (alias `engine_prompt_evolution`), `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs`, `prompt_turn.rs`, `driver.rs` | `C:\Users\a343o\source\repos\anomalon\omega_engine_prompt_civilization\` (`ffi.py`, `domain/`, `use_cases/`, `controllers/`, `infrastructure/`), `omega_prompt_civilization`, `omega_prompt_workbench` | Governs prompt evolution across turns: immutable content-addressed `PromptGenomeV1`, `ProtectedSpanV1` canalized core vs plastic scaffold, Two-Graph separation (`Inheritance` DAG with `SealedCausalWitnessV1` vs `RetrievedPrecedent`), hop-bounded `(1/2)^d` Lamarckian updates (`1 <= d <= 10`), `CemeteryHeadstoneV1` causal taint, exact-rational Pareto + `ExactPageRankSolverV1` (`17/20`), and `60/30/10` (vs `60/25/15`) reserves. |
| **7. `cog_ops` (Cognitive Operations)** | `[NONE_DIRECT]` in `experiments/pfp/` (closest cross-refs: `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/pfp/ops/adversary/`); `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md` (`cogwar_shield.py`, `PFP-IG-05..10`) | `[NONE_DIRECT]` for a standalone `cog_ops` crate (related checks in `code/rust/cognitive_warfare/` and `code/rust/core/contracts/enforcement_governance_woland.rs`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\` (`controllers/examine.py`, `frontend/cli/main.py`, `infrastructure/probes/`, `infrastructure/wdp_*_adapter.py`, `documentation/ccric_apparatus.yaml`, `documentation/bureaus/`, `documentation/basis_manifest.json`) | Runs deterministic structural probes (`authority_frontmatter`, `domain_import_boundary`, `dossier_binding`, `vacuous_test`, `dispatch`), binds bureau/apparatus catalogs, and constructs `WolandBoutRequestV1` (`fixture_mode=True`) to pass probe findings and antibody scaffolds into `omega_engine_woland` (`build_woland_service`). |

---

## 3. Explicit Trace: Where & How Woland Plugs into PFP to Communicate with LLMs

A central architectural question in Moscow is **where and how the Woland Swarm (`omega_engine_woland` / `omega_woland`) plugs into PFP (`omega_engine_pfp` / `omega_symbol_game`) to communicate with LLMs** without leaking oracle answers, credentials, or authority.

### 3.1 End-to-End Call Chain Diagram (World C Verified Path)

```text
  [1] WOLAND ORCHESTRATION & COMPOSITION BOUNDARY
      C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py
        |-- require_mediated_transport(turn_executor) [lines 116-132]
        |     |-- REFUSES OpenRouterTurnExecutor / RoutedSeatExecutor -> LEGACY_SEAT_TRANSPORT_RETIRED
        |     '-- REFUSES non-v2 or foreign-module transports      -> LLM_PROTOCOL_UNMEDIATED
        '-- build_multi_round_critique_service() -> default_pfp_model_port(gateway=model_gateway)
               |
               v
  [2] PFP PROTOCOL CONTRACT & ACCOUNTED GATEWAY GATE
      omega_engine_pfp\infrastructure\seat_transport\transport.py
        |-- SYMBOL_GAME_PROTOCOL_V2 = "omega.symbol_game.protocol.v2"
        '-- is_symbol_game_transport(): requires protocol_id == v2 AND module prefix in
            ("omega_engine_pfp.", "omega_engine_woland.infrastructure.")
      omega_engine_pfp\infrastructure\seat_transport\routing.py
        '-- canonical_seat_key / worst_case_microusd -> RustSymbolGameHost ("woland_support" / "woland_support_file")
      omega_engine_pfp\infrastructure\estimated_gateway.py
        '-- create_accounted_openrouter_gateway(...) -> DurableRunGateway / EstimatedBudgetGateway
            (resolves OpenRouter key via credential_source.py; wraps transport in DurableDispatchTransport if trace)
               |
               v
  [3] ACCOUNTED PFP TRANSPORT ADAPTER & TASK-TURN BLINDING
      omega_engine_woland\infrastructure\live_openrouter_transport.py
        '-- LiveOpenRouterSymbolGameTransport (protocol_id = SYMBOL_GAME_PROTOCOL_V2)
              |-- __init__: requires isinstance(gateway, DurableRunGateway) [ACCOUNTED_PFP_GATEWAY_REQUIRED]
              |             forbids api_key arg                            [CREDENTIALS_BELONG_TO_ACCOUNTED_GATEWAY]
              '-- complete(system_prompt, user_prompt, model=...):
                    (a) Decodes user_prompt -> requires ("task_id", "attempt_id", "input_sha256")
                    (b) omega_engine_pfp.use_cases.pfp_prompt:
                          - task_input_sha256(task) == public["input_sha256"] [PFP_TASK_INPUT_BINDING_MISMATCH]
                          - task_turn_response_schema(task, attempt_id)
                    (c) Builds CandidateRequest(system_prompt, user_prompt,
                          DecodingParamsV1(thinking=None, allow_fallbacks=False))
                    (d) gateway.for_action("critique:" + sha256(task_id + "\0" + attempt_id))
                          -> complete_result(...) [or recover_result on PFP_ACTION_ALREADY_CLAIMED]
               |
               v
  [4] SINGLE PROVIDER `admit()` / RESERVATION / SETTLEMENT USE CASE
      omega_engine_woland\use_cases\providers\completion.py :: CompletionService
        |-- admit(): payload ceiling -> ModelAllowlist.check -> validate_capabilities
        |            -> maximum_liability -> budget.reserve(identity, PriceQuoteV1)  [Reserved]
        '-- complete(): record_attempt("Dispatched")
                        -> self.dispatch(admitted)   [OpenAiCompatTransport / BoundedAnthropic / ...]
                        -> self.decode(raw) -> self.parse(provider, model, decoded)
                        -> record_attempt("CompletedPendingSettlement", generation_id, wire_sha256)
                        -> (on error without usage: finally records "OutcomeUnknown", never auto-refunds)
               |
               v
  [5] ZERO-SOCKET PYTHON -> OEOS FFI SEAM -> SOVEREIGN RUST RELAY
      omega_engine_woland\infrastructure\providers\http.py :: exchange(...)
        |-- Opens ZERO Python HTTP sockets.
        |-- Extracts unprojected answer schema via declared_answer_schema(request) (never sent to vendor).
        |-- Passes headers/keys ONLY in child process env OMEGA_PROVIDER_SECRET_HEADERS.
        '-- Calls RustSymbolGameHost.invoke_runtime_with_file(
              "provider_http", payload, file_action="provider_http_file")
               |
               v  [omega_engine_operating_system\adapters\rust_host\ffi.py :: locate_host_binary / RustSymbolGameHost]
      C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\
        |-- Dispatches "provider_http" / "provider_http_file" -> omega_woland::providers::transport
        |-- VerifiedHttpClient (reqwest::blocking, redirect Policy::none(), pre-send verified_body,
        |                       MAX_REPLY_BYTES = 1 MiB, OversizeReceipt)
        '-- Native PFP seat boundary: omega_woland::pfp_gateway::PfpSeatExecutor
              wrapping omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn + PFP_LEDGER_INVALID checks
               |
               v  [raw reply bytes + accounting_state returned to LiveOpenRouterSymbolGameTransport.complete]
  [6] HOST-SIDE PFP REPLY VALIDATION (UNTRUSTED PROPOSAL -> TYPED CHECK)
      omega_engine_pfp\use_cases\pfp_proposal.py :: CheckPfpTaskTurnUseCase().execute(task, PfpPrompt(...), raw)
        '-- Returns ModelCompletionOutcomeV1(content, accounting_state, pfp=checked) [AuthorityEffect: None]
```

### 3.2 Detailed Step-by-Step Verification Against Disk Files

1. **Step 1 — Protocol Mediation Guard (`omega_engine_pfp` + `omega_engine_woland`):**
   - `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\seat_transport\transport.py` defines `SYMBOL_GAME_PROTOCOL_V2 = "omega.symbol_game.protocol.v2"` and `is_symbol_game_transport()`, which accepts only callables declaring `protocol_id == SYMBOL_GAME_PROTOCOL_V2` whose class module begins with `"omega_engine_pfp."` or `"omega_engine_woland.infrastructure."`.
   - `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\runtime.py` (`require_mediated_transport`, lines `116`–`132`) explicitly refuses legacy `OpenRouterTurnExecutor` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\seat_transport\openrouter_turn_executor.py`) and `RoutedSeatExecutor` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\openrouter_seat_gateway.py`) with `LEGACY_SEAT_TRANSPORT_RETIRED`, and refuses any unmediated callable with `LLM_PROTOCOL_UNMEDIATED`.
   - Meanwhile, per-seat multi-vendor routing and micro-USD price bounds in `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\seat_transport\routing.py` invoke `RustSymbolGameHost().invoke_runtime_with_file("woland_support", {"operation": operation, ...}, file_action="woland_support_file")` (`routing_key`, `routing_cost`), delegating routing arithmetic to Rust (`omega_symbol_game::woland_support`).

2. **Step 2 — Accounted Gateway, Blinding & Completion Lifecycle (`live_openrouter_transport.py` + `estimated_gateway.py` + `completion.py`):**
   - `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\live_openrouter_transport.py` (`LiveOpenRouterSymbolGameTransport`, `protocol_id = SYMBOL_GAME_PROTOCOL_V2`) requires an operator-composed `DurableRunGateway` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\estimated_gateway.py`, `create_accounted_openrouter_gateway`), rejects direct `api_key` arguments (`CREDENTIALS_BELONG_TO_ACCOUNTED_GATEWAY`), and rejects legacy `__call__` invocations (`LEGACY_SEAT_TRANSPORT_RETIRED: use the plan-consuming PFP executor`).
   - Its `complete()` method binds `task_id`, `attempt_id`, and `input_sha256` against `task_input_sha256` and `task_turn_response_schema` from `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\use_cases\pfp_prompt.py` (where `HIDDEN_KEYS` recursively strips `expected`, `answer`, `solution`, `ground_truth`, `held_out_terms`, `expected_*`, `*_expected`, and code-fence example blocks are redacted by `task_contract()`).
   - It dispatches through `CompletionService` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\use_cases\providers\completion.py`), which executes `admit()` (payload ceiling + `ModelAllowlist.check` + capability check + worst-case `budget.reserve`), persists `"Dispatched"` prior to transport invocation, decodes/parses the reply, records `"CompletedPendingSettlement"` (or `"OutcomeUnknown"` on unattributed errors), and validates the raw text via `CheckPfpTaskTurnUseCase` (`C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\use_cases\pfp_proposal.py`).
   - **Verified Disk Defect (`C:\Users\a343o\source\repos\anomalon` at `5b766e18` & `1ccfd859`):** `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\live_openrouter_transport.py` line `9` still imports `from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPrompt, PfpTaskPrompt` (`[ABSENT_ON_DISK]` at that un-nested path), whereas `pfp_runtime.py` on disk resides at `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\verification\contracts\pfp_runtime.py` (correctly imported by `pfp_prompt.py` line `13`).

3. **Step 3 — Zero-Socket Python -> OEOS FFI -> Sovereign Rust `VerifiedHttpClient` & `PfpSeatExecutor`:**
   - `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\providers\http.py` opens **zero** LLM HTTP sockets in Python. `exchange()` places secret headers solely in `OMEGA_PROVIDER_SECRET_HEADERS` of the child environment, passes `pfp_answer_schema = declared_answer_schema(request)` (never sent to the vendor; used by the relay to recompute envelope digests), and invokes `RustSymbolGameHost.invoke_runtime_with_file("provider_http", payload, file_action="provider_http_file")`.
   - `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\rust_host\ffi.py` (`locate_host_binary`, `RustSymbolGameHost`) serves as the intended single OEOS FFI seam (`RULE_FFI_SEAM_ISOLATION_001`) locating and spawning `omega_symbol_game`. In practice across Worlds B/C, **three distinct FFI entry surfaces** still coexist alongside PyO3 modules (`omega_operad_theory_rs`, `omega_mub`): (1) `woland_support_file` (`omega_symbol_game`, seat routing), (2) `provider_http_file` (`omega_symbol_game`, LLM HTTP relay), and (3) `symbol_host_runtime` (`experiments/pfp/pfp/ffi.py` / `pfp_immune` / `pfp_operad`), with up to `12 MiB` (`PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES`) serialized per CLI subprocess invocation (`persistent daemon.rs` / stdin-stdout transport evaluated in Phase 2 Tier 1).
   - Inside `omega_symbol_game` and `omega_woland`: `omega_woland::providers::transport::VerifiedHttpClient` (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\providers\transport.rs`) enforces `reqwest::blocking` with `Policy::none()`, pre-send `verified_body`, and `MAX_REPLY_BYTES = 1 MiB` (`OversizeReceipt`), while `omega_woland::pfp_gateway::PfpSeatExecutor` (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland\src\pfp_gateway.rs`) binds `omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn` (`CHECKER_ID = "woland-seat-string-v1"`) to two-phase `RESERVED`/`SETTLED` ledger invariants (`PFP_LEDGER_INVALID`).

### 3.2.1 Security & Ledger Failure Hazards Along the Mediation Path (`OPP-02`, `OPP-03`)

1. **`HIDDEN_KEYS` Denylist vs. Allowlist Blinding (`OPP-02`):** `pfp_prompt.py` strips only declared key names (`expected`, `answer`, `solution`, `ground_truth`, `held_out_terms`, `expected_*`, `*_expected`). Synonym keys (e.g., `oracle`, `gold`, `target`, `reference_solution`) or opaque stringified JSON blobs bypass a blacklist; Phase 2 target design transitions `PreparedTaskTurn` to an explicit **allowlist stimulus projection**.
2. **Child-Process Environment & Co-Resident Answer Schema (`OPP-02`):** `http.py` passes `OMEGA_PROVIDER_SECRET_HEADERS` via child process environment (readable by same-UID processes via `/proc/<pid>/environ` or Win32 PEB outside full VM/AppContainer isolation) while putting `pfp_answer_schema` on the same relay payload. Until `omega_sandbox` AppContainer/handle ACL isolation holds, the `"never sent to vendor"` guarantee rests on trusted relay code inside `omega_symbol_game`, not OS isolation.
3. **`PRE_DISPATCH_REFUSED` vs. `POST_DISPATCH_UNKNOWN` Ledger Split (`OPP-03`):** `CompletionService.admit()` writes `"Dispatched"` prior to calling `http.py`, whereas `BudgetLedger::Release` refunds tokens only when a request never left the host (while still incrementing `model_calls`). Local pre-wire failures (`ImportError`, FFI spawn failure, `RustSymbolGameHost` binary missing) must classify strictly as **`PRE_DISPATCH_REFUSED`** (zero micro-USD charge, separate preflight-failure counter) so startup faults do not permanently brick budgets, reserving `"OutcomeUnknown"` / `BudgetLedger::Reconcile` worst-case charging strictly for post-HTTP-transmit crashes/timeouts.

### 3.2.2 Component Decision-Authority vs. Operational-Effect Matrix (`OPP-09`)

While every crate and workflow preserves `AuthorityEffect: None` with respect to mathematical certification or human promotion (`PROMOTED` / `ACCEPT`), components differ in their runtime operational effects:

| Component | Decision / Promotion Authority | Runtime Operational Side Effects | Enforcing Boundary |
|---|---|---|---|
| **Woland (`enforcement_governance_woland.rs` / Swarm)** | `None` (advisory `WolandRecommendation::ReferToBlackrod`) | Orchestrates critique seats; calls `VerifiedHttpClient` indirectly via PFP (`checks_g08`/`g09` only in World B today) | `Woland::enforce()` -> `Err(GovernanceError)` |
| **PFP (`CompletionService` / `PfpSeatExecutor`)** | `None` (`Stage10Response.authorized_by: Literal[None]`) | Reserves/settles spend in `BudgetLedger`, checks task-turn schemas (`PREPARED_TASK_TURN`), triggers vendor HTTP via Rust | `require_mediated_transport`, `DurableRunGateway` |
| **OEOS (`omega_sandbox` / `ffi.py`)** | `None` (`AuthorityEffect: None`) | Locates/spawns child binaries (`3` FFI surfaces); passes `OMEGA_PROVIDER_SECRET_HEADERS` in env; World B `omega_sandbox` fails closed (`IsolationUnavailable`) | `SandboxOutcome::IsolationUnavailable` (World B) |
| **EIS & PCIV (`epistemic_immune_system` / `prompt_civilization`)** | `TestOnly` keys (`D7`), `None` for promotion | Proposes `CANDIDATE` antibodies, computes `BigRational` consensus & Pareto/`PageRank` (`17/20`) inspection budgets; `TregSupervisor` in-memory suspend (`E-01` open) | `AuthorityCeiling::TestOnly`, `TwoSignalDangerGate` |
| **Operads (`operads` / `pfp_operads`) & CogOps** | `None` | Selects `Promoted` `SkillOperandV1` (defect `OBS-05`), executes workflow families, dispatches `fixture_mode=True` probes | `HumanAdmissionApplierV1` (external) |

### 3.3 Contrast with World B (`omega_codex_1`) Live Architecture

In `omega_codex_1` (World B), `omega_woland`, `omega_symbol_game`, and `omega_symbol_game_runtime` (`[EXTERNAL_ANOMALON]`) are **not** workspace members in `code/rust/Cargo.toml` (their raw source trees are copied unwired into `code/rust/anomalon/` during Phase 1). Instead, World B splits the boundary across:
1. **`code/rust/core/contracts/enforcement_governance_woland.rs`:** Models `Woland` strictly as a `DiagnosticFunctor` emitting `InspectionOutcome::NotInspected | Inspected(Vec<ObstructionFinding>)` and `WolandRecommendation::ReferToBlackrod` while `Woland::enforce()` fails closed with `GovernanceError`.
2. **`code/rust/runtime/symbol_host_runtime/`:** Supplies the live Symbol Host binary (`SymbolHost`, `pfp_task_turn.rs` `drop_bare_expected` + `safe_context`, `pfp_gate/`, `prompt_artifact.rs`, `driver.rs`, `operad.rs`, `operand.rs`, `immune_fence.rs`, `lean_verify.rs`).
3. **`experiments/pfp/ops/adversary/`:** Supplies the deposited Python `AdversarySwarm` / `AdversarySpineV1` / `SwarmSpecializationV1` (`7`-act bout, `11` `PortName`s, `4`-stage `AntiSkillGatePort`) and `experiments/pfp/pfp/ffi.py` (`RustSymbolGameHost` referencing `experiments/pfp/ops/operating_system/`), with live `code/rust/runtime/symbol_host_runtime/` awaiting Phase 2 / post-M1 reconciliation of `OBS-05`, `OBS-09` (`CHAL-09` `"RED"`/`"BLUE"`/`"RED_BLUE"` vs `"Open"`/`"Closed"`/`"Exact"`), `#1778` `lean_verify.rs`, and `D-wo_005-1`.

---

## 4. Mandatory Negative & Null Controls (System-Wide Constraints)

No Moscow component or Woland-to-PFP wiring diagram overrides the six verified negative/null controls documented in `experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md` and `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`:
1. **`WF52` (`experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md`):** `0/24` live runs free of mathematical errors (`88/100` peak) + `NATIVE_BINARY_CHANGED` custody drift (`dag\benchmark\...` `[HISTORICAL_PATH_MOVED]`).
2. **`WF53` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md`):** Offline `pfp_eis_pciv_regulated` equals `direct_with_public_checks` on all tasks (`0` delivery delta; Signal 2 host danger only).
3. **`GUEST_SHOWCASE_V1RC.md` (`experiments/pfp/plans/GUEST_SHOWCASE_V1RC.md`):** 6-arm sealed replay records zero holdout delta (`full loop == PFP alone`).
4. **`R2`–`R4` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\documentation\absorbed_swarm_experiments.md`):** In-prompt LGGR guidance measured `-0.001` delta vs `+0.268` for deterministic host enforcement.
5. **`14.30x` (`COPP-v2-COMPACT`):** Lexical compression ratio in historical `pilot_008` checked lexical flags only and marked an empty output `passed=true`.
6. **`omega_sandbox` (`code/rust/protocol/sandbox/`):** In World B (`omega_codex_1`), **both** `code/rust/protocol/sandbox/posix.rs` and `code/rust/protocol/sandbox/windows.rs` fail closed with `SandboxOutcome::IsolationUnavailable` (whereas World C `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\` implements Windows Restricted Token + Job Objects while keeping POSIX fail-closed).

---

## 5. Claim Hygiene Summary

1. **What this supports:** A static source-correspondence 7-component architecture map across Worlds A, B, and C, and a complete source-level trace of how Woland (`omega_engine_woland`, `omega_woland`) plugs into PFP (`omega_engine_pfp`, `omega_symbol_game`, `omega_symbol_game_runtime`) via `SYMBOL_GAME_PROTOCOL_V2`, `require_mediated_transport`, `LiveOpenRouterSymbolGameTransport`, `DurableRunGateway`, `CompletionService`, `CheckPfpTaskTurnUseCase`, OEOS `RustSymbolGameHost` (`provider_http_file`), `VerifiedHttpClient`, and `PfpSeatExecutor`, including verified defects (`live_openrouter_transport.py` line `9`, `OBS-05`/`09`, `CHAL-09`, `#1778`), security/ledger edge cases (`OPP-02`, `OPP-03`), and component operational effects (`OPP-09`).
2. **What it does not support:** Runtime execution or compile pass status of any World B or World C crate (no `cargo test` or `pytest` was run in Phase 1), live LLM delivery gains (contradicted by `WF52`, `WF53`, `GUEST_SHOWCASE_V1RC.md`, `R2`–`R4`), or OS isolation on POSIX (`IsolationUnavailable`) or World B Windows (`IsolationUnavailable`).
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, all seven Moscow components and the end-to-end mediated LLM communication path are mapped directly to verified source files and symbols across `omega_codex_1` and `C:\Users\a343o\source\repos\anomalon`, preserving `AuthorityEffect: None` and all six negative/null controls.
4. **Next test needed:** Execute offline `cargo test --offline --manifest-path code/rust/Cargo.toml` on World B runtime/protocol crates (`engine_symbol_host_runtime`, `pfp_operads`, `omega_epistemic_immune_system`, `omega_prompt_civilization`, `omega_sandbox`, `omega_obstruction_transfer`, `checks_g08`, `checks_g09`) and verify `live_openrouter_transport.py` import resolution in World C before any Phase 2 consolidation edits.
