# P1 — Modern "Symbol Game" (PFP) & $L_1$-Sparse Mistake Mining (`PROMPT_1_MODERN_SYMBOL_GAME_PFP`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_1_MODERN_SYMBOL_GAME_PFP`  
**`generation_id`:** `0`  
**`depends_on_c0_spine`:** [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) (`PROMPT_0_SHARED_SPINE_LOCK`)  
**Document Role:** Pillar 1 Architecture & Protocol Specification (`experiments/woland/design/`)  
**Target Path:** `experiments/woland/design/P1_MODERN_SYMBOL_GAME_PFP.md`

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only)
  - [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) (verbatim $C^0$ contract spine lock & `omega_retinue_specs` leaf spec boundary)
  - [`./01_MODERN_SYMBOL_GAME_PFP.md`](./01_MODERN_SYMBOL_GAME_PFP.md) and [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (Section 4.2)
  - `anomalon/omega_engine/pfp/infrastructure/yaml/{pfp_data_types.yaml,stages/controller.yaml,modes/modes_manifest.yaml,rewriting/rewriting_types.yaml,contracts/pfp_stage_transition_contract.yaml}`
  - `anomalon/omega_engine/crates_rs/omega_symbol_game_runtime/src/{pfp_task_turn.rs,prompt_artifact.rs,driver.rs,pfp_gate/,rewriting/}`
  - `anomalon/omega_engine/crates_rs/pfp_operads/src/{mining.rs,grounding.rs,loading.rs,families.rs,families/sealed.rs,families/immune.rs,bin/pfp_operad.rs}`
  - `anomalon/omega_engine/crates_rs/omega_woland_bench/src/{lib.rs,arms.rs,host_solve.rs,manifest.rs,runner.rs,learn/{mine.rs,warm.rs,formulary.rs,reuse.rs}}`
  - `anomalon/omega_engine/pfp/{projection.py,shelf.py,gate.py,domain/bounded_contexts/symbol_game/stages/stages.py,use_cases/pfp_prompt.py,workflows/wf0002/workflow.py,workflows/wf0003/workflow.py,workflows/wf0005/{packet.ebnf,rewrite.py},workflows/families/{base.py,layer7.py,exclusions.py,learning.py,candidates.py,repair.py},workflows/wf54_offline/controls.py}`
  - `anomalon/omega_engine_woland/{use_cases/self_digestion.py,infrastructure/providers/anthropic_messages.py,documentation/absorbed_swarm_experiments.md}`
  - `omega_codex/experiments/pfp/{workflows/wf52_finite_qm_benchmark/README.md,workflows/wf53_industry_replacement_benchmark/README.md,workflows/wf54_five_seam_mechanism_showcase/README.md,pfp_core/llm_mechanisms.py}`
- **`supplies_terms`:** Pillar 1 PFP wire, sovereignty, two-pass mistake-mining, 5-seam instrumentation, and 48-family Rust host unification terms consumed at `PROMPT_5_CROSS_PILLAR_SEAM_GLUING` ($C^1$ Čech gluing check).
- **`non_authority_rule`:** All designs, schemas, cuts, and port plans in this specification carry `AuthorityEffect: None`. Neither an LLM seat, a Python orchestrator, a 5-seam instrument, nor an automated miner may emit `PROMOTED` or `ACCEPT`.
- **`Receipt` & Legacy Identifier Discipline:** Results hold force only on declared `Terms` checked by a machine-verified `Receipt`. Prose uses `Terms` and keeps legacy `admission` or `certainty` code tokens (`CandidateAdmission`, `PromptColour::admit`, `HumanAdmissionApplierV1`, `ADMISSION_RULE_A_SHA256`, `EmptyAdmission`, `prime_000_admission`, `admission_proposal`, `NO_ADMISSIBLE_REPLY`, `admit_rules`, `admit_rule_a`, `admitted_constructors`, `FALSE_CERTAINTY`) exclusively inside backticks as exact observed identifiers.

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Symbols, line spans, schemas, refusal codes, budgets, and empirical outcomes directly observed on disk in `anomalon@1ccfd859cc` and `experiments/pfp/`.
- **`[PROPOSED_DESIGN]`**: Target $C^0$-aligned PFP consolidations, `RuntimeRequestV2` / `omega-canonical-v1` / `rfc8785-jcs` migrations, `omega_retinue_specs` bindings, and the Rust port of `WF19`, `WF41`, and `WF51`.
- **`[OPEN_RESIDUAL]`**: Observed float-leak paths, legacy default flags, stale YAML stage-count bounds, and unexecuted live benchmarks retained explicitly without smoothing.
- **`[MISSING_SOURCE_SYMBOL]`**: Prompt- or $C^0$-cited symbols absent on disk at `anomalon@1ccfd859cc` (inherited `RuntimeRequestV2`, `src/invoke/mod.rs`, `DdcOp` owner inside `omega_operad_canon`, and `pfp_operads/src/families/{wf19,wf41,wf51}.rs`).

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Direct inspection of anomalon@1ccfd859cc and omega_codex/experiments/pfp confirms that the
  modern Symbol Game (PFP) already enforces asymmetric untrusted-proposer vs sovereign-host
  boundaries (38-glyph SYM SYS, mss-boundary-v1 contiguous byte partitions, CompactContextV1
  at 1300 chars, PromptShapeShelf, HIDDEN_KEYS/FORBIDDEN_CONTEXT_KEYS/FORBIDDEN_AUTHORITY_FIELD
  refusals, projected wire schema vs unprojected declared_answer_schema, Stage10Response
  authorized_by=None, two-pass digit-free pre-mining in pfp_operads::mining, strict descent in
  driver.rs, whole-corpus self_digestion.py, WCold->WWarm->HostOnly in omega_woland_bench, and
  5 bounded seams in WF54), while exposing concrete residuals to resolve under the frozen C^0
  spine: sorted_ascii_json migration onto omega-canonical-v1/rfc8785-jcs, RuntimeRequestV2
  unification, prompt_artifact.rs normalize_hint_magnitude and driver.rs ObstructionHintV1 f64
  touchpoints, gate.py require_parent_verification=False default, stale 8-stage bounds in
  pfp_data_types.yaml and pfp_stage_transition_contract.yaml, and porting WF19, WF41, WF51 from
  layer7.py into pfp_operads::families alongside immune consolidation.
evidence_scope: >
  Read-only inspection of all Prompt 1 holds_on files in C:\Users\a343o\source\repos\anomalon
  at commit 1ccfd859ccfd9f074571f4a463ada4dd6c7b280e and omega_codex/experiments/pfp/, bound
  verbatim to P0_SHARED_SPINE_LOCK.md Section 3.3 and cross-checked against 01_MODERN_SYMBOL_GAME_PFP.md.
  No Rust compilation or Python test execution was performed during specification authoring.
next_concrete_test: >
  In woland_retinue_review: verify zero Claim Hygiene hits, zero banned Terms substitutes, and
  valid relative links on P1_MODERN_SYMBOL_GAME_PFP.md. In anomalon (implementation phase): run
  cargo test --offline -p omega_symbol_game_runtime -p pfp_operads -p omega_woland_bench -p
  omega_symbol_game and pytest across omega_engine_pfp/tests/ and wf52-wf54 test suites.
```

### 1.1 Claim Hygiene Summary

1. **What it supports:**
   - A source-verified Pillar 1 specification reconciling every `terms.holds_on` file on disk in `anomalon@1ccfd859cc` and `experiments/pfp/` against the frozen $C^0$ contract spine in [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md).
   - Exact wire, budget, and refusal specifications for the $L_1$-sparse stack (`SYM SYS`, `mss-boundary-v1`, `CompactContextV1`, `PromptShapeShelf`), untrusted-proposer vs. sovereign-host isolation (`pfp_task_turn.rs`, `prompt_artifact.rs`, `pfp_gate/`, `provider_output_schema` vs. `declared_answer_schema`, `Stage10Response.authorized_by: Literal[None]`), two-pass no-answer pre-mining + LLM-free `HostOnly` learning (`pfp_operads::mining`, `driver.rs`, `self_digestion.py`, `omega_woland_bench::learn`), optional bounded 5-seam instrumentation (`WF54`), and a concrete Rust port plan for `WF19`, `WF41`, and `WF51` (`48/48` unified families).
2. **What it does not support:**
   - Any post-consolidation compilation or runtime execution pass in `anomalon@1ccfd859cc` (`anomalon` was inspected read-only and not rebuilt).
   - That `WF52`, `WF53`, or `WF54` show live frontier accuracy gains from offline `EIS`/`PCIV` filtering or from in-prompt mathematical guidance (retained negative empirical baselines show the opposite).
   - That Layer-2 syntax/logit-masking or any automated prompt/seam mechanism validates mathematical truth or grants promotion authority (`AuthorityEffect: None`; `NO_UNVERIFIED_PROSE_GATE`).
3. **Narrowest defensible claim:**
   - All five tasks of `PROMPT_1_MODERN_SYMBOL_GAME_PFP` are already partially or wholly realized in separate inspected modules across `anomalon@1ccfd859cc` and `experiments/pfp/`, and binding them onto the single frozen $C^0$ spine (`RuntimeRequestV2` / `RuntimeOutcomeV2`, 2 canonical JSON profiles, `omega_retinue_specs`, exact `BigRational`/`GF(2)` channels, and `WF19`/`WF41`/`WF51` Rust ports) closes the identified float, schema, and split-family residuals while keeping every retained empirical boundary intact.
4. **Next test needed:**
   - Run automated Claim Hygiene, `Terms`-wording, and link checks on `P1_MODERN_SYMBOL_GAME_PFP.md`, then during implementation execute `cargo test --offline -p omega_symbol_game_runtime -p pfp_operads -p omega_woland_bench -p omega_symbol_game`, `pfp_operad family check-all` (verifying `48/48` parity including ported `WF19`, `WF41`, `WF51`), and `py -3.12 -m pytest` on `omega_engine_pfp/tests/` and `experiments/pfp/workflows/wf54_five_seam_mechanism_showcase/tests/`.

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Prompt 1 assumes all PFP YAML specs align at 11 stages and all exact channels forbid f64; direct inspection refutes complete cleanliness on disk (pfp_data_types.yaml:1668,1726 and pfp_stage_transition_contract.yaml:23 retain 8 stages; prompt_artifact.rs:255-274 normalize_hint_magnitude permits non-integer f64; driver.rs:217,224 casts u64 to f64; gate.py:93 defaults require_parent_verification=False). All five residuals are flagged [OPEN_RESIDUAL] rather than smoothed over."
  - "Prompt 1 frames 5-seam white/grey-box mechanisms and L1-sparse codecs as enhancements; retained negative baselines (WF52, WF53, absorbed_swarm_experiments R2-R4, template_operad_compressed.yaml) establish that token reduction or prose guidance without host verification yields 0 delivery delta or false confidence. Both baselines and refusal paths (NO_UNVERIFIED_PROSE_GATE, FLOAT_IN_EXACT_CHANNEL) are kept first-class."
  - "Porting WF19, WF41, WF51 from layer7.py into pfp_operads::families risks entrenching pfp_operads/src/families/immune.rs (one of the 4 split immune engines from Cut 2); Section 6 explicitly sequences the immune consolidation dependency so WF19/WF41 do not harden a duplicate immune crate."
should_continue: true
```

### 2.1 Retained Empirical Baselines (Non-Negotiable Bounds) `[EXISTING_OBSERVED]`

| Baseline Source | Exact Disk Location | Quantitative Observation | Mandatory Design Constraint Imposed on P1 |
|---|---|---|---|
| **`WF52` Finite-QM Benchmark** | `experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md` (L3, L39, L45) | `24` graded live attempts (`USD 0.055614` settled spend); best `88/100` (DeepSeek self-critique) vs `83/100` direct; **every delivered answer retained math errors** (`0/24` error-free); pinned sources keep `dag/benchmark/...` path strings (`NATIVE_BINARY_CHANGED` custody drift if rewritten). | Self-critique and partial host panels never certify a final answer; LLM replies stay `AuthorityEffect: None`; pinned historical SHA-256 custody bytes remain untouched. |
| **`WF53` Industry Replacement Benchmark** | `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md` (L68–133) | Offline policy matrix (`4` tasks $\times$ `6` arms): omitting `~5.6k` tokens of industry rules/skills cut estimated tokens **`4`–`11x`** at equal correct counts (`6/7` on `t1, t2, t4`; `5/6` on `t3`); **`pfp_eis_pciv_regulated` achieved `0` delivery delta** over `direct_with_public_checks` offline (`decide()` holds only when host danger Signal 2 fires); live campaign prepared (`USD 0` spent). | Public host checks + `1` bounded repair are the primary accuracy lever; `L1`-sparse token reduction does not establish semantic validity; offline `EIS`/`PCIV` gating adds zero delivery delta without live host Signal 2. |
| **Absorbed Swarm Experiments `R2`–`R4`** | `anomalon/omega_engine_woland/documentation/absorbed_swarm_experiments.md` (L42–58) | **`R2` (`400` tasks, `5` Haiku seats, `4`-unit budget):** LGGR in host rules yielded **`+0.268`** accuracy (95% CI `[0.225, 0.309]`), whereas LGGR as in-prompt guidance yielded **`-0.001`** (CI `[-0.013, 0.013]`). **`R3`:** Fast LGGR produced `46` out-of-model false accepts vs `24` for uncertainty reduction. **`R4`:** Conventional feedback recovered `3/3` faults vs `2/3` for LGGR in concurrent pilot (`1/2` vs `1/2` serial). | Enforce `NO_UNVERIFIED_PROSE_GATE`: mathematical rules live in deterministic Rust host logic, never prompt prose; fast selectors require an out-of-model guard. |
| **Compressed Operad Template (`COPP-v2-COMPACT`)** | `anomalon/omega_engine/pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml` | `18,162` baseline vs `1,270` compressed input tokens (`14.30x` ratio), `7/7` stored lexical flags across `pilot_004`–`pilot_010`, explicitly `historical_stored_records_not_provider_attestation` (`pilot_008` zero-output seed had `passed=true`). | Token compression ratio never stands in for host semantic verification. |

### 2.2 Explicit Refusal Paths & `[MISSING_SOURCE_SYMBOL]` Ledger

1. **`NO_UNVERIFIED_PROSE_GATE` (Task Requirement):**
   - **Rule:** Refuse any mechanism, prompt template, or workflow arm that injects mathematical guidance prose as a substitute for deterministic host checking (`R2`: `-0.001` prose delta vs `+0.268` host rule delta; `controller.yaml` `[EVIDENCE]`).
   - **Enforcement Mapping:**
     - `pfp_gate/mod.rs`: `evaluate_candidate_payload` rejects unparsed prose strings (`MALFORMED` / `SCHEMA_VIOLATION`) and `verified: true` without an answer (`FALSE_CERTAINTY` / `UNEARNED_VERDICT`).
     - `pfp_task_turn.rs:202`: `"Your answer is an untrusted proposal; schema validity is not task acceptance."`
     - `pfp_operads/src/host.rs` & `families.rs:105`: any family walk recording zero host predicates refuses with `NO_HOST_PREDICATE`.
     - `gate.py:93` (`[OPEN_RESIDUAL]`): flip `CandidateEvaluationGateV1(..., require_parent_verification: bool = False)` default to `True` so `ACCEPTED` requires a parent `VerificationRecord` (`VERIFICATION_REQUIRED`).
2. **`FLOAT_IN_EXACT_CHANNEL` (Task Requirement & $C^0$ Alignment):**
   - **Rule:** Refuse any unprojected float literal (`f32`, `f64`, Python `float`, JSON non-integral float) in canonical wire digests or exact verification channels.
   - **Observed Enforcement & `[OPEN_RESIDUAL]`:**
     - `[EXISTING_OBSERVED]` `pfp_task_turn.rs:62-72` (`sorted_ascii_json`), `pfp_operads::grounding::integers`, `shelf.py:191` (`isinstance(p, bool)` + `Fraction`), `llm_mechanisms.py:109-116` (`_require_exact_fraction` -> `ZERO_FLOAT_LAW`), and `contracts/pfp_stage_transition_contract.yaml:26` (`REFUSED_FLOAT`) all reject floats.
     - **`[OPEN_RESIDUAL]` Float Touchpoints Found on Disk:**
       1. `omega_symbol_game_runtime/src/prompt_artifact.rs:255-274` (`normalize_hint_magnitude`): validates finiteness via `.parse::<f64>()` and, if not a `BigInt`, returns `Ok(raw.clone())`, allowing non-integer JSON floats into `open_obstructions[].magnitude` inside the SHA-256-hashed `PromptArtifactV1` payload.
       2. `omega_symbol_game_runtime/src/driver.rs:217,224`: constructs `ObstructionHintV1` with `magnitude: Some(state.current_phi1 as f64)` and `Some(state.current_gamma2 as f64)` before calling `compile_prompt_artifact`.
     - **`[PROPOSED_DESIGN]` Closure:** Replace `ObstructionHintV1.magnitude` and `normalize_hint_magnitude` with exact integer/string rational (`BigInt`/`BigRational` string `"p/q"` or exact integer), rejecting any non-integral JSON float in `PromptArtifactV1` with `FLOAT_IN_EXACT_CHANNEL` (`NOT_EXACT`).
3. **`[MISSING_SOURCE_SYMBOL]` Discrepancies Observed at `anomalon@1ccfd859cc`:**
   - **Inherited from $C^0$ (`P0_SHARED_SPINE_LOCK.md`):** `RuntimeRequestV2` is absent on disk (`DaemonRequest` in `daemon.rs:43` + `RuntimeRequestV1` in `invoke.rs:185`); `src/invoke/mod.rs` is absent (`src/invoke.rs` is root); `DdcOp` is owned by `omega_types/src/ddc_op.rs:21` rather than `omega_operad_canon/src/lib.rs:16`.
   - **Pillar 1 Family Modules:** `omega_engine/crates_rs/pfp_operads/src/families/wf19.rs`, `wf41.rs`, and `wf51.rs` are `[MISSING_SOURCE_SYMBOL]` on disk (`families.rs:39-81` skips `wf19`, `wf41`, and stops at `wf49`), confirming Task 5's exact port target from `omega_engine_pfp/workflows/families/layer7.py`.
   - **YAML Stage-Count Drift (`[OPEN_RESIDUAL]`):** `pfp_data_types.yaml:1668,1726` (`maximum: 8` / `default: 8`) and `pfp_stage_transition_contract.yaml:23` (`"All 8 stages"`) lag behind `stages/controller.yaml:3` (`public_stage_count: 11`) and `stages.py:40` (`STAGE_COUNT = 11`).

---

## Verbatim $C^0$ Shared Contract Spine Lock (`P0_SHARED_SPINE_LOCK.md` Section 3.3)

> **Binding Rule:** Pasted verbatim from [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) Section 3.3 so `PROMPT_5_CROSS_PILLAR_SEAM_GLUING` checks exact $C^0$ parity across Pillars 1–4.

#### A. Shared Types, Exact Fields & Closed Vocabularies (`C^0`)

| Contract Symbol | Canonical Owner (`anomalon@1ccfd859cc`) | Exact Fields / Closed Variants (`C^0`) | Frozen Invariant |
|---|---|---|---|
| **`RuntimeRequestV2`** `[PROPOSED_DESIGN]` *(`[MISSING_SOURCE_SYMBOL]` at `1ccfd859cc`)* | `omega_symbol_game/src/{invoke.rs, daemon.rs, mcp.rs}` | `schema_version: String` (`"omega.symbol-game.runtime-request.v2"`), `request_id: Option<String>`, `action: String`, `payload: Value` (`#[serde(deny_unknown_fields)]`) | Replaces split `DaemonRequest` + `RuntimeRequestV1` on v2 CLI, daemon, and MCP; retires `"woland_support"` & `"woland_support_file"`. |
| **`RuntimeOutcomeV2`** | `omega_symbol_game/src/invoke.rs:576-589` | `schema_version: String` (`"omega.symbol-game.runtime-outcome.v2"`), `action: String`, `success: bool`, `result: Option<Value>`, `refusal: Option<RuntimeRefusalV1>`, `authority_effect: String` (`"None"`), `request_id_sha256: Option<String>`, `input_digest: Option<String>`, `binary_sha256: Option<String>` (`#[serde(deny_unknown_fields)]`) | `authority_effect` fixed `"None"`; `success == false` requires `refusal.is_some()` and `result.is_none()`. |
| **`RuntimeRefusalV1`** | `omega_symbol_game/src/invoke.rs:567-572` | `code: String`, `message: String`, `locus: String`, `details: Value` (`#[serde(deny_unknown_fields)]`) | Deterministic `classify_runtime_error` (`SCREAMING_SNAKE`, `<ADAPTER>_REFUSED`, `RUNTIME_ACTION_UNSUPPORTED`, `PANIC_UNCAUGHT`). |
| **`InputBinding`** | `omega_symbol_game/src/invoke.rs:105-110` | `action: &'static str`, `subject: Option<&'static str>`, `domain: &'static str` | Every `RUNTIME_ACTIONS` entry binds to a declared domain (`UNIVERSAL_INPUT_DOMAIN` or adapter domain). |
| **`SwarmSpecialization`**, **`PortName` (11)** & **`ACTS` (7)** | `omega_woland/src/specialization.rs:20-100` | `WOLAND_ANCESTOR = "omega.woland.swarm.v1"`, `WOLAND_SKILL = "/woland"`, `ACTS = ["I","II","III","IV","V","VI","VII"]`; **`PortName` (11):** `WolandRuntime`, `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`; `BudgetDefaults { max_rounds: 1..=10, compute_budget >= 1, max_cost_microusd }` | Narrowing-only child specialization (`within` parent ports, terminals, and budget); mirrored by `OmegaEngineWolandSwarm` (`woland_swarm.py`). |
| **`RoutingTerminal` (7)** & **`PfpTerminal` (10)** | `omega_types/src/routing.rs:15-100` | **`RoutingTerminal` (7):** `CheckPassed`, `RequiresLift`, `Repair`, `Refusal`, `NoRule`, `BudgetUnknown`, `Refused`. **`PfpTerminal` (10):** `Exact`, `Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `OpenObstruction`, `BlockedByEvidence`, `InfrastructureFailure`, `Refused`, `BudgetExhausted` | `OpenObstruction`, `BlockedByEvidence`, `InfrastructureFailure`, `Refused` project to `Refusal`/`Refused`; `BudgetExhausted` projects to `BudgetUnknown`. |
| **`Disposition` (11)** | `omega_woland/src/research_loop/routing.rs:18-45` | `Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `RepairNextRound`, `InvalidateAndRecheck`, `InfrastructureFailure`, `BlockedByEvidence`, `Refused`, `OpenObstruction`, `BudgetExhausted` | Only `RepairNextRound` & `InvalidateAndRecheck` continue rounds; 9 variants are terminal; full `Disposition` retained alongside lossy `RoutingTerminal` projection. |
| **`BudgetLedger` & `Limits` (13)** | `omega_woland/src/research_loop/{budget.rs, mission.rs:32-66}` | `ReservationState = {Pending, Settled, Reconciled, Released}`; **`Limits` (all 13 fields + defaults):** `max_rounds: 3`, `max_model_calls: 32`, `max_total_tokens: 120_000`, `max_cost_microusd: 0`, `max_tool_calls: 64`, `max_parallel_readers: 3`, `max_questions: 8`, `max_sources: 24`, `max_tool_attempts: 2`, `max_stalled_rounds: 2`, `max_wall_seconds: 2700`, `max_model_response_bytes: 131_072`, `max_source_bytes: 16_777_216` | Never resets across retries/repairs/releases; `max_cost_microusd == 0` disables paid dispatch (never unlimited); `release` still increments `model_calls`. |
| **`PromptColour` (7 + `Custom`)** | `omega_symbol_game_runtime/src/operad.rs:23-60` | `RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult`, `Custom(AdmittedColour)` | `Custom` accepted solely via `PromptColour::admit` against `omega_operad_theory/src/catalog/operad_colours.v1.json` (`UNDECLARED_COLOUR` otherwise). |
| **`OperadColour` (10)** | `omega_operad_canon/src/lib.rs:89-113` | `Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State` | Closed 10-sort meta-operad canon (`Status::{Settled, Proposed}`). |
| **`SkillOperandV1` (12 fields)** & **`OperandStatus` (3)** | `omega_symbol_game_runtime/src/operand.rs:16-45,113` | `OperandStatus = {Candidate, Promoted, Suppressed}`; **`SkillOperandV1` (12):** `operand_id: String`, `title: String`, `description: String`, `source_colour: String`, `target_colour: String`, `ddc_motif: String`, `content_bytes_len: u64`, `token_estimate: u64`, `status: OperandStatus`, `prompt_injection_text: String`, `replay_evidence_hash: String`, `authority_effect: String` | `select_operands_for_injection` injects iff `status == OperandStatus::Promoted` (`Candidate`/`Suppressed` refused with `UnpromotedOperandRefused`). |
| **`PromptGenomeV1` (8 fields)** & **`CustodyTier` (6)** | `omega_prompt_civilization/src/record.rs:70-80` | `CustodyTier = {Wild, Candidate, Reviewed, Admitted, Suspended, Revoked}`; **`PromptGenomeV1` (8):** `prompt_id`, `source_packet_refs`, `domain_model`, `parents`, `generation`, `birth_custody`, `protected_spans`, `authority_effect` *(where `prompt_id` holds `"genome_<sha256>"` computed by `compute_id` at L83–103)* | Immutable genome; execution mints `ExecutionOccurrenceV1`; protected spans enforced fail-closed (`PROTECTED_BOUNDARY_UNRESOLVED`). |
| **`AntiSkillSpecV2`**, **`AntiSkillStatus` (5)**, **`FailureClass` (12 + 12)** & **`IndependentDangerSignal` (7)** | `omega_epistemic_immune_system/src/{anti_skill.rs:15-28, danger_gate.rs}` & `omega_prompt_civilization/src/pharmacy.rs:33-58` | `AntiSkillStatus = {Proposed, Candidate, Admitted, Suspended, Retired}`; `IndependentDangerSignal = {NonZeroDualityGap, FloatInExactChannel, InvalidSignature, BoundaryLeakageDetected, TestRegressionObserved, UnmechanizedProofClaim, AdversarialPromptInfiltration}`; **`anti_skill::FailureClass` (12):** `SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`; **`pharmacy::FailureClass` (12):** `SelfCertification`, `FakeReceipt`, `ConclusionPreload`, `SchemaSemanticLaundering`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `PersonaAuthorityLeak`, `PrivateCotDependency`, `VersionDuplication`, `DetectRepairCoupling` | Activation requires 4-part conjunction: `Admitted` AND Signal 1 match AND independent host Signal 2 AND not `Suspended`. Signal-1-only yields `HoldUncorroborated`; model-authored Signal 2 yields `TWO_SIGNAL_COLLAPSE`. |
| **`AllostericConsensusGate`** & **`TregSupervisor`** | `omega_epistemic_immune_system/src/{allostery.rs, regulation.rs}` | `HillParameters { coefficient: 1..=16, constant > 0 }`; `AllostericConsensusGate { threshold in (0,1), cap > 0, <= 4096 sensors }`; `TregSupervisor` default `1/10`, `min_samples = 10` (`POLICY_ID = "omega.eis.false-discovery-proportion.v1"`) | Exact `BigRational` / `Ratio<u64>` / `BigUint` cross-multiplication (`FP/(TP+FP) > threshold`); zero `f64`. |
| **`DdcOp` (8)**, **`DdcDialect` (3)**, **`EpisodeStatus` (4)** & **`BinaryCochainSegment`** | `omega_types/src/ddc_op.rs:21`, `omega_woland/src/stage/ddc_tape_evaluator.rs:29`, `omega_wdp/src/ddc/{episode.rs, degree_tower.rs, parser.rs}` | `DdcOp = {ExactRepair ("E"), ResidualProjection ("R"), ContextExposure ("C"), Integration ("I"), Lift ("Λ"), Descent ("D"), Refusal ("M"), Terminalize ("T")}`; `DdcDialect = {LegacyV1, OearsV1, ExperimentalZV1}`; `EpisodeStatus = {OpenObstruction, Resolved, Refused, Terminalized}` | Canonical `DdcOp` single owner in `omega_types`; `Gamma2 > 0` forbids `Resolved` and forbids `E` (remains `OpenObstruction`); `BinaryCochainSegment` checks `d_k o d_{k-1} == 0` over `GF(2)`. |
| **`Stage10Response`** | `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py:387-395` | `stage: Literal[10]`, `terminal: StrictStr`, `routing_terminal: StrictStr`, `remaining_obligations`, `authorized_by: Literal[None]` | Human promotion firewall: `authorized_by` MUST stay `None`; automated stages never emit `PROMOTED` or `ACCEPT`. |

#### B. Exact Arithmetic vs `f64` Demarcation (`C^0`)

| Channel / Computation | Required Exact Type (`C^0`) | Prohibited Type | Refusal on Violation |
|---|---|---|---|
| **Residuals (`Phi1`, `Gamma2`, `Xi`), `DdcTapeParser`, `StepReceipt`, LGGR `Q * D`, `AllostericConsensusGate`, `TregSupervisor`, Python score/consensus** | Rust `num_rational::BigRational`, `Rational64`, `Ratio<u64>`, `Ratio<u128>`, `BigInt` / `BigUint`; Python `fractions.Fraction`, strict `int` (`type(x) is int`, rejecting `bool`) | `f32`, `f64`, Python `float`, `bool` in numeric slots | `NOT_EXACT`, `INVALID_RESIDUAL_TEXT`, `FloatInExactChannel`, `SIGNAL_OUT_OF_RANGE` (`> MAX_EXACT_BITS = 256`) |
| **Cochain Complexes (`BinaryCochainSegment`, `BinaryLinearMap`)** | `GF(2)` (`F_2` bit-packed / exact integers `<= MAX_SIMPLEX_DEGREE = 62`) | Floating-point linear algebra | `CochainIdentityViolation` (`d_k o d_{k-1} != 0`) |
| **JSON Canonicalization Numbers** | Profile A (`omega-canonical-v1`): integral / string-tagged rational only (floats refused). Profile B (`rfc8785-jcs`): safe integers `\|n\| <= 2^53 - 1` (number-free `strict_jcs` in `abstention_receipt.rs`). | Arbitrary floats in hashed verification payloads | `PFP_TASK_INVALID`, integer-safe range refusal, `FloatInExactChannel` |
| **Permitted `f64` Boundary (Explicit Isolation)** | Advisory display telemetry, approximate heuristic SBE density ordering *before* exact verification (`prompt_geometry.py` strips SBE density before digesting); `[OPEN_RESIDUAL]` `LittleDisksConfiguration` in `omega_operad_theory` | Any verdict, gate decision, digest, budget, or residual contraction | Gate refuses any `f64` input entering exact channels |

#### C. Closed Refusal Code Table & Bounded Budgets (`C^0`)

| Refusal Code | Owner Module | Trigger Condition |
|---|---|---|
| `TWO_SIGNAL_COLLAPSE` | `omega_epistemic_immune_system/src/{activation.rs, independence.rs, danger_gate.rs}` | Signal 2 authored by model, by Signal-1 matcher, shares digest/span with Signal 1, or lacks independent host observation |
| `UNPROMOTED_OPERAND_REFUSED` (`UnpromotedOperandRefused`) | `omega_symbol_game_runtime/src/operand.rs` | `OperandStatus::Candidate` or `Suppressed` attempted for prompt injection |
| `UNDECLARED_COLOUR` | `omega_symbol_game_runtime/src/operad.rs` | `PromptColour::admit` receives name absent from `operad_colours.v1.json` |
| `FORBIDDEN_AUTHORITY_FIELD` | `omega_symbol_game_runtime/src/prompt_artifact.rs:82-89` | Payload contains `passed`, `verified`, `promotion_eligible`, or `trusted` |
| `DERIVED_FIELD_MISMATCH` / `PROTECTED_BOUNDARY_UNRESOLVED` | `omega_prompt_civilization/src/record.rs:6` | Prompt genome re-derivation disagrees or protected span crosses/breaks boundary |
| `NOT_EXACT` / `SIGNAL_OUT_OF_RANGE` | `omega_epistemic_immune_system/src/allostery.rs` | Float/bool in exact sensor, `> MAX_EXACT_BITS (256)`, or `> 4096` sensors |
| `INVALID_RESIDUAL_TEXT` | `omega_wdp/src/ddc/parser.rs:83` | Malformed rational or exponent `> MAX_DECIMAL_EXPONENT (4096)` |
| `SWARM_PROVIDER_REPLY_TOO_LARGE` / `TRANSPORT_ERROR` | `omega_woland/src/providers/transport.rs` | Provider HTTP body exceeds `MAX_REPLY_BYTES` (`1_048_576`) or stream interrupts |
| `BUDGET_ARITHMETIC_OVERFLOW` / `BUDGET_INVALID` | `omega_woland/src/{research_loop/budget.rs, specialization.rs}` | `u64` spend overflow or `max_rounds` outside `1..=10` |
| `PANIC_UNCAUGHT` / `RUNTIME_REQUEST_TOO_LARGE` / `RUNTIME_ACTION_UNSUPPORTED` / `DAEMON_REQUEST_INVALID` | `omega_symbol_game/src/{daemon.rs, invoke.rs}` | Daemon panic, frame size violation, unregistered action, or invalid JSON/schema |
| `MISSING_SOURCE_SYMBOL` / `CONTRACT_BOUNDARY_REGRESSION` | Prompt 0 / `omega_context_verify` / `omega_contracts` | Cited source/symbol absent on disk, zero-`reqwest` or historical replay weakened, or `omega_contracts/build.rs` BCNF boundary breached |
| `REFUSE_EMPTY_HOLDS_ON` / `CLAIM_NO_TERMS` / `RefusalCode::EmptyHoldsOnTerms` *(Lean `DER-13000` `no_terms_refused`)* | `omega_solvers/src/cert_claim_terms_gate.rs:178,195`, `omega_woland/src/claim_terms.rs:251`, `omega_solvers/src/cert_reasoning_gates.rs:137-138` | Claim or candidate verdict submitted with empty `holds_on` term list |

**Bounded Budgets (`C^0`):**
- `COMPACT_CHAR_BUDGET = 1300` (`omega_engine_pfp/projection.py:19`)
- `MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_INJECTED_OPERANDS = 3`, `MAX_TOTAL_INJECTED_TOKENS = 1200` (`omega_symbol_game_runtime/src/operand.rs:16-19`)
- `MAX_SAFE_PATTERN_CHARS = 256` (`omega_epistemic_immune_system/src/thymus.rs:12`)
- `MAX_EXACT_BITS = 256`, max consensus sensors `= 4096`, `HillParameters.coefficient in 1..=16` (`allostery.rs:29,63,164`)
- `MAX_DECIMAL_EXPONENT = 4096` (`omega_wdp/src/ddc/parser.rs:79`)
- `MAX_LGGR_CELLS = 4096` (`omega_local_green_global_red_lggr/src/lggr_v.rs:40`)
- `MAX_SIMPLEX_DEGREE = 62` (`omega_wdp/src/ddc/degree_tower.rs:7`)
- Wire ceilings: `MAX_RUNTIME_REQUEST_BYTES = 65_536`, `MAX_MCP_MESSAGE_BYTES = 1_048_576`, `MAX_REPLY_BYTES = 1_048_576`, `MAX_ARTIFACT_MCP_MESSAGE_BYTES = 12_587_008` (`12 MiB + 4096`), `execute_file` / file-relay ceiling `= 67_108_864` (`64 MiB`, `woland_support.rs:34`)

#### D. `Terms` Invariants & Legacy Identifier Retention (`AGENTS.md`, `DER-13000`)

- **Force Only on `Terms`:** A result has force only on its declared `Terms` (`holds_on` list, linked via `supplies_terms`) verified by a machine-checked `Receipt` (`omega_solvers/src/cert_claim_terms_gate.rs`; `omega_woland/src/claim_terms.rs`).
- **Non-Empty `holds_on` Gate (`REFUSE_EMPTY_HOLDS_ON` / `CLAIM_NO_TERMS` / `EmptyHoldsOnTerms`; Lean `DER-13000` `no_terms_refused`):** Any claim or verdict with an empty `holds_on` list is refused by the Rust gates (`cert_claim_terms_gate.rs:178,195`, `claim_terms.rs:251`, `cert_reasoning_gates.rs:137-138`).
- **Two-Party Agreement / No Outside Viewer:** What two observers distinguish, the records they keep, and how records cross boundaries must match on shared rows (`holds_on`); differing criteria indicate unaligned terms rather than disagreement on shared terms.
- **Prose vs Legacy Identifier Discipline:** Prose MUST use `"terms"` rather than legacy `admission` identifiers (`admission` is allowed only in explicit code symbols) and MUST avoid the prohibited substitute terms listed in `AGENTS.md`. Existing code and DAG identifiers containing `admission` (`CandidateAdmission`, `PromptColour::admit`, `immune_admission`, `HumanAdmissionApplierV1`, `ADMISSION_RULE_A_SHA256`, `EmptyAdmission`) remain verbatim in backticks until dedicated rename changesets.
- **Constitutional Non-Authority:** Every $C^0$ spec, receipt, operand, genome, and stage hand-off carries `AuthorityEffect: None` (`Stage10Response.authorized_by: Literal[None]`); automated loops never emit `PROMOTED` or `ACCEPT`.

*(Leaf Spec Boundary Lock from `P0_SHARED_SPINE_LOCK.md` Section 4: `omega_retinue_specs` owns the canonical 36-file `gates/` bundle, 11 stages, 20 modes, and reconciled 102-module `type_register`; preserves legacy `"PFP-07-MASTER"` alias alongside canonical `"PFP-07-THE-MASTER"`; fixes `pfp_data_types.yaml:1668,1726` stage ceiling to `11`; leaves `omega_contracts/build.rs` and `council_canon.rs` 100% unmodified.)*

---

## 3. `l1_sparse_wire_and_rewriting_spec`

### 3.1 $L_1$-Sparse Communication Stack (Task 1) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`

Rather than exchanging unbounded prose histories where models drift or leak hidden context, PFP enforces a four-tier $L_1$-sparse stack anchored in `omega_engine_pfp/infrastructure/yaml/` and `omega_engine_pfp/{projection.py,shelf.py}`:

1. **`PfpMss0GrammarConstraint` (`SYM SYS` 38-Glyph Alphabet) `[EXISTING_OBSERVED]`:**
   - Declared in `pfp_data_types.yaml:689-745` (`PfpMss0GrammarConstraint`, `PfpOpSemantics`, `PfpMss0TypingRules`):
     - `node_labels`: `a..z` (`26` lowercase ASCII letters)
     - `numeric_labels`: `0..9` (`10` ASCII digits)
     - `delimiters`: `<`, `>` (`2` structural delimiters; `<>` is a two-glyph expression, not a 39th atomic glyph)
   - **`PfpOpSemantics` (`L713-726`):** `default_layer = 1` (`syntactic_binary_operator`). Numeric labels acquire arithmetic/weight meaning solely via an explicit license (`numeric_license_rule`). Unlicensed `arithmetic`, `multiplication`, `tensor_product`, `boundary`, `coboundary`, `causality`, `optimization`, and `physical_transition` are forbidden.
   - **`PfpMss0TypingRules` (`L727-745`):** 6 structural strata: `N` (Node, 0-simplex), `L` (Edge, 1-simplex), `C2` (Cycle, closed 1-chain distinct from filled face), `F1` (Face, 2-simplex requiring declared 2-cell), `M1` (Mass, topological lock requiring `LockStructure`, `ObstructionClass`, `ConstraintInvariant`), `H1` (SelfModel, recursive locus).
   - **Scope Fence (`stages/controller.yaml:13-19`):** `SYM SYS` constrains only the explicitly selected symbolic wire codec (e.g., `WF5`'s `workflows/wf0005/packet.ebnf` with `MAX_WIRE_BYTES = 65536` and nesting depth `<= 3` in `wf0005/rewrite.py:16,94-98`), never outer JSON/YAML field names.

2. **`mss-boundary-v1` Contiguous Byte-Exact Span Partition (`rewriting_types.yaml`) `[EXISTING_OBSERVED]`:**
   - Schema `omega.pfp.rewriting.types.v1` (`rewriting_types.yaml:1-43`, mirrored in `pfp_data_types.yaml:1538-1562` `PfpRewritingContract`):
     - Closed `span_roles`: `task`, `constraint`, `context`, `output`, `unresolved`.
     - `partition_rules`: `contiguous`, `disjoint`, `byte_exact`, `no_gaps`, `no_overlap`, `no_duplication`, `spans_cover_whole_utf8_prompt` over half-open byte intervals `[start_byte, end_byte)`.
     - Wire shape: `<<p><v1>(<<role><sN>>)+>` with `symbols_in_order_from_s0: true` and `natural_language_location: external_codebook` (e.g., `"Summarize it.Be brief now"` `25` bytes -> `<<p><v1><<q><s0>><<c><s1>>>` with `s0: [0, 13)`, `s1: [13, 25)`).
     - Four model-checked predicates (`rewriting_types.yaml:24-28`): `prompt_sha256_matches_utf8_bytes`, `partition_length_matches_prompt`, `one_symbol_per_span`, `symbol_text_equals_source_substring`.
   - `wf0005/rewrite.py:23-120` implements checked lowering (`WF5_UNSUPPORTED_SEED_LANGUAGE`, `WF5_SOURCE_INTEGER_SYNTAX`, `WF5_PACKET_DEPTH`, `WF5_PACKET_INTEGER_SYNTAX`) and enforces exact roundtrip `render_source(decode(encode(original))) == seed`.

3. **`CompactContextV1` (`projection.py:19-201`) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`:**
   - Frozen `ValueObject` (`schema_version = "pfp.compact-context.v1"`), enforcing **`COMPACT_CHAR_BUDGET = 1300`** (`OVER_BUDGET_CONTEXT_REFUSED` when `len(compact.to_json()) > budget`).
   - Required fields: non-empty `certified_scope` (`EMPTY_CERTIFIED_SCOPE`), `sha256:`-prefixed `receipt_sha256` (`MISSING_RECEIPT_SHA256`), and `uncertified_obligations`.
   - Anti-inflation invariant (`L147-170`): `final_answer_certified = True` is refused with `CONTRADICTION_FINAL_ANSWER_CLAIM` whenever `uncertified_obligations` is non-empty or when emitted from an intermediate mapping without `_allow_final_certified`.
   - **`[PROPOSED_DESIGN]` $C^0$ JSON Alignment:** `CompactContextV1.to_json()` (`L73`) currently uses `json.dumps(..., separators=(",", ":"), sort_keys=True)`; route new canonical digests of projected contexts through Profile A (`omega-canonical-v1`) or Profile B (`rfc8785-jcs`) with integer/rational-only checks (`FLOAT_IN_EXACT_CHANNEL`).

4. **`PromptShapeShelf` (`shelf.py:19-217`) `[EXISTING_OBSERVED]`:**
   - Content-addressed $O(1)$ lookup mapping `ShapeSignature(contract_id, regime_id, schema_digest)` (`sha256` over `"{contract_id}:{regime_id}:{schema_digest}"`) to `ShelfEntry(normalizer_id, verifier_set_id, uncertified_obligations, operad_pipeline, ...)` (`SHAPE_NOT_REGISTERED` on miss).
   - Algebraic geometry validators with exact refusal codes: `DUPLICATE_POWERS` (monomial exponent tuples, `(r, c)` sparse coordinates, cochain indices), `FIVE_COEFFICIENT_ARRAYS_REQUIRED`, `CLOSED_MONOMIAL_OBJECT_REQUIRED` (`{"powers", "coeff"}` only), `THREE_EXACT_EXPONENTS_0_TO_4_REQUIRED`, `NONMONIC_LEADING_COEFFICIENT` (`coeff != Fraction(1, 1)`), and `JSON_INTEGER_OUT_OF_PROFILE` (rejecting `isinstance(p, bool)` and degree `> 4`).

### 3.2 Untrusted Proposer vs. Sovereign Host Boundary (Task 2) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`

```text
  UNTRUSTED PROPOSER (AuthorityEffect: None)
   - Python PFP prompt builder strips HIDDEN_KEYS (stimulus) & redacts EXAMPLE_BLOCK
   - Provider receives projected schema (UNSUPPORTED_SCHEMA_KEYWORDS removed; $defs lifted)
   - Model returns structured JSON reply (or L1 wire)
         |
         |  RuntimeRequestV2 [PROPOSED_DESIGN] / NDJSON / --mcp
         |  Profiles: omega-canonical-v1 (A) + rfc8785-jcs (B)
         v
  SOVEREIGN RUST HOST (omega_symbol_game + omega_symbol_game_runtime)
   1. pfp_task_turn.rs: drop_bare_expected + validate_prepare_inputs + safe_context
      (refuses FORBIDDEN_CONTEXT_KEYS, expected_*/_*expected, fenced blocks -> PFP_TASK_INVALID)
      + verify_envelope_text_with_schema against FULL unprojected declared_answer_schema
   2. prompt_artifact.rs: object() refuses FORBIDDEN_AUTHORITY_FIELD
      ("passed" | "verified" | "promotion_eligible" | "trusted")
      + validate_header_and_digests (AUTHORITY_EFFECT_NON_NONE)
      + validate_dual_witness_and_count (EXACT_WITHOUT_DUAL_WITNESS / OPEN_CLOSED_WITH_DUAL_WITNESS)
   3. pfp_gate/{mod.rs, host_stages.rs}: FailClosedRefusalGate (PyVal int/bool/str separation)
      + 11-stage host rules (admit, select, receipt) + Stage10Response.authorized_by = None
   4. gate.py (Python): CandidateEvaluationGateV1 F-BIO-02 (STAGE_REENTRY_REFUSED on REJECTED)
```

Exact boundary mechanisms and `$C^0$` cuts:

1. **Ingress Blinding & Key Stripping (`pfp_task_turn.rs` & `pfp_prompt.py`) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`:**
   - `pfp_prompt.py:22-51` (`HIDDEN_KEYS`, `stimulus`) and `pfp_task_turn.rs:87-169` (`FORBIDDEN_CONTEXT_KEYS`, `is_safe_context_key`, `drop_bare_expected`, `validate_prepare_inputs`) enforce matching blinding: bare `"expected"` is dropped by `drop_bare_expected`, while the 11 `FORBIDDEN_CONTEXT_KEYS` (`held_out_terms`, `test_databases`, `ground_truth`, `optimal_cost`, `solution`, `category`, `note`, `oracle_answer`, `host_diagnostics`, `judge_diagnostics`, `checker_diagnostics`), `expected_*`/`*_expected`, and code fences (` ```json`, ` ```\n`, ` ```\r\n`) refuse with `PFP_TASK_INVALID`.
   - `verify_envelope_text_with_schema` (`L328-395`) parses strictly via `strict_json::parse` (rejecting duplicate keys), rejects trailing text other than `REPAIR_GUIDANCE_PREFIX` (`"\nBounded host repair guidance: "`), accepts 5-field typed envelopes or 6-field envelopes, and recomputes `input_sha256` against the full public object (`PFP_ENVELOPE_DIGEST_MISMATCH` on mismatch).
   - **`[PROPOSED_DESIGN]` $C^0$ Profile Cut:** `pfp_task_turn.rs:81` currently computes `input_sha256` via `sorted_ascii_json`. Under $C^0$ Task 1, newly prepared task turns stamp `canonicalization_profile: "omega-canonical-v1"` (Profile A, rejecting floats with `FLOAT_IN_EXACT_CHANNEL`), while `sorted_ascii_json` moves strictly into the read-only Versioned Legacy Replay Decoder (`omega_context_verify` / `omega_replay`, refusing fresh writes with `LEGACY_CANON_WRITE_RETIRED`).

2. **Authority-Smuggling Guard (`prompt_artifact.rs`) `[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`:**
   - `prompt_artifact.rs:78-91` (`object()`) refuses any JSON object containing `"passed"`, `"verified"`, `"promotion_eligible"`, or `"trusted"` with `FORBIDDEN_AUTHORITY_FIELD`.
   - `validate_header_and_digests` (`L435-451`) enforces `authority_effect == "None"` (`AUTHORITY_EFFECT_NON_NONE`) and canonical digest verification (`PROMPT_ARTIFACT_ID_MISMATCH`, `PROMPT_BODY_DIGEST_MISMATCH`).
   - `validate_dual_witness_and_count` (`L453-472`) binds `residual_colour`: `"Exact"` requires `dual_witness_required == true` and non-null `dual_witness_ref` (`EXACT_WITHOUT_DUAL_WITNESS`), while `"Open"`/`"Closed"` refuse non-null `dual_witness_ref` (`OPEN_CLOSED_WITH_DUAL_WITNESS`).
   - **`[OPEN_RESIDUAL]` Float Fix:** `normalize_hint_magnitude` (`L255-274`) currently permits non-integer floats via `.parse::<f64>()` fallback; tighten to exact `BigInt` or canonical `"p/q"` rational strings (`FLOAT_IN_EXACT_CHANNEL` otherwise).

3. **Projected Wire Schema vs. Unprojected Host Schema `[EXISTING_OBSERVED]`:**
   - `omega_engine_woland/infrastructure/providers/anthropic_messages.py:29-77` (`provider_output_schema`, `provider_response_schema`) strips `UNSUPPORTED_SCHEMA_KEYWORDS` (`minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `multipleOf`, `minLength`, `maxLength`, `maxItems`, `uniqueItems`, `minProperties`, `maxProperties`, `pattern`, `$id`) and lifts `answer.$defs` to envelope root (`STRUCTURED_SCHEMA_DEFS_COLLISION` on collision) strictly for provider transport.
   - `pfp_task_turn.rs:307-322,362-370` (`declared_answer_schema`) strips only the host-assigned `urn:pfp:answer:<sha256>` `$id` after verifying its SHA-256 digest and validates the envelope + candidate reply against the **full unprojected schema** (`minimum`, `pattern`, `maxItems`, etc. stay enforced host-side).

4. **11-Stage Pipeline, 20 Modes, 35 Gates, DPO/Rewriting & `Stage10Response.authorized_by: None` `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`:**
   - **11 Stages (`stages/controller.yaml:1-145`, `stages.py:20-395`, `pfp_gate/host_stages.rs:13-222`):** `HOST_STAGES = {1, 5, 7, 8, 9, 10}`; model turns execute only `2` (`ideation`, `seat_begemot`), `3` (`audit`, `seat_koroviev`), `4` (`l2_extraction`, `seat_begemot`), `6` (`adversarial`, `seat_margarita`), `11` (`evidence_plan`, `diagnostic_only == true`), plus Stage 1 repair when `missing_declarations` is non-empty. `host_stages.rs` enforces Stage 1 (`DECLARATION_KEYS = ["grammar", "equality_test", "coefficient_profile"]`), Stage 8 (`STAGE5_SURVIVORS_LESS_STAGE7_OBSTRUCTIONS`, `> 1` survivor -> `SELECTION_NEEDS_MASTER_TURN`), and Stage 9 (`OBLIGATION_CODES = ["ADVERSARY_CHECKED_NOTHING", "DECLARATION_FROM_MODEL_REPAIR"]`). Stage 10 (`stages.py:387-395`, `Stage10Response`) locks **`authorized_by: Literal[None]`**.
   - **20 Modes (`modes_manifest.yaml:1-108`):** 5 clusters (I Carrier/Representation `[1,2,6,15]`, II Internal Steering `[3,4,5]`, III Group/Cochain `[7,8,12,13]`, IV Dialectical/Adversarial `[10,11,14,16,17,20]`, V Foundational Mechanization `[9,18,19]`), plus `pfp_stage_transition_contract.yaml` (`Nilpotency: d1 @ d0 == 0`, `retract(lift(state)) == state`, `REFUSED_FLOAT`).
   - **Bounded Rewriting (`rewriting/{peak.rs, reduction.rs}`) & Kinetic Proofreading (`gate.py`):** `peak.rs` & `reduction.rs` enforce `HOST_PEAK_STEP_BUDGET = 10_000` and `HOST_PEAK_TERM_CHARS = 8_192`, compute host BFS `ClosedReachableSets`, and omit `Deserialize` on `PresentationPins` so unpinned claims report `TOKEN_SELF_CONSISTENT_ONLY` + `FW-PRESENTATION-UNKNOWN`. `gate.py:85-257` (`CandidateEvaluationGateV1`) enforces `STAGE_REENTRY_REFUSED` on `REJECTED` digests and `CHECKER_CLOSURE_INCOMPLETE` / `CHECKER_CUSTODY_MISMATCH` over `CHECKER_CLOSURE_FILES` (with `[OPEN_RESIDUAL]` `require_parent_verification: bool = False` flipped to `True` in `[PROPOSED_DESIGN]`).
   - **`omega_retinue_specs` & `RuntimeRequestV2` Bindings (`[PROPOSED_DESIGN]`):** All PFP gate, stage (`11` stages, fixing `pfp_data_types.yaml:1668,1726` & `pfp_stage_transition_contract.yaml:23`), mode, and `type_register` (`102` modules) assets reside in leaf crate `omega_retinue_specs` (zero `omega_contracts/build.rs` edits), and all PFP host calls (`pfp_task_turn`, `prompt_artifact`, `pfp_gate`, `rewriting`) route through `RuntimeRequestV2` -> `RuntimeOutcomeV2` (`authority_effect: "None"`) with build-generated `--mcp` schemas (`"additionalProperties": false`).

---

## 4. `mistake_mining_and_llm_free_path`

### 4.1 Two-Pass No-Answer Pre-Mining (`WF3` & `pfp_operads::mining`) `[EXISTING_OBSERVED]`

```text
  Pass 1 (No-Answer Miner)                         Host Screen (pfp_operads::mining.rs)
  seed_prompt + stimulus(spec["input"])            1. digit_errors: \d outside /source/quote -> NUMERICAL_GUIDANCE_FORBIDDEN:<ptr>
  -> MiningContract (<=2 operad_candidates,   -->  2. candidate_errors: DUPLICATE_MINED_OPERAD_ID, MINED_ARITY_MISMATCH,
     4 l2_guidance slots, no answers)                 MINED_SOURCE_QUOTE_MISSING, MINED_WITNESS_REF_UNKNOWN
                                                   3. guidance_errors: DUPLICATE_L2_GUIDANCE_SLOT, MISSING_TASK_L2_GUIDANCE,
                                                      L2_SOURCE_QUOTE_MISSING
         |
         v (freeze_attachment SHA-256: "UNVERIFIED_MINED_CANDIDATES")
  Pass 2 (SolverContract + solver_response_schema const/enum pins)
   + grounding.rs (rechecks SUM_SLOTS: concrete_spans, instantiated_arguments, parameter_bindings, preservation_obligations)
   + families/sealed.rs (Guard::leaks prevents any sealed number/text >=4 chars or ANSWER_KEYS word in prompts)
   + mining::reuse (matches (source_colours, target_colour, arity) signatures deterministically)
```

- **`pfp_operads/src/mining.rs:102-292`:** `digit_errors` walks the JSON tree (`NodeVisitor`) and flags any `\d` outside `["..", "source", "quote"]` with `NUMERICAL_GUIDANCE_FORBIDDEN:<json_pointer>`. `candidate_errors` and `guidance_errors` check arity agreement (`op.arity_agrees()`), verbatim source quotes (`op.source.found_in(&request.sources)`), catalogue/task witness references (`TASK_RESULT` or `request.catalogue`), and grounded slot coverage (`SUM_SLOTS` in `grounding.rs:22-27`).
- **`pfp_operads/src/grounding.rs:22-189`:** Independently rechecks the four grounded slots of `integer_sum` (`concrete_spans`, `parameter_bindings`, `instantiated_arguments`, `preservation_obligations`), reading JSON numbers as unbounded `BigInt` (`17.0` refused as non-integer) and refusing `UNBOUND_INTEGER_LIST_OPERATION` / `PUBLIC_BINDING_OR_DECLARED_CONSTRAINT_MISMATCH`.

### 4.2 Turn-Driver Strict Descent & `CemeteryRowV1` (`driver.rs`) `[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`

- **Strict Lyapunov Descent (`omega_symbol_game_runtime/src/driver.rs:41-400`):**
  - `EngineTurnStateV1` tracks `(round_seq, specification_digest, current_phi1, current_gamma2, open_defect_count, previous_code, previous_diff, open_obligations, promoted_operands, cemetery_count)`.
  - `step_with_replay(state, candidate: &DriverMovePacket, replay: &impl TurnReplay) -> StepOutcome` requires `ReplayedTurn` (which deliberately omits `Deserialize` so candidate JSON cannot fabricate metrics).
  - Pre-descent validation checks `REPLAY_BEFORE_STATE_MISMATCH`, `REPLAY_PROVENANCE_REQUIRED` (non-empty `checker_id` + 64-hex `receipt_sha256`), `REPLAY_OBLIGATIONS_INCONSISTENT` (`defects >= open_obligations.len()`), and `DECLARED_METRICS_MISMATCH` (`(declared_phi1, declared_gamma2) == (checked.phi1, checked.gamma2)`).
  - Frontier advances (`StepOutcome::Accepted` with hash-chained `DdcStepRowV1` via `assign_letter` and `compute_ddc_row_hash`) iff `(Phi1, Gamma2, defects)` is componentwise `<=` with at least one strict `<`. Otherwise, `StepOutcome::{RejectedMalformed, RejectedUnverified, RejectedNonDescent}` emits a `CemeteryRowV1` (`metrics_verified`, `phi1_before/after`, `gamma2_before/after`, `rejection_reason`, `authority_effect: "None"`).
- **`[OPEN_RESIDUAL]`:** `next_prompt` (`driver.rs:217,224`) currently casts `state.current_phi1 as f64` and `state.current_gamma2 as f64` into `ObstructionHintV1.magnitude`; align with Section 2.2 by carrying exact integer/rational magnitude values.

### 4.3 Whole-Corpus Self-Digestion (`self_digestion.py`) `[EXISTING_OBSERVED]`

- `omega_engine_woland/use_cases/self_digestion.py:22-250` mines finished run bundles (`summary.json` under `retained_context` or `source_history`) into `oewas.typed-capability.v1` guidance lessons (`KINDS = ("rule", "anti_pattern", "helpful_pattern")`, `AuthorityEffect: None`):
  - `Detector` operates strictly over host-recorded `ObservationFact` fields (`role`, `failure_code`, `blocked`, `check_failed`, `reply_repaired`, `native_all_pass`, `finding_regex` `<= 200` chars); role-only detectors are refused (`DETECTOR_REFUSED: a role alone is not a detector`).
  - `Outcome` is closed over `("SEAT_BLOCKED", "FAILURE_CODE", "HOST_CHECK_FAILED", "REPLY_REPAIRED", "NATIVE_GATES_NOT_ALL_PASS")`, checked strictly on `run.observations[index + 1:]` (`holds_after`) so a detector never predicts itself.
  - `validate()` replays every candidate across the entire deduplicated corpus (`load_corpus`), rejecting vacuous rules (`fires_in` every run -> `VACUOUS`), any single counterexample (`COUNTEREXAMPLE`), and duplicate signatures (`DUPLICATE`), promoting to `ADMITTED` status in the lesson output only at `>= MIN_SUPPORT_RUNS` (`2` distinct runs) and terminating at `MAX_PASSES = 5` or fixed point (`admission: "Unadmitted"` / `authority_effect: "None"` — guidance only, never a gate).

### 4.4 `omega_woland_bench::learn` & LLM-Free `HostOnly` Path `[EXISTING_OBSERVED]`

In `omega_engine/crates_rs/omega_woland_bench/src/` (Exam Lane 1: disguised $\mathbb{Z}_2$ sign/gauge tasks across `math`, `physics`, `alliances`, `ledger` + Condorcet controls):

```text
  WCold / WWarm Settled Failure (grade != CorrectWitnessed, !extraction.exact)
        |
        v  learn/mine.rs::mine (host diff AnswerCarrier vs KeyLine truth; zero LLM calls)
  CandidateItem { OperandText(id, text, cue_pattern), AntiSkillSpecV2::propose(StructuralNonFit) }
        |
        v  learn/warm.rs::self_panel (PANEL_SIZE = 24 unseen Condorcet controls + SYSTEM_TEXT + ANSWER_SCHEMA_TEXT)
  ThymusGate::screen -> ThymusVerdict::Survived required
        |
        v  learn/mine.rs::reproduce_twice (host_solve [omega_homology] == host_solve_independent [GaugeBoard] == recorded)
        |
        v  learn/formulary.rs::BenchFormulary::admit_rule_a
           (ADMISSION_RULE_A_SHA256 = "e3529ca1...acb3fa64", issuer != item.producer, reproduced == true)
        |
        +---> [WWarm] select_from (<= MAX_OPERANDS=3, <= MAX_OPERAND_TOKENS=1200, <<operand id=...>>,
        |             T6 host-owned RELATION_ROLES lexical transport) + PCIV PromptNode/RepairStep
        |
        +---> [LLM-Free Loop B]
                1. ReuseIndex::from_ledger (learn/reuse.rs): O(1) SHA-256 of instance.text
                   iff ALL graded W triples were CORRECT_WITNESSED (T9a composite parts, 0 LLM calls)
                2. HostOnly (runner.rs:763-773, host_solve.rs:118): dual F2 host solvers
                   (omega_homology::GraphCohomologyF2 vs omega_symbol_game_runtime::f2::GaugeBoard)
                   compute exact Gauge / Obstructed cycle witness with calls=0, cost_microusd=0
                3. pfp_operads::loading::load / loaded (loading.rs:78-120): deterministic SHA-256
                   ledger-head seed rendering ("Rules loaded from failure ledger <16-hex-head>:")
```

- **Honest Scope Fence on T6 Transport (`[OPEN_RESIDUAL]`):** `learn/warm.rs:167-172` (`RELATION_ROLES` via `learn/transport.rs`) performs host-owned lexical substitution of disguise relation words (`same`, `flipped`), not autonomous cross-domain structural generalization by the model.

---

## 5. `five_seam_and_family_port_plan`

### 5.1 Integration of the 5 White-Box / Grey-Box Seams (`WF54`) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`

Implemented in `experiments/pfp/pfp_core/llm_mechanisms.py` and exercised in `omega_engine_pfp/workflows/wf54_offline/controls.py` (`10/10` offline positive/negative checks at `USD 0.00` live spend). Under $C^0$, all five seams are **optional bounded instruments (`AuthorityEffect: None`)** that feed into — and never replace — Layer-3 sovereign host verification:

| Seam | Primary Types & Entrypoints | Exact Bounds & Controls | Refusal / Firewall Invariant | Current Empirical & Runtime Status |
|---|---|---|---|---|
| **1. Sampling Quotient** | `SamplingConfigV1`, `SamplingSeamOutcomeV1`, `evaluate_sampling_seam` (`llm_mechanisms.py:127-308`) | Exact `Fraction` `temperature` $\in [0, 2]$, `top_p` $\in (0, 1]$, `n_samples` $\in [1, 16]$, `seed >= 0`, shared `WholeRunBudget`; $T=0$ replicates collapse via `quotient_workflows` (`effective_draws = 1`). | `certificate_first` delivers ONLY a draw certified by `HostOracleContext` (`HOST_CERTIFIED`) or returns `NO_CERTIFIED_SAMPLE`; rejects modal uncertified draws (`DELIVERED_UNCERTIFIED`) and float inputs (`ZERO_FLOAT_LAW` / `FLOAT_IN_EXACT_CHANNEL`). | `[EXISTING_OBSERVED]` Offline `controls.py:53-100` separates `certificate_first` (`1/2`) from `majority_vote` (`2/4`). |
| **2. Token-Trie Logit Masking** | `LogitGrammarControllerV1`, `verify_decode_receipt_exact`, `DecodeControlReceipt` / `DecodeControlReceiptV2` (`llm_mechanisms.py:316-450`) | Finite language `1..=1024` strings, SHA-256-pinned `token_trie`, `CARRIER_MASK`, `LOGIT_BIAS` (`type(bias) is int`, $|b| \le 1000$), `JSON_SCHEMA` / `GBNF` (`grammar_sha256` 64-hex). | Enforces **Layer-2 vs Layer-3 separation**: `wire_syntax_valid = True` (`layer2_verdict["status"] == "PASS"`) never sets `semantically_certified = True`; wrong math on-grammar still fails Layer-3 `HostOracleContext`. Refuses `CARRIER_CONSTRAINT_VIOLATED`, `LOGIT_BIAS_EXCEEDS_CEILING`, `AUTHORITY_EFFECT_NON_NONE`. | `[EXISTING_OBSERVED]` Matches Rust `decode_control.rs` invariants; `[PROPOSED_DESIGN]` route native verification through `RuntimeRequestV2`. |
| **3. Host `C006` Scratchpad + `AM-4` / `Treg`** | `HostScratchSessionV1`, `ScratchTurnRecordV1`, `detect_stationary_attractor_exact` (`llm_mechanisms.py:486-620`) | Bounded $O(|E| + b_1)$ ledger retaining `last_two_turns`, exact integer claims over $K_4$ ($b_1 = 3$), strict descent on $\Phi_1 = \sum_c |r_c|$ ($7 \to 4 \to 1 \to 0$). | Refuses mismatched potentials (`POTENTIAL_COBOUNDARY_MISMATCH`); detects exact `AM-4` `RepeatedCut` & `RepeatedSettledAssert` (matching Rust `scratch_board.rs`) with `Treg` circuit-breaker (`treg_suspended = True`, `escalate = False` when findings `> treg_firing_ceiling = 3`). | `[EXISTING_OBSERVED]` Offline $K_4$ test passes in `controls.py:157-202`. |
| **4. Attention Probing & Steering** | `OpenWeightMechanismRunnerV1`, `resolve_transformer_layers`, `evaluate_attention_intervention_gate` (`llm_mechanisms.py:789-909`) | Supports `Llama`/`Qwen` (`model.model.layers`) and `Gemma 4` (`model.language_model.layers`) in `eager` mode (`EAGER_ATTENTION_REQUIRED`), 40-hex `revision` pin (`LOCAL_MODEL_REVISION_REQUIRED`), fast tokenizer offsets, equal-L2 orthogonalized random control (`build_equal_norm_random_vector`). | Enforces EIS `TwoSignalDangerGate`: requires Signal 1 (`Fraction` `distractor_mass > danger_tau`) AND allowlisted `HOST_OBSERVERS` Signal 2 (`host.public_smoke` + `host_refusal_on_unmasked = True`). `host_observer_id = "attention_probe"` refuses with **`TWO_SIGNAL_COLLAPSE`**. | `[OPEN_RESIDUAL]` Offline gate + micro-model tests pass; pinned local `google/gemma-4-9b-it` eager campaign unexecuted. |
| **5. Receipt-to-LoRA DPO** | `ReceiptToWeightPipelineV1`, `VerifiedReceiptTripleV1`, `LowRankWeightAdapterV1`, `WeightAdapterReceiptV1` (`llm_mechanisms.py:918-1270`) | Extracts `(w1, l1)` pairs where `w1` passed `HostOracleContext`, `ProtectedContract`, and `ThymusGate`, and `l1` failed the same host oracle on the same seed; seals SFT/DPO JSONL via `SealedCausalWitness` against equal-Frobenius-norm random adapter control. | Enforces **7 negative refusals** including `HOLDOUT_CONTAMINATION_REFUSAL` (prompt SHA-256 & task ID), `TAINTED_LINEAGE_RECEIPT_REFUSED` (`Lineage.taint`), `UNCERTIFIED_CHOSEN_PROPOSAL_REFUSED`, `CHOSEN_PROTECTED_FENCE_VIOLATION`, `CHOSEN_FAILED_ADMITTED_GUARD`, and **witness multiplicity guard** (`ALTERNATIVE_VALID_WITNESS_NOT_REJECTED` if `l1` also passes). | `[OPEN_RESIDUAL]` Verified on micro-model (`0.0` base drift, `7/7` negative refusals in `controls.py:231-291`); live Gemma-4 LoRA run pending. |

### 5.2 Port Plan for `WF19`, `WF41`, and `WF51` (`layer7.py` -> Unified Rust Host `48/48`) `[PROPOSED_DESIGN]`

#### Current Census `[EXISTING_OBSERVED]`
Direct AST inspection of `omega_engine_pfp/workflows/families/` confirms **48** total workflow families:
- **42 `HostedFamily` classes** in `layer1.py`–`layer9.py` backed by compiled Rust in `omega_engine/crates_rs/pfp_operads/src/families/{wf06..wf18,wf20..wf40,wf42..wf49}.rs`.
- **3 CLI-backed `WorkflowFamily` classes** (`learning.py` `WF55`, `candidates.py` `WF56`, `repair.py` `WF57`) invoking `pfp_operad` (`pfp_operads/src/bin/pfp_operad.rs`).
- **3 remaining pure-Python `WorkflowFamily` classes** in `omega_engine_pfp/workflows/families/layer7.py`:
  1. `WF19`: `FailureDerivedRuleTransfer` (`layer7.py:134-258`, `6` fixture cases)
  2. `WF41`: `DetectorAdequacyTwoSignal` (`layer7.py:327-448`, `6` fixture cases)
  3. `WF51`: `ExclusionHypothesisRetest` (`layer7.py:459-625`, `8` fixture cases)

#### Concrete 4-Step Rust Port & Host Unification Plan `[PROPOSED_DESIGN]`

1. **Resolve Immune Dependency Before Porting `WF19` / `WF41` (Aligning with $C^0$ Cut 2):**
   - Currently `pfp_operads/src/families/wf14.rs` depends on `pfp_operads/src/families/immune.rs` (one of the 4 duplicate immune modules flagged in `05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` Cut 2).
   - **Action:** Delegate `families/immune.rs` primitives (`screen`, `decide`, `HOST_OBSERVERS`, `FORBIDDEN_OBSERVERS`, `DANGER_KINDS`, `TWO_SIGNAL_COLLAPSE`) to canonical `omega_epistemic_immune_system` (or expose thin `pfp_operads::families::immune` adapter over `omega_epistemic_immune_system::{thymus, danger_gate, formulary}` with zero semantic divergence) *before* adding `wf19.rs` and `wf41.rs` so porting does not replicate immune debt.

2. **Implement Three Rust Family Modules in `pfp_operads/src/families/`:**
   - **`wf19.rs` (`FailureDerivedRuleTransfer`):**
     - `validate`: require non-empty `train` list and `self_panel_sha256`.
     - `walk`: verify `sealed_panel` SHA-256 (`SELF_PANEL_SEAL_BROKEN`); check disjoint `train`/`held_out` IDs (`SPLIT_OVERLAP`); run independent dual-checker parity `monic::classify == vieta_checker` (exact `Rational` monic degree = `#roots` and $p(r) = 0$ over all `[train, held_out]`, refusing `CHECKER_DISAGREEMENT` on repeated roots); run up to 2 stages (`extract`, `refine`) through `ThymusGate` + two-signal decision; check `acc_rules > acc_base` (`transfer_gain_positive`); emit `RULES_TRANSFER` predicates and optional `pfp_operads::ledger` trial/failure records (replacing Python `operad_ledger`).
   - **`wf41.rs` (`DetectorAdequacyTwoSignal`):**
     - `validate`: require non-empty exact `Rational` `roots` list.
     - `walk`: ask single calibration turn; verify `sealed_panel` SHA-256 (`SELF_PANEL_SEAL_BROKEN`); check `positive`, `negative`, `collision`, `metamorphic` pairs, complete `representatives` over `{EPITOPES, CLEAN}` (`one_representative_per_class`, `detector_equals_host_on_representatives`), zero self-panel hits, `observer_assigned_by_host` (refuse any reply key containing `"observer"` or `"danger"`), and `two_independent_signals` across every firing input; emit `DETECTOR_ADMITTED`.
   - **`wf51.rs` (`ExclusionHypothesisRetest`):**
     - `validate`: validate non-empty integer `coefficients`, disjoint `[lo, hi]` `branches` with total width `<= MAX_WIDTH (4096)`, `retest_budget >= 0`, `dead_floor >= 0`, `min_families >= 1`, `bool` `retest`.
     - `walk`: stage `exclude` parses `exclusions` (`ExclusionHypothesisV1`, `EXCLUSION_WITHOUT_FALSIFIER` if empty `falsifier`, `ExclusionVoteV1` collapsing seats of one `model_family` into one vote -> `FRONTIER` / `UNCORROBORATED` / `PROBABLY_DEAD`); optionally adapts `cemetery_headstones`; checks every falsifier point lies inside its `[lo, hi]` branch (`FALSIFIER_OUTSIDE_BRANCH`); plans frontier -> uncorroborated -> `<= dead_floor` cheapest-first under `budget` (`retest ? retest_budget : 0`); evaluates exact Horner polynomial `_poly(coefficients, x) == 0`; stage `solve` checks returned `root` is inside `open` branches (`ANSWER_IN_CLOSED_BRANCH`) and `_poly == 0` (`ROOT_CERTIFIED`), OR on `root: null` scans every integer in `open` branches (`MISSED_ROOT_IN_OPEN_BRANCH` vs `TYPED_REFUSAL` `NO_ROOT_IN_OPEN_BRANCHES`).

3. **Register in `pfp_operads/src/families.rs` & Embed Inside `omega_symbol_game` `RUNTIME_ACTIONS` (`RuntimeRequestV2`):**
   - Add `pub mod wf19; pub mod wf41; pub mod wf51;` and insert `&wf19::FAMILY`, `&wf41::FAMILY`, `&wf51::FAMILY` in `FAMILIES` in workflow order (`42 + 3 = 45` `HostedFamily` entries in `families.rs`, plus `WF55`–`WF57` CLI commands = **`48/48` Rust-hosted families**).
   - Expose `pfp_operad family {list, next, judge}` operations as typed `RuntimeRequestV2` actions in `omega_symbol_game/src/invoke.rs` (`RUNTIME_ACTIONS`) with build-generated JSON Schemas (`omega_symbol_game/build.rs`), retiring `woland_support` multiplexing per $C^0$ Cut 1.

4. **Flip `layer7.py` Classes to Thin `HostedFamily` Subclasses & Verify Parity:**
   - Replace `FailureDerivedRuleTransfer(WorkflowFamily)`, `DetectorAdequacyTwoSignal(WorkflowFamily)`, and `ExclusionHypothesisRetest(WorkflowFamily)` in `layer7.py` with `HostedFamily` subclasses retaining their exact `fixtures()` (`6 + 6 + 8 = 20` fixture assertions) so Python executes zero local judgment logic.
   - Verify via `pfp_operad family list` (`45` hosted + `3` CLI = `48` total), `pfp_operad family check-all`, and `pytest` across all `20` `layer7.py` fixture cases for `WF19`, `WF41`, and `WF51` (`HOST_CERTIFIED`, `TYPED_REFUSAL`, and `REFUSED` byte-for-byte parity).

---

## 6. Falsifiable Verification Gates & Relative Link Table (`[PROPOSED_DESIGN]`)

| Gate ID | Target Invariant | Executable Command / Assertion | Falsifier (What Turns It Red) |
|---|---|---|---|
| **G-P1-01** | `omega_symbol_game_runtime` Turn, Artifact, Gate & Rewriting Exactness | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_symbol_game_runtime` | Any failure in `pfp_task_turn`, `prompt_artifact`, `driver`, `pfp_gate` (`>300` golden cases), or `rewriting`, or any non-integral float accepted into `PromptArtifactV1` / `ObstructionHintV1` after float closure. |
| **G-P1-02** | Pre-Mining, Grounding, `HostOnly` Learning & `48/48` Families | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p pfp_operads -p omega_woland_bench` + `pfp_operad family list` | Missing `WF19`/`WF41`/`WF51` in `FAMILIES`, any `layer7.py` fixture mismatch against Rust `pfp_operad family judge`, or `NUMERICAL_GUIDANCE_FORBIDDEN` / `ADMISSION_RULE_A_SHA256` regression. |
| **G-P1-03** | `gate.py` Parent Verification & Python PFP Suite | `py -3.12 -m pytest omega_engine_pfp/tests/` | `CandidateEvaluationGateV1` accepting `ACCEPTED` without parent `VerificationRecord`, `CompactContextV1` exceeding `1300` chars, or `Stage10Response.authorized_by` accepting non-`None`. |
| **G-P1-04** | `WF54` Five-Seam Offline Controls & Negative Refusals | `py -3.12 -m pytest experiments/pfp/pfp_core/tests/test_llm_mechanisms.py experiments/pfp/workflows/wf54_five_seam_mechanism_showcase/tests/test_five_seam_showcase.py` | Failure of any of the `10` cases in `wf54_offline/controls.py`, failure of `TWO_SIGNAL_COLLAPSE` on `"attention_probe"`, or bypass of any of Seam 5's `7` contamination/multiplicity refusals. |

| Link Target | Resolved Path in `woland_retinue_review` |
|---|---|
| [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) | `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` |
| [`./01_MODERN_SYMBOL_GAME_PFP.md`](./01_MODERN_SYMBOL_GAME_PFP.md) | `experiments/woland/design/01_MODERN_SYMBOL_GAME_PFP.md` |
| [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) | `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` |
