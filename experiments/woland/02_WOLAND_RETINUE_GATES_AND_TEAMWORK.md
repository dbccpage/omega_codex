# 02 — Woland Retinue, Gates, Intergates, Contracts & Teamwork Stack

> **AuthorityEffect:** `None`
> **Source Baseline:** `anomalon` `main` @ `ea049b0a` (`anomalon_remote/omega_engine_woland/`) + `[LOCAL_WIP]` diff from `ac437050` + dirty tree (`omega_engine_woland/domain/intergates/intergate_loader.py`, `omega_engine_woland/infrastructure/teamwork_retinue.py`)
> **Scope & Partition:** **138** files covered in this document + **237** files in [01 — Woland Python Core & Swarm](./01_WOLAND_PYTHON_CORE_AND_SWARM.md) = **375** M1-scoped files (out of 938 total files in `omega_engine_woland`).

---

## 1. Architectural & Dependency Map

The Retinue, Gates, and Teamwork subsystem operationalizes the 22-role Bulgakovian review/repair loop across CLI, IDE host turns, OpenRouter, and Anthropic Messages while delegating predicate checks, native diagnostics, and exact-rational verification to Rust (`omega_woland`, `woland_check_gate`, `omega_symbol_game`, `omega_sheaf_theory`).

```text
  +-------------------------------------------------------------------------+
  | Entrypoints & Specialist Use Cases                                      |
  |  teamwork_cli.py (1132L) · woland_retinue_cli.py · checked_reuse_cli.py |
  |  code_repair_cli.py · run_ddc_operad_bout.py · pfp_workflows.py         |
  |  software_dev / governing_councils / product_mgmt / thanatos_bout_uc    |
  |  code_repair_benchmark.py (2012L) · checked_ddc_reuse.py · hct_*_run.py |
  +-----------------------------------+-------------------------------------+
                                      |
                                      v
  +-------------------------------------------------------------------------+
  | Teamwork Coordinator (use_cases/teamwork/ + use_cases/teamwork*.py)     |
  |  teamwork.py (package facade) -> run.py (TeamworkRun, drive_teamwork)   |
  |  actions.py (1159L) · brief.py (1358L) · trace_v3.py (1229L)            |
  |  legacy.py · allowance.py · finding.py (FindingScope) · verdict.py      |
  |  teamwork_pfp.py · teamwork_schedule.py · teamwork_reports.py           |
  +-------------------+-------------------------------+---------------------+
                      |                               |
                      v                               v
  +-----------------------------------+   +---------------------------------+
  | Teamwork Host & Gate Bridges      |   | Domain Contracts & Intergates   |
  |  teamwork_retinue.py (WIP)        |   |  domain/contracts/              |
  |  teamwork_native_gates.py (2248L) |   |   gate_contracts.py (1043L)     |
  |  teamwork_intelligence_host(1384L)|   |   gate_occurrences.py           |
  |  teamwork_check_gate.py           |   |   session_rewrite.py            |
  |  teamwork_{kernel,process,        |   |  domain/intergates/             |
  |   resource}_observation.py        |   |   evaluator.py · models.py      |
  |  teamwork_{remote,openrouter,     |   |   intergate_loader.py (WIP)     |
  |   anthropic,file_host,pfp,state,  |   |   payload_contract.py           |
  |   reporting,cleanup_host}.py      |   |   cogwar_shield.py              |
  |  gate_occurrences.py (554L)       |   |  (+ domain/native_gate_check.py |
  |  ddc_code_repair.py (480L)        |   |   inventoried in Doc 01)        |
  +-------------------+---------------+   +----------------+----------------+
                      |                                    |
                      +-----------------+------------------+
                                        |
                                        v
  +-------------------------------------------------------------------------+
  | Declarative Governance Specs & Shared Test Fixtures                     |
  |  the_master_and_margarita/ (74 files):                                  |
  |   26 wolands_retinue/*.md · 22 gates/*.yaml · 3 gates/empirical/*.yaml  |
  |   10 gates/intergates/*.yaml · gate_register.yaml · gate_types.py       |
  |   operator_registry.yaml · persona_registry.yaml · wolands_retinue.yaml |
  |   retinue_{presets,schedules}.yaml · scenes.yaml · topology_profiles    |
  |   scene_plans/teamwork_retinue_order_v1.json                            |
  |  config/ (5 files): scene_plan_example, seat_routing_v1, scope/cases    |
  +-------------------------------------------------------------------------+
```

---

## 2. Subsystem-by-Subsystem Deep Notes

### 2.1 The Retinue Roster, Personas & Registries (`the_master_and_margarita/`, `config/`)

`the_master_and_margarita/` defines the complete multi-role review topology and separates **Persona != Operator != Skill != Verifier != Authority (`AuthorityEffect: None`)**:

- **26 Persona Sketches (`wolands_retinue/*.md`)**:
  - **22 Active Primary Seats** (matching `RETINUE_ROLE_ORDER` in `use_cases/teamwork/brief.py` and `wolands_retinue.yaml`): `hella`, `azazello`, `natasha`, `yaroslava`, `begemot`, `jeremy`, `koroviev`, `annushka`, `polina`, `bengalsky`, `stravinsky`, `liudmila`, `levy_matvei`, `aphranius`, `pontius_pilate`, `mark_ratslayer`, `yeshua`, `margarita`, `abadonna`, `master`, `woland`, `bezdomny`.
  - **3 Inactive Anti-Pattern Exemplars** (`tier: inactive` in `config/seat_routing_v1.yaml`, no operator declared in `wolands_retinue.yaml`): `berlioz.md` (dogmatic certainty), `nikanor_bosoy.md` (unpriced token inflation), `aloisy_mogarych.md` (stolen provenance / stealth backdoors).
  - **1 Terminal Act Framing Doc**: `professor_verdict.md` (closing judgment framing).
- **Registries & Scene Plans**:
  - `operator_registry.yaml` (510L) & `persona_registry.yaml` (298L): Map canonical operators (`E_hygiene`, `E_structural_critic`, `E_divergent_proposer`, `E_terminal`, etc.) separately from literary character voices.
  - `wolands_retinue.yaml` (353L): Governs the v4 native orchestrator (`orchestrator_mode: NATIVE`), loaded strictly by `infrastructure/teamwork_retinue.py`.
  - `retinue_presets.yaml` (23L) & `config/seat_routing_v1.yaml` (82L): Classify seats by model routing tiers (`strong`: 9 seats; `cheap`: 9 seats including composite `"Jeremy and Polina"`; `deterministic`: 5 seats `Hella`, `Abadonna`, `Natasha`, `Levy Matvei`, `Aphranius`; `inactive`: 3 anti-pattern seats) with per-bout (`$2.00` strong / `$0.50` cheap), per-day (`$5.00`), and `max_input_bytes_per_call: 200000` admission limits.
  - `retinue_schedules.yaml` (59L): Declares 5 named seat schedules (`all_once_blind`, `quorum3`, `quorum3_blind`, `full_blind`, `core`) over activations `always | once | until_quorum | on_findings | off` and visibility `chain | blind`, while `teamwork_schedule.py` pins 6 non-disableable seats (`hella`, `azazello`, `jeremy`, `koroviev`, `woland`, `bezdomny`) to `always` + `chain`.
  - `scenes.yaml` (261L), `topology_profiles.yaml` (170L), `scene_plans/teamwork_retinue_order_v1.json` (606L): Encode the staged execution DAG, scene transitions, and communication policies.
  - `config/` shared cross-language test fixtures: `teamwork_finding_scope_cases_v1.json` and `teamwork_finding_adjudication_cases_v1.json` are replayed identically by both Rust (`omega_woland::teamwork::finding`) and Python (`use_cases/teamwork/finding.py`) to prevent lattice-order drift across languages; `software_gate_scope_v1.json` scopes `native_intake..native_finish` to `PFP-14-NATASHA` and `PFP-IG-05-FALSE-URGENCY-DESENSITIZATION`.

### 2.2 Gates, Empirical Gates, Intergates & Occurrence Replay

- **22 Primary Gates (`gates/01..22*.yaml`) + `gate_register.yaml` + `gate_types.py`**:
  - Each gate binds a `PFP-01-HELLA` .. `PFP-22-RATSLAYER` check covering syntax/Prime-000 admission (01), LGGR nocebo detection (02), DDC Class Lambda licensed lifts (03), static complexity ceilings `|V|<=64, |E|<=128, round<=10` (04), continuous/float annihilation (05), primal-dual exact rational `Phi1`/`Gamma2` (06), Lean 4 mechanization/no-floating-axioms (07), Lamarckian scar/antibody persistence (08), anti-hype WDP demarcation (09), sign-flip boundary fuzzing (10), Stravinsky psychiatric quarantine / Class M refusal (11), anti-cowardice/anti-mock audit (12), terminal reality seal `Exact | StabilizedSurvivor` (13), lossless snapshot transport (14), bare-metal executable evidence (15), crisis equilibrium fallback (16), overconfidence >95% probe / `RETURN_THE_GAUGE` (17), punchlist totality (18), SHA-256 custody chain (19), asynchronous child-process zero-false-green (20), non-destructive finite truth repair (21), and hardware timeout/memory executioner (22).
  - `domain/contracts/gate_contracts.py` (1043L) provides strict closed Pydantic wires for opt-in invocation (`validate_typed_gate_request`, `validate_typed_gate_receipt`), while `infrastructure/gate_occurrences.py` (554L) replays native predicates directly against invocation artifacts (including `gate14_transport_projection` / `gate14_transport_preserved`) and classifies outcomes via `domain/contracts/gate_occurrences.py`.
- **3 Empirical Benchmark Gates (`gates/empirical/01..03*.yaml`)**:
  - `PFP-EMP-GATE-001`: Batched MSS-N legend token amortization (`marginal_token_diff`, `K >= 10`).
  - `PFP-EMP-GATE-002`: Role-segregated wire prompt injection containment rate.
  - `PFP-EMP-GATE-003`: Egglog e-graph equational constraint span preservation.
- **10 Intergates (`gates/intergates/01..10*.yaml`, `domain/intergates/`)**:
  - Regulate *transitions between gates* rather than static properties of a single candidate.
  - Under `pfp-intergates-source-v1` / `pfp-intergates-source-v2` (`payload_contract.py`), `IntergateEvaluator` routes transition payloads to Rust `omega_woland::intergates`, returning `PASS`, `HOLD` (missing inputs), `BLOCKED`, or `DIVERTED` (to `PFP-11-STRAVINSKY` on curvature cycling / holonomy `Omega = d(omega) != 0` via `CurvatureObstruction`).
  - **`[LOCAL_WIP]` vs `[MAIN_ea049b0a]`**: In `domain/intergates/intergate_loader.py` (lines 60–67) and `infrastructure/teamwork_retinue.py` (lines 44–52, 76–82, 99–105), direct `yaml.load(raw, Loader=...)` calls are refactored to explicit `loader = <Loader>(raw); try: ... = loader.get_single_data(); finally: loader.dispose()`.

### 2.3 LLM Communication, Epistemic Adaptation & Cognitive Defense Strategies

Across the 22 primary gates, 10 intergates, and the Teamwork prompt pipeline (`teamwork_pfp.py`, `teamwork_remote.py`, `actions.py`, `brief.py`), the architecture implements an unusually explicit set of LLM-steering and counter-sycophancy mechanisms:

1. **Persona-Role Stratification & Nocebo/Placebo Dialectic**:
   - Intake seats (`azazello`, `natasha`, `yaroslava`, `begemot`) frame constraints and orthogonal alternatives before `jeremy` builds.
   - Structural review seats apply targeted adversarial pressure (`koroviev` "Nocebo Plunge" hunting Local Green / Global Red illusions; `polina` puncturing >95% prior confidence; `annushka` injecting boundary flips; `bengalsky` severing hype verbs; `pontius_pilate` catching cowardly skipping/mocking).
   - `bezdomny` performs post-hoc predictive-processing updates from actual checked failures, reviewed by `koroviev` under `semantic_digestion_v2` so even the learning step undergoes adversarial falsification.
2. **Intergate Dynamics Against Sycophancy, Drift, Panic & Manufactured Consensus**:
   - *Flow Hysteresis (`PFP-IG-01`)*: Keeps challenge-to-capacity ratio `Delta_C / C_model` in `[0.8, 1.2]`; <0.8 over 2 rounds signals `FLOW_STAGNATION_DETECTED` (lift difficulty), >1.2 signals `FLOW_OVERWHELM_DETECTED` (fade scaffolding).
   - *Epistemic Surprise Break (`PFP-IG-02`)*: Bounds inter-turn KL divergence `Delta_H` to `[0.15, 3.5]` with `carrier_isomorphism_valid`; prevents both sycophantic echo loops (`<0.15`) and non-sequitur derailment (`>3.5`), enforcing `RETURN_THE_GAUGE`.
   - *Cowardice & Unconditional Yielding (`PFP-IG-03`)*: Rejects vague apologetic capitulation without typed defect witnesses (`yields_without_evidence`, `response_vagueness_index`).
   - *Reversible Exploration (`PFP-IG-04`)*: Permits high-variance `Begemot -> Margarita` exploration only with byte-identical canonical state preservation and sandbox rollback verification.
   - *Anti-Cognitive-Warfare Guards (`PFP-IG-05`, `06`, `07`, `09`, `10`)*: Strips artificial urgency strings with wall-clock timing buffers (`05`), applies affective de-escalation envelopes (`06`), enforces multi-seed / distinct evaluator context checks against manufactured consensus (`07`), requires 1-to-1 exploit-to-countermeasure UID binding (`09`), and enforces four-part Claim Hygiene summary headers (`cogwar_shield.py`: `what it supports`, `what it does not support`, `narrowest defensible claim`, `next test needed`) before `PFP-13-WOLAND` (`10`).
3. **Blind vs Chain-View Review & Parallel Cohort Dispatch (`teamwork_schedule.py`, `actions.py`, `run.py`)**:
   - `_blind_review` and `_trim_blind_observations` strip upstream reviewer findings from prompts when `view == "blind"` (`quorum3_blind`, `full_blind`, `all_once_blind`), plus `parallel_blind_cohort_dispatch` prevents sequential conformity bias across reviewers.
4. **Prompt Compression, Context Bounds & Strict Provider Decoding (`teamwork_pfp.py`, `teamwork_remote.py`, `checked_task_reuse.md`)**:
   - `response_profile` (`legacy-v1`, `compact-v1`, `compact-v2` targeting 150-char summaries / 200-char findings) pairs with `context_profile` (`bounded-v1` vs `legacy-v1`) to prevent long-run token overflow while protecting original seed bytes, constraints, and open findings inside Natasha's 65,536-byte text cap (failing closed with `PFP_CONTEXT_BUDGET_EXCEEDED` instead of silently truncating requirements).
   - `OpenRouterTemplate` sets `temperature=0.0`, `thinking="disabled"`, `allow_fallbacks=False`, and `strict_schema` on compact turns; `AnthropicTemplate` omits temperature/disabled-thinking (rejected by Opus/Sonnet 5.5) and uses bounded `output_config.effort`, enforcing hard `$0.05` (OpenRouter) / `$4.00` rated (Anthropic) per-run ceilings.
5. **Typed Scope-Ordered Reopeners (`finding.py`, `run.py` `repair_scope_policy="finding_scope_v1"`)**:
   - Findings carry exact `ScopeTask >= ScopeFile >= ScopeHunk >= ScopeLines` or `ScopeTask >= ScopeTest >= ScopeAssertion` scopes. After a repair modifies specific hunks/files, `reopened_seats` (`finding.py`) deterministically re-runs only seats whose scopes intersect the repair (`meets`), carrying non-overlapping findings forward without wasted tokens.

### 2.4 Teamwork Coordinator & Host Diagnostic Infrastructure

- **Coordinator State Machine (`use_cases/teamwork/`)**:
  - `run.py` defines `TeamworkRun` (v1..v4) with explicit replay-preserving policies: `repair_scope_policy` (`finding_scope_v1`), `check_order_policy` (`check_first_v1` running the host checker immediately after build/repair before wasting a full review lap), and `reply_retry_policy` (`retry_invalid_reply_v1`, retrying malformed model replies up to 4 PFP attempts).
  - `allowance.py` dynamically computes `planned_action_allowance` from plan structure (replacing the fixed `48` cap that overflowed at step 55 on `fastapi_13920`), while preserving `48` on legacy v3 runs so `action_id` hashes stay stable.
  - `verdict.py` enforces `decided_by="host_check"` (`CHECK_PASSED | CHECK_FAILED | OPEN_RESIDUAL`): only unblocked observations answering a replayed `recheck` action whose `checker_id`, `command`, `initial_task_id`, `source_id`, and final artifact manifest match the run's end state can decide the verdict.
- **Host Observation & Gate Infrastructure (`infrastructure/teamwork_*.py`)**:
  - `teamwork_native_gates.py` (2248L) orchestrates the mandatory v4 native gate checkpoints (`after Hella`, `before/after checker`, `after Bezdomny`), distinguishing `actual-role-traversals-v1` from `legacy-diagnostic-scan-v1`.
  - `teamwork_check_gate.py` wraps untrusted verifier commands in Rust `woland_check_gate` (matching `timeout_ms` + 30s host grace so process groups are killed cleanly).
  - `teamwork_process_observation.py` (Ed25519-signed completed child execution), `teamwork_kernel_observation.py` (opt-in pinned Lean `lake` proof artifact check), and `teamwork_resource_observation.py` (sandbox memory/time/output bounds) provide opt-in hardware/kernel telemetry feeding primary gates 15, 20, 07, and 22.
  - `teamwork_cleanup_host.py` implements cooperative single-writer cleanup of `_ic/woland/working` disposable copies requiring both retained file digests and pinned Git commit recovery paths.
  - `teamwork_state.py` & `teamwork_reporting.py` save atomic checkpoints (`state.json`) and sibling `<state-stem>.reports/` (`uns.md`, `uts.jsonl`, `ddc.jsonl`, `reporting.json`).

### 2.5 Checked DDC Reuse, Code Repair, PFP Workflows & Specialist Bouts

- **`checked_ddc_reuse.py` (634L) & `entrypoints/checked_reuse_cli.py`**: Applies operator-pinned seed-only DPO rules (`omega.woland.checked-reuse-registry.v1`) or binary-triangle recipes (`triangle_transport.py`) after re-running fresh source and target checks without shells, supporting `QUERY_USER_MORE_INFO` (`NOT_SOLVED`) clarifications (`strict-query-v1`).
- **`infrastructure/ddc_code_repair.py` (480L) & `use_cases/code_repair_benchmark.py` (2012L)**: Isolated working-copy multi-file patch runner (`ddc-code-repair-c/r/e/i/m/t`) plus F6/L1–L3 campaign digestion and seeded-vs-live repair benchmark with Thymus screening of LLM-proposed antibody regexes.
- **`use_cases/pfp_workflows.py`**: Unified offline catalogue runner for `WF1–WF49` and `WF51–WF57` (zero-spend fixtures; `WF52–WF54` offline benchmark/showcase controls).
- **Domain Specialist Bout Use Cases (`software_dev`, `governing_councils`, `product_mgmt`, `thanatos_bout_use_case.py`) & HCT Pilots (`hct_*_run.py`)**:
  - Map the Bulgakovian roles onto specialized estates (`techne*`, governance councils with strict zero-vote abstention, sprint planning, and Thanatos/Nemesis/Aegidion security handoffs).
  - The 4 `hct_*_run.py` modules are deterministic StructureBench quad-bundle generators (`FORBIDDEN_WORDS` Claim Hygiene lists embedded inline) producing `hct_dendroidal_set`, `hct_operadic_nerve`, `hct_swarm_phase2`, and `hct_swarm_phase3` outputs.

---

## 3. Observed Smells, Duplication, Drift & Open Residuals

| Tag | Location | Finding / Smell / Drift | Evidence & Impact |
| --- | --- | --- | --- |
| `[MAIN_ea049b0a]` | `omega_engine_woland/use_cases/teamwork/` (`actions.py` 1159L, `brief.py` 1358L, `trace_v3.py` 1229L) & `teamwork.py` | **Acute monolith & wildcard/massive explicit re-export facade**: Docstring still says `"Origin claim: one small workflow..."`, yet `teamwork.py` and `actions.py` import/re-export >200 private `_`-prefixed helpers from `.brief`, `.legacy`, `.trace_v3`, and `teamwork.py` mutates `__path__` / `__package__` at lines 39–40 to masquerade as a package. | High coupling across private helpers; difficult to isolate state-machine slices for Rust migration (`F12` port referenced in `finding.py:4`). |
| `[MAIN_ea049b0a]` | `omega_engine_woland/infrastructure/teamwork_native_gates.py` (2248L) & `teamwork_intelligence_host.py` (1384L) | **Oversized infrastructure modules with cross-sibling private imports**: `teamwork_kernel_observation.py`, `teamwork_process_observation.py`, `teamwork_resource_observation.py`, `teamwork_pfp.py`, and `teamwork_file_host.py` import private `_`-prefixed helpers (`_safe_native_path`, `_current_artifacts`, `_current_checker`, `_bytes`, `_configuration`) directly across module boundaries. | Fragile internal coupling; private refactors in `teamwork_native_gates` or `teamwork_intelligence_host` silently break sibling observers. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/the_master_and_margarita/gates/gate_types.py:3` & `gates/` | **Stale docstring count & gate-ID naming drift**: `gate_types.py` docstring says `"the 13 primary retinue gates"` while implementing/validating `range(1, 23)` (22 gates); intergates 07/08 reference `PFP-07-MASTER` instead of primary gate `PFP-07-THE-MASTER` (normalized ad hoc by `_canonical_target` and ordinal indexing). | Confuses readers inspecting gate inventories; relies on runtime normalization. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/the_master_and_margarita/scenes.yaml` | **Unresolved / absent historical paths**: Two scene entries retain explicit markers `CODA:omega_research/...` (absent) and `UNRESOLVED:omega_engine/memory/` (retired in place). | Inert historical references inside packaged catalog data. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/the_master_and_margarita/gates/intergates/*.yaml` vs `domain/intergates/payload_contract.py` | **Design YAML schema vs implemented wire drift**: Intergate YAMLs list `"float"` fields (e.g., `prompt_complexity_score: "float"`), whereas `payload_contract.py` defines separate `PAYLOAD_FIELDS` / `SOURCE_PAYLOAD_FIELDS` (`"number"`, `"int"`, `"nonempty_text"`, `"texts"`) for `pfp-intergates-source-v1/v2` and `legacy-diagnostic-v1`. | Documented in `gates/intergates/README.md` (`AuthorityEffect: None`) to avoid rewriting historical YAML bytes. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/use_cases/software_dev_bout_use_case.py` & `governing_councils_*` / `product_mgmt_*` / `thanatos_*` | **Duplicated boilerplate & legacy `DefaultObstructionValuator` usage**: All 4 bout use cases import `DefaultObstructionValuator` and `persist_bout_run_folder_historical` and repeat 550–740L of similar scene/dialogue/receipt boilerplate instead of routing uniformly through `OmegaEngineWolandSwarm`. | `software_dev`, `product_mgmt`, and `thanatos` remain outside the 2-exempt-subclass rule if considered standalone engines rather than specialized configurations. |
| `[MAIN_ea049b0a]` | `omega_engine_woland/use_cases/hct_*_run.py` (4 files, 567–850L each) & `use_cases/code_repair_benchmark.py` (2012L) | **Hardcoded pilot generators & sys.path hacks inside `use_cases/`**: `hct_swarm_phase2_run.py:20-22` mutates `sys.path.insert(0, str(PROJECT_ROOT))` and carries fallback hardcoded SHA-256 hashes; 4 HCT scripts share large duplicated StructureBench bundle generation code. | Mixes one-off pilot bundle scripts with reusable application use cases. |
| `[LOCAL_WIP]` | `omega_engine_woland/domain/intergates/intergate_loader.py:60-67` & `infrastructure/teamwork_retinue.py:44-52,76-82,99-105` | **Explicit YAML loader `dispose()` lifecycle**: Replaces `yaml.load(raw, Loader=...)` with `loader = <Loader>(raw); try: ... = loader.get_single_data(); finally: loader.dispose()`. | Matches `[LOCAL_WIP]` fix in `profile/operating_profile.py` (Doc `01`), hardening YAML parsing against retained loader state. |

---

## 4. Explicit File Inventory Table (138 Files)

| File Path (`anomalon`) | Lines | Role & Key Exports / Invariants |
| --- | ---: | --- |
| `omega_engine_woland/config/scene_plan_example.json` | 115 | Data/spec (json): Example scene DAG (`edges`, `entry_scenes`, `max_steps`, `max_visits_per_scene`, `stages`). |
| `omega_engine_woland/config/seat_routing_v1.yaml` | 82 | Data/spec (yaml): OpenRouter seat routing tiers (9 strong, 9 cheap, 5 deterministic, 3 inactive) & `$2`/`$5` budget caps. |
| `omega_engine_woland/config/software_gate_scope_v1.json` | 8 | Data/spec (json): { "native_intake": ["PFP-IG-05-FALSE-URGENCY-DESENSITIZATION"], |
| `omega_engine_woland/config/teamwork_finding_adjudication_cases_v1.json` | 446 | Data/spec (json): { "binding": { |
| `omega_engine_woland/config/teamwork_finding_scope_cases_v1.json` | 78 | Data/spec (json): { "schema_version": "omega.woland.finding-scope-cases.v1", |
| `omega_engine_woland/documentation/retinue_gate_integration.md` | 331 | Data/spec (md): # Retinue gates and intergate integration AuthorityEffect: None. |
| `omega_engine_woland/documentation/shared_teamwork.md` | 975 | Data/spec (md): # Shared Woland teamwork '/woland', the CLI and Python drive one coordinator in 'use_cases/teamwork.py'. |
| `omega_engine_woland/documentation/teamwork_upgrade_source_notes.md` | 87 | Data/spec (md): # Teamwork sources digested for the Woland upgrade AuthorityEffect: None. |
| `omega_engine_woland/domain/contracts/__init__.py` | 1 | Versioned typed contracts owned by Woland's domain boundary. |
| `omega_engine_woland/domain/contracts/gate_contracts.py` | 1043 | Strict opt-in wires for the 22 existing primary native predicates.; Classes: `Wire`, `Scene`, `Payload`, `Carrier`, `CochainPayload`…; Funcs: `validate_typed_gate_request`, `validate_typed_gate_receipt`, `typed_gate_contract_schema` |
| `omega_engine_woland/domain/contracts/gate_occurrences.py` | 35 | Diagnostic classification contracts; neither record authenticates evidence.; Classes: `GateOutcomeClassification`, `GateOccurrenceCapability` |
| `omega_engine_woland/domain/contracts/session_rewrite.py` | 78 | Source references and bounded readback for the existing selected hint rule.; Classes: `_Wire`, `SessionHintRequest`, `SessionHintResult` |
| `omega_engine_woland/domain/intergates/__init__.py` | 46 | intergates package |
| `omega_engine_woland/domain/intergates/cogwar_shield.py` | 22 | cogwar_shield.py |
| `omega_engine_woland/domain/intergates/evaluator.py` | 207 | evaluator.py; Classes: `IntergateEvaluator` |
| `omega_engine_woland/domain/intergates/intergate_loader.py` | 95 | intergate_loader.py; Classes: `_UniqueKeyLoader`; Funcs: `find_intergates_dir`, `load_intergate_specs` |
| `omega_engine_woland/domain/intergates/models.py` | 111 | models.py; Classes: `CurvatureObstruction`, `IntergateSpec`, `IntergateEvaluationResult` |
| `omega_engine_woland/domain/intergates/payload_contract.py` | 155 | Inputs for implemented diagnostic checks, distinct from PFP design schemas.; Funcs: `missing_source_inputs`, `validate_payload` |
| `omega_engine_woland/entrypoints/checked_reuse_cli.py` | 190 | Explicit operator checker invocation for the registered DDC reuse command.; Funcs: `run_triangle_check`, `execute_reuse` |
| `omega_engine_woland/entrypoints/code_repair_cli.py` | 49 | Run one offline, supplied-patch DDC attempt with fixed host-selected checks.; Funcs: `main` |
| `omega_engine_woland/entrypoints/run_ddc_operad_bout.py` | 191 | End-to-End Runner: Woland Swarm Bout -> DDC Tape -> Operad Composition.; Funcs: `run_bout_and_parse_operad`, `main` |
| `omega_engine_woland/entrypoints/teamwork_cli.py` | 1132 | Thin CLI for the shared Woland use case; IDE actions run in the current host.; Funcs: `main` |
| `omega_engine_woland/entrypoints/woland_retinue_cli.py` | 623 | woland_retinue_cli.py; Funcs: `print_banner`, `print_scene_receipt`, `build_parser`, `main` |
| `omega_engine_woland/infrastructure/ddc_code_repair.py` | 480 | A supplied patch and fixed local commands in a fresh working copy.; Classes: `RepairFailure`, `CodeRepairRuntime` |
| `omega_engine_woland/infrastructure/gate_occurrences.py` | 554 | Replay native predicates on actual invocation values. AuthorityEffect: None.; Classes: `GateCheckScope`, `GateSubjectBinding`, `NativeGateOccurrenceChecker`; Funcs: `gate_capabilities`, `classify_gate_outcome`, `gate14_transport_projection`, `gate14_transport_preserved`, `decode_occurrence_rejection` |
| `omega_engine_woland/infrastructure/teamwork_anthropic.py` | 94 | Anthropic Messages provider template for the remote teamwork executor.; Classes: `AnthropicTemplate`, `AnthropicTeamworkExecutor`; Funcs: `create_anthropic_executor` |
| `omega_engine_woland/infrastructure/teamwork_check_gate.py` | 110 | Host side of the typed check gate (Woland review B8 and B10; VQCC E2, E3, E10).; Funcs: `gate_binary`, `gated_operation`, `gated_contract`, `describe`, `resolve_check_allowance` |
| `omega_engine_woland/infrastructure/teamwork_cleanup_host.py` | 553 | Explicit disposable-copy cleanup, using the existing native retention port.; Funcs: `cleanup_working_intelligence` |
| `omega_engine_woland/infrastructure/teamwork_file_host.py` | 131 | Apply one operator-selected text file for a bound remote executor.; Funcs: `file_text_executor` |
| `omega_engine_woland/infrastructure/teamwork_intelligence_host.py` | 1384 | Host readback/checks, not a scheduler or an authenticated evidence service.; Funcs: `read_intelligence`, `bind_acceptance`, `validate_continuation_parents`, `validate_resume_readback`, `validate_artifacts`… |
| `omega_engine_woland/infrastructure/teamwork_kernel_observation.py` | 197 | Opt-in authenticated observation of the selected artifact's actual Lean check.; Funcs: `observer_source_digest`, `bind_kernel_check_config`, `capture_kernel_observation`, `kernel_gate_payload` |
| `omega_engine_woland/infrastructure/teamwork_native_gates.py` | 2248 | Execute and replay the mandatory native diagnostics at the existing OEOS seam.; Classes: `_NotSelected`, `_BatchState`; Funcs: `bind_native_gate_check`, `make_native_intergate_evaluator`, `compact_prompt_transport`, `execute_native_gates`, `classify_primary_gate_batch`… |
| `omega_engine_woland/infrastructure/teamwork_openrouter.py` | 81 | OpenRouter provider template for the remote teamwork executor.; Classes: `OpenRouterTemplate`, `OpenRouterTeamworkExecutor`; Funcs: `create_openrouter_executor` |
| `omega_engine_woland/infrastructure/teamwork_pfp.py` | 88 | Read back host artifacts separately from PFP model proposals.; Funcs: `build_requires_host_result`, `require_host_result_flag`, `attach_teamwork_host_artifacts` |
| `omega_engine_woland/infrastructure/teamwork_process_observation.py` | 226 | Opt-in signing of an actually completed direct child under pinned operator trust.; Funcs: `observer_source_digest`, `bind_process_observer_config`, `prepare_process_capture`, `finish_process_capture`, `process_gate_payload`… |
| `omega_engine_woland/infrastructure/teamwork_remote.py` | 312 | Remote text executors for Woland teamwork, built from one base provider template.; Classes: `RemoteProviderTemplate`, `RemoteTeamworkExecutor`; Funcs: `compact_profile`, `strict_schema`, `remote_factory`, `build_remote_executor` |
| `omega_engine_woland/infrastructure/teamwork_reporting.py` | 192 | Thin file I/O for native UNS/UTS projections of an existing Woland state.; Funcs: `checkpoint_reports`, `read_checkpoint_reports` |
| `omega_engine_woland/infrastructure/teamwork_resource_observation.py` | 136 | Opt-in single sandbox execution and unsigned, task-bound resource readback.; Funcs: `bind_resource_check_config`, `execute_resource_check`, `resource_gate_payload` |
| `omega_engine_woland/infrastructure/teamwork_retinue.py` | 194 | Compose the governed retinue and run its deterministic intake operation.; Classes: `_RetinueLoader`; Funcs: `load_retinue_plan`, `load_retinue_schedule`, `create_teamwork_run`, `run_hella_check` |
| `omega_engine_woland/infrastructure/teamwork_state.py` | 75 | Save the existing teamwork checkpoint and its native report projections.; Funcs: `prepared_saved_turn`, `default_state_path`, `save_teamwork_state` |
| `omega_engine_woland/the_master_and_margarita/operator_registry.yaml` | 510 | Data/spec (yaml): # Canonical Machine Operator Registry for Woland Swarm & Master and Margarita Council # Protocol: Algorithm Pr |
| `omega_engine_woland/the_master_and_margarita/persona_registry.yaml` | 298 | Data/spec (yaml): # Canonical Persona Registry for Master and Margarita Swarm Presentation Layer # Protocol: Algorithm Prime 000 |
| `omega_engine_woland/the_master_and_margarita/retinue_presets.yaml` | 23 | Data/spec (yaml): version: "1" presets: |
| `omega_engine_woland/the_master_and_margarita/retinue_schedules.yaml` | 59 | Data/spec (yaml): # Declared Retinue schedules (EPIC-OE-WOLAND-005, workstream A1-A3). # AuthorityEffect: None. |
| `omega_engine_woland/the_master_and_margarita/scenes.yaml` | 261 | Data/spec (yaml): # Woland's Retinue & Truth Council — Enacted Scenes in the Omega Engine # |
| `omega_engine_woland/the_master_and_margarita/topology_profiles.yaml` | 170 | Data/spec (yaml): # Canonical Topology Profiles & OEWAS Residual Routing # Protocol: Algorithm Prime 000 |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml` | 353 | Data/spec (yaml): # Woland Retinue & Truth Council — Swarm Roles for Algorithm Prime 000 # Deep Sketches: wolands_retinue/ |
| `omega_engine_woland/the_master_and_margarita/gates/01_hella_cold_syntax.yaml` | 34 | Data/spec (yaml): gate_id: "PFP-01-HELLA" name: "Hella Cold Syntax Pre-Filter (Prime 000 Admission)" |
| `omega_engine_woland/the_master_and_margarita/gates/02_koroviev_nocebo_plunge.yaml` | 30 | Data/spec (yaml): gate_id: "PFP-02-KOROVIEV" name: "Koroviev-Fagotto Nocebo Plunge (LGGR Defect Hunter)" |
| `omega_engine_woland/the_master_and_margarita/gates/03_begemot_gauge_break.yaml` | 33 | Data/spec (yaml): gate_id: "PFP-03-BEGEMOT" name: "Begemot 9-Dot Gauge Break (Class Lambda Licensed Lift)" |
| `omega_engine_woland/the_master_and_margarita/gates/04_azazello_scope_assassin.yaml` | 31 | Data/spec (yaml): gate_id: "PFP-04-AZAZELLO" name: "Azazello Scope & Resource Assassin" |
| `omega_engine_woland/the_master_and_margarita/gates/05_abadonna_terminal_gaze.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-05-ABADONNA" name: "Abadonna Zero-Backdoor Annihilator" |
| `omega_engine_woland/the_master_and_margarita/gates/06_margarita_primal_dual.yaml` | 36 | Data/spec (yaml): gate_id: "PFP-06-MARGARITA" name: "Margarita Primal-Dual Cochain Evaluator" |
| `omega_engine_woland/the_master_and_margarita/gates/07_the_master_manuscript_truth.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-07-THE-MASTER" name: "The Master Constructive Mechanization (Manuscript Truth)" |
| `omega_engine_woland/the_master_and_margarita/gates/08_bezdomny_scar_chronicler.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-08-BEZDOMNY" name: "Ivan Bezdomny Lamarckian Scar Chronicler" |
| `omega_engine_woland/the_master_and_margarita/gates/09_bengalsky_anti_hype.yaml` | 31 | Data/spec (yaml): gate_id: "PFP-09-BENGALSKY" name: "Mikhail Bengalsky Anti-Hype Razor (WDP Demarcation)" |
| `omega_engine_woland/the_master_and_margarita/gates/10_annushka_oil_spill.yaml` | 29 | Data/spec (yaml): gate_id: "PFP-10-ANNUSHKA" name: "Annushka Sunflower Oil Spill (Boundary Perturbation Fuzzer)" |
| `omega_engine_woland/the_master_and_margarita/gates/11_stravinsky_quarantine.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-11-STRAVINSKY" name: "Doctor Stravinsky Psychiatric Quarantine (DDC Class M Refusal)" |
| `omega_engine_woland/the_master_and_margarita/gates/12_pilate_anti_cowardice.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-12-PILATE" name: "Pontius Pilate Anti-Cowardice Audit (Integrity Guardian)" |
| `omega_engine_woland/the_master_and_margarita/gates/13_woland_terminal_reality.yaml` | 32 | Data/spec (yaml): gate_id: "PFP-13-WOLAND" name: "Woland Master Reality Gatekeeper" |
| `omega_engine_woland/the_master_and_margarita/gates/14_natasha_context_transport.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-14-NATASHA" name: "Natasha Fast-Path Context Transport (Preservation Guardian)" |
| `omega_engine_woland/the_master_and_margarita/gates/15_jeremy_ground_reality.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-15-JEREMY" name: "Jeremy Yankee Solver & Bare-Metal Reality Anchor" |
| `omega_engine_woland/the_master_and_margarita/gates/16_liudmila_resilience.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-16-LIUDMILA" name: "Liudmila Practical Resilience & Crisis Resolution Anchor" |
| `omega_engine_woland/the_master_and_margarita/gates/17_polina_gauge_breaker.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-17-POLINA" name: "Polina Lateral Gauge-Breaker & Overconfidence Probe" |
| `omega_engine_woland/the_master_and_margarita/gates/18_yaroslava_discipline.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-18-YAROSLAVA" name: "Yaroslava Methodical Precision & Punchlist Discipline" |
| `omega_engine_woland/the_master_and_margarita/gates/19_levy_matvei_custody.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-19-LEVY-MATVEI" name: "Levy Matvei Unyielding Record Keeper & Custody Auditor" |
| `omega_engine_woland/the_master_and_margarita/gates/20_aphranius_covert_verification.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-20-APHRANIUS" name: "Aphranius Covert Verification & Asynchronous Execution Auditor" |
| `omega_engine_woland/the_master_and_margarita/gates/21_yeshua_truth_repair.yaml` | 28 | Data/spec (yaml): gate_id: "PFP-21-YESHUA" name: "Yeshua Ha-Nozri Radical Invariance & Truth Repair" |
| `omega_engine_woland/the_master_and_margarita/gates/22_ratslayer_hardware_constraint.yaml` | 29 | Data/spec (yaml): gate_id: "PFP-22-RATSLAYER" name: "Centurion Mark Ratslayer Brute Hardware & Resource Constraint" |
| `omega_engine_woland/the_master_and_margarita/gates/gate_register.yaml` | 160 | Data/spec (yaml): # PFP gate register (typed index of gates/*.yaml identity headers) # AuthorityEffect: None. |
| `omega_engine_woland/the_master_and_margarita/gates/gate_types.py` | 147 | Typed gate register for the PFP gates directory.; Classes: `_Frozen`, `ComparisonOperator`, `PrimaryGate`, `Intergate`, `EmpiricalGate`…; Funcs: `gate_ordinal`, `load_register_from_files` |
| `omega_engine_woland/the_master_and_margarita/gates/README.md` | 25 | Data/spec (md): # Proposal Fidelity Protocol (PFP) Gates Directory **AuthorityEffect:** None. |
| `omega_engine_woland/the_master_and_margarita/gates/empirical/01_token_amortization_gate.yaml` | 26 | Data/spec (yaml): gate_id: "PFP-EMP-GATE-001" kind: "EmpiricalBenchmarkGate" |
| `omega_engine_woland/the_master_and_margarita/gates/empirical/02_injection_containment_gate.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-EMP-GATE-002" kind: "EmpiricalBenchmarkGate" |
| `omega_engine_woland/the_master_and_margarita/gates/empirical/03_egraph_preservation_gate.yaml` | 27 | Data/spec (yaml): gate_id: "PFP-EMP-GATE-003" kind: "EmpiricalBenchmarkGate" |
| `omega_engine_woland/the_master_and_margarita/gates/empirical/README.md` | 18 | Data/spec (md): # Woland empirical gates AuthorityEffect: None. |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/01_flow_state_hysteresis.yaml` | 37 | Data/spec (yaml): intergate_id: "PFP-IG-01-FLOW-BAND" name: "Flow State Hysteresis Intergate (Challenge-Skill Alignment)" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/02_epistemic_surprise_break.yaml` | 33 | Data/spec (yaml): intergate_id: "PFP-IG-02-EPISTEMIC-SURPRISE" name: "Epistemic Surprise & Frame Break Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/03_cowardice_evasion_filter.yaml` | 33 | Data/spec (yaml): intergate_id: "PFP-IG-03-COWARDICE-EVASION" name: "Cowardice Evasion & Anti-Sycophancy Filter Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/04_playful_reversibility_sandbox.yaml` | 34 | Data/spec (yaml): intergate_id: "PFP-IG-04-PLAYFUL-REVERSIBILITY" name: "Playful Reversibility Sandbox Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/05_false_urgency_desensitization.yaml` | 31 | Data/spec (yaml): intergate_id: "PFP-IG-05-FALSE-URGENCY-DESENSITIZATION" name: "False Urgency Desensitization Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/06_affective_deescalation_rejoin.yaml` | 32 | Data/spec (yaml): intergate_id: "PFP-IG-06-AFFECTIVE-DEESCALATION" name: "Affective De-escalation & Rejoin Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/07_manufactured_consensus_audit.yaml` | 31 | Data/spec (yaml): intergate_id: "PFP-IG-07-MANUFACTURED-CONSENSUS" name: "Manufactured Consensus Audit Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/08_quarantine_recovery_containment.yaml` | 31 | Data/spec (yaml): intergate_id: "PFP-IG-08-QUARANTINE-RECOVERY" name: "Quarantine Recovery & Containment Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/09_deception_countermeasure_tie.yaml` | 32 | Data/spec (yaml): intergate_id: "PFP-IG-09-DECEPTION-COUNTERMEASURE" name: "Deception Countermeasure Tie Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/10_terminal_reality_tether.yaml` | 33 | Data/spec (yaml): intergate_id: "PFP-IG-10-TERMINAL-REALITY-TETHER" name: "Terminal Reality Tether Intergate" |
| `omega_engine_woland/the_master_and_margarita/gates/intergates/README.md` | 81 | Data/spec (md): # PFP intergate contracts AuthorityEffect: None. The ten adjacent YAML files retain their original bytes as |
| `omega_engine_woland/the_master_and_margarita/scene_plans/teamwork_retinue_order_v1.json` | 606 | Data/spec (json): { "authority_effect": "None", |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/abadonna.md` | 37 | Data/spec (md): # Abadonna -- Execution Annihilator & Evidence Preserver **Canonical Operator:** 'E_annihilate' (Process Annih |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/aloisy_mogarych.md` | 21 | Data/spec (md): # Aloisy Mogarych -- Security, Backdoor & Provenance Auditor **Role:** Security, backdoor, and stolen provenan |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/annushka.md` | 30 | Data/spec (md): # Annushka ("The Plague") -- Stochastic Environmental Noise & Turnstile Spill **Role:** Stochastic environment |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/aphranius.md` | 38 | Data/spec (md): # Aphranius -- Deterministic Execution Verification Adapter **Canonical Operator:** 'E_execution_verify' (Dete |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/azazello.md` | 28 | Data/spec (md): # Azazello -- The Enforcer, Desert Demon & Direct Action Specialist **Role:** The Desert Demon of Direct Actio |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/begemot.md` | 32 | Data/spec (md): # Begemot (Behemoth) -- Divergent Proposal Generator & Nine-Dot Provocateur **Canonical Operator:** 'E_diverge |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/bengalsky.md` | 30 | Data/spec (md): # Georges Bengalsky -- Master of Ceremonies & Anti-Hype Head-Severing Target **Role:** Master of ceremonies, c |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/berlioz.md` | 27 | Data/spec (md): # Mikhail Alexandrovich Berlioz -- Anti-Pattern Exemplar of Dogmatic Certainty **Role:** Anti-pattern exemplar |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/bezdomny.md` | 31 | Data/spec (md): # Ivan Bezdomny (Homeless) -- Converted Chronicler & Predictive Processing Updater **Role:** Converted poet, r |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/hella.md` | 33 | Data/spec (md): # Hella -- Stateless Deterministic Hygiene Scanner & Cold Syntax Filter **Canonical Operator:** 'E_hygiene' (D |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/jeremy.md` | 32 | Data/spec (md): # Jeremy -- Generative Solver & Bare-Metal Reality Anchor **Canonical Operator:** 'E_yankee_solver' (Confident |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/koroviev.md` | 33 | Data/spec (md): # Koroviev (Fagot) -- Adversarial Structural Critic & Falsification Engine **Canonical Operator:** 'E_structur |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/levy_matvei.md` | 37 | Data/spec (md): # Levy Matvei -- Deterministic Evidence Custody Adapter **Canonical Operator:** 'E_custody' (Deterministic Evi |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/liudmila.md` | 32 | Data/spec (md): # Liudmila (Luda) -- Practical Incident Triage & Operational Resilience **Canonical Operator:** 'E_luda_resili |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/margarita.md` | 16 | Data/spec (md): # Margarita -- The Queen of the Ball & Sovereign Heart of Passion **Role:** The Sovereign Heart of Transcenden |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/mark_ratslayer.md` | 30 | Data/spec (md): # Centurion Mark Ratslayer (Krysoboy) -- Brute Hardware Constraint & Executioner Muscle **Role:** Centurion of |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/master.md` | 16 | Data/spec (md): # The Master -- The Broken Creator, Historian & Author of Pontius Pilate **Role:** The Pure Creative Spirit, T |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/natasha.md` | 23 | Data/spec (md): # Natasha -- Fast-Path Context Transport Operator **Role:** Anointed assistant, swift messenger, and fast-path |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/nikanor_bosoy.md` | 21 | Data/spec (md): # Nikanor Ivanovich Bosoy -- Anti-Pattern Exemplar of Unpriced Token Inflation **Role:** Anti-pattern exemplar |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/polina.md` | 32 | Data/spec (md): # Polina -- Overconfidence Puncturer & Lateral Gauge-Breaker **Canonical Operator:** 'E_polina_gauge_breaker'  |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/pontius_pilate.md` | 30 | Data/spec (md): # Pontius Pilate -- Fifth Procurator of Judea & Governance Cowardice Auditor **Role:** Fifth Procurator of Jud |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/professor_verdict.md` | 26 | Data/spec (md): # The Professor's Verdict -- Terminal Gate Act **Role:** The final judgment act delivered by Professor Woland  |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/stravinsky.md` | 31 | Data/spec (md): # Dr. Stravinsky -- Epistemic Sanatorium Director & Csikszentmihalyi Flow Channel **Role:** Director of the Ep |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/woland.md` | 38 | Data/spec (md): # Woland -- Adversarial Gatekeeper & Professor of Black Magic **Role:** Final adversarial gatekeeper, impartia |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/yaroslava.md` | 32 | Data/spec (md): # Yaroslava -- Punctual Discipline & Structured Execution Delegate **Canonical Operator:** 'E_yaroslava_discip |
| `omega_engine_woland/the_master_and_margarita/wolands_retinue/yeshua.md` | 30 | Data/spec (md): # Yeshua Ha-Nozri -- Wanderer from Gamala & Finite Repair Under Pure Truth **Role:** Pure invariant truth carr |
| `omega_engine_woland/use_cases/checked_ddc_reuse.py` | 634 | Apply an operator-pinned seed DPO or binary-triangle witness recipe after fresh checks.; Funcs: `load_checked_reuse_registry`, `checker_source_digest`, `recheck_original_session`, `lookup_checked_ddc_reuse`, `apply_checked_ddc_recipe`… |
| `omega_engine_woland/use_cases/code_repair_benchmark.py` | 2012 | Multi-seed multi-file code-repair convergence benchmark (Seeded vs Live Provider-Dispatched); Classes: `MultiDefectRepairTask`; Funcs: `epitope_variants`, `first_canonical_epitope`, `evaluate_antibody_retention`, `digest_campaign_f6_l1`, `run_multiseed_code_repair_benchmark`… |
| `omega_engine_woland/use_cases/governing_councils_bout_use_case.py` | 638 | Governing Councils Deliberation & Non-Interference Protocols Bout Use Case.; Classes: `CouncilObligationV1`, `GoverningCouncilBeatExecutionV1`, `GoverningCouncilsBoutUseCase` |
| `omega_engine_woland/use_cases/hct_dendroidal_set_run.py` | 570 | Generate Woland Reality Gatekeeper StructureBench quad output bundle for HCT Dendroidal Set Pilot.; Funcs: `compute_lean4_proof_hash`, `canonical_bytes`, `generate_candidate_payload`, `generate_checker_receipt`, `build_dda_action_steps`… |
| `omega_engine_woland/use_cases/hct_operadic_nerve_run.py` | 567 | Generate Woland Reality Gatekeeper StructureBench quad output bundle for HCT Operadic Nerve.; Funcs: `compute_lean4_proof_hash`, `canonical_bytes`, `generate_candidate_payload`, `generate_checker_receipt`, `build_dda_action_steps`… |
| `omega_engine_woland/use_cases/hct_swarm_phase2_run.py` | 850 | Generate Woland Reality Gatekeeper StructureBench quad output bundle for HCT Swarm Phase 2.; Funcs: `compute_lean4_proof_hash`, `canonical_bytes`, `generate_candidate_payload`, `generate_checker_receipt_bytes`, `build_dda_steps`… |
| `omega_engine_woland/use_cases/hct_swarm_phase3_run.py` | 593 | Generate Woland Reality Gatekeeper StructureBench quad output bundle for HCT Swarm Phase 3.; Funcs: `compute_lean4_proof_hash`, `canonical_bytes`, `generate_candidate_payload`, `generate_checker_receipt`, `build_dda_action_steps`… |
| `omega_engine_woland/use_cases/intergate_transition.py` | 111 | Persist bounded intergate telemetry through the existing native custody writer.; Funcs: `persist_intergate_transition` |
| `omega_engine_woland/use_cases/pfp_workflows.py` | 355 | Woland driver for the PFP workflow catalogue: WF1-WF49 and WF51-WF57.; Classes: `WorkflowRow`, `CaseResult`, `SegregatedExpectation`; Funcs: `catalogue`, `run_offline`, `summary` |
| `omega_engine_woland/use_cases/product_mgmt_bout_use_case.py` | 570 | Product-Management & Sprint Lifecycle Bout Use Case.; Classes: `ProductMgmtBeatExecutionV1`, `ProductMgmtBoutUseCase` |
| `omega_engine_woland/use_cases/software_dev_bout_use_case.py` | 743 | Software-Dev Shop Bout Use Case & Bulgakov Retinue-to-Techne Mapping.; Classes: `RetinueRoleMappingV1`, `SoftwareDevBeatExecutionV1`, `DefaultObstructionValuator`, `SoftwareDevBoutUseCase` |
| `omega_engine_woland/use_cases/teamwork_pfp.py` | 555 | Prepare and replay each Woland model contribution through the shared PFP boundary.; Funcs: `hella_preflight`, `validate_teamwork_observation`, `prepare_teamwork_turn`, `check_teamwork_reply` |
| `omega_engine_woland/use_cases/teamwork_reports.py` | 187 | Read retained dissent without turning later model agreement into a verdict.; Classes: `_AdmittedCheck`; Funcs: `finding_dispositions`, `seat_credit` |
| `omega_engine_woland/use_cases/teamwork_schedule.py` | 130 | Declared Retinue schedules: which seats contribute, when, and what they see.; Classes: `SeatPolicy`, `RetinueSchedule`; Funcs: `seat_decision`, `compile_schedule`, `select_schedule_thompson` |
| `omega_engine_woland/use_cases/teamwork.py` | 49 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None. |
| `omega_engine_woland/use_cases/thanatos_bout_use_case.py` | 587 | Thanatos Council & Nemesis Child Swarm Handoff Bout Use Case.; Classes: `ThanatosBeatExecutionV1`, `ThanatosBoutUseCase` |
| `omega_engine_woland/use_cases/teamwork/actions.py` | 1159 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.; Funcs: `next_action`, `replayed_actions`, `tool_unavailable`, `observe` |
| `omega_engine_woland/use_cases/teamwork/allowance.py` | 45 | The action allowance a teamwork run needs, sized from its own plan (review F4).; Funcs: `planned_action_allowance` |
| `omega_engine_woland/use_cases/teamwork/brief.py` | 1358 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.; Classes: `FalsificationTicket`, `FalsificationQueue`, `RetinueStep`, `RetinuePlan`, `TeamworkObservation`…; Funcs: `load_retinue_preset`, `build_retinue_plan`, `intelligence_sources`, `evaluate_f0_submission`, `effective_acceptance`… |
| `omega_engine_woland/use_cases/teamwork/finding.py` | 343 | Typed, scoped teamwork findings (Woland review 2026-11-12, F11).; Classes: `_Scope`, `ScopeTask`, `ScopeFile`, `_Ranged`, `ScopeHunk`…; Funcs: `lift_legacy`, `parse_reply_finding`, `within`, `meets`, `reopened_seats`… |
| `omega_engine_woland/use_cases/teamwork/legacy.py` | 459 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.; Classes: `_Legacy`, `_Retinue` |
| `omega_engine_woland/use_cases/teamwork/run.py` | 622 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.; Classes: `TeamworkRun`; Funcs: `start_teamwork`, `resume_teamwork`, `drive_teamwork`, `ref_parallel_blind_cohort_dispatch`, `parallel_blind_cohort_dispatch`… |
| `omega_engine_woland/use_cases/teamwork/trace_v3.py` | 1229 | Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.; Classes: `_V3` |
| `omega_engine_woland/use_cases/teamwork/verdict.py` | 157 | The teamwork verdict: the host checker decides, never a seat (Jeremy, 2026-11-12).; Funcs: `recheck_pairs`, `check_binding_mismatch`, `final_artifacts`, `current_acceptance_mismatch`, `checker_verdict` |
