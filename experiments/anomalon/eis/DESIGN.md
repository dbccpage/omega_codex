# Moscow Component Design: Epistemic Immune System (`eis` / `omega_engine_epistemic_immune_system`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This design specification has force only on its declared inspection **terms**:
- **`holds_on`:** Direct read-only inspection of:
  - `experiments/pfp/eis/`, `experiments/pfp/docs/06_EXPANSION_PLAN_EIS.md`, `experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md`, `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/pfp/pfp_core/immunity.py`, `experiments/pfp/pfp_core/immune_host.py`, `experiments/pfp/pfp_core/caller_feedback.py`, `experiments/pfp/pfp/domain/immune/`, `experiments/pfp/plans/03_eis_v0_migration_plan.md`, `experiments/pfp/plans/04_eis_v0_to_v1rc_7day_plan.md`, `experiments/pfp/plans/eis_caller_feedback_study_and_roadmap.md`, `experiments/pfp/plans/eis_pciv_overnight_report.md`, `experiments/pfp/plans/eis_pciv_review.md`, and `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md` in `c:\Users\a343o\source\repos\omega_codex_1`;
  - `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md`, `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md`, `experiments/woland/design/P0_SHARED_SPINE_LOCK.md`, `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`, and `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md`;
  - Live `code/rust/protocol/epistemic_immune_system/`, `code/rust/protocol/pfp_immune/`, `code/rust/protocol/prompt_civilization/immune/`, `code/rust/protocol/prompt_civilization/pharmacy.rs`, `code/rust/protocol/pfp_operads/families/immune.rs`, `code/rust/runtime/symbol_host_runtime/immune_fence.rs`, and `code/rust/lggr/evaluation/adequacy.rs` in `omega_codex_1`;
  - `education/anomalon/003_oeeis/` (renamed from `education/0_anomalon_repo/009_oeeis/` `[HISTORICAL_PATH_MOVED]` and earlier `education/9_omega_engine_documentation/` `[HISTORICAL_PATH_MOVED]`) and `education/anomalon/000_oepfp/lean4/ThymusScreening.lean`;
  - External Anomalon repository `C:\Users\a343o\source\repos\anomalon\` (`1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`): `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\governance\immune\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_epistemic_immune_system\`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_immune\`, and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_local_green_global_red_lggr\src\adequacy.rs`.
- **`supplies_terms`:** Component boundary definition, Three-World reconciliation (`experiments/pfp/` World A vs live `code/rust/` World B vs `C:\Users\a343o\source\repos\anomalon\` World C), real-time screening and longitudinal tolerance/FDP/support contracts, 4-engine consolidation and Wave-4 parity (`CHAL-12`), retained negative/null controls (`WF53`, `R2`–`R4`), and open human decisions `EIS-DEC-01` through `EIS-DEC-06`.
- **`Receipt`:** Every normalization, screening, consensus, or custody claim holds only on declared finite `Terms` checked by a machine-verified `Receipt` (`AuthorityEffect: None`).

---

## 1. Component Role in "Moscow"

Within the Moscow architecture, **`eis`** (`C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\`, `experiments/pfp/eis/`, and `code/rust/protocol/epistemic_immune_system/`, `code/rust/protocol/pfp_immune/`) provides the **real-time false-positive/collapse boundary and longitudinal detector lifecycle** separating diagnostic pattern detection (Signal 1) from independent host verification failures (Signal 2) and human governance authority.

Key architectural boundaries:
1. **Safety Boundary, Not Delivery Optimizer:** As demonstrated in `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md`, EIS prevents uncorroborated suppression, self-certification, and Signal-1/Signal-2 collapse under `AuthorityEffect: None` rather than substituting for host exact checkers or claiming unmeasured delivery gains.
2. **Real-Time Per-Turn vs. Longitudinal Evolution:** Real-time per-turn evaluation is stateless and read-only (`NormalizedMatcher`, `pharmacy.rs` / `anti_skill.rs`, `TwoSignalDangerGate`, `AllostericConsensusGate`), whereas longitudinal evolution (`ThymusGate`, `EPIC-OE-PHARMACY-001` external support, `TregSupervisor`, `clonal_selection.rs` / `AnergyMonitor`) operates across epochs under `AuthorityCeiling::TestOnly` (`D7`) and external human sign-off.
3. **Educational Provenance:** Canonical OEEIS curriculum and Lean 4 specifications reside at `education/anomalon/003_oeeis/` (`README.md`, `00_index.md`, `00_current_source_map.md`, `oeeis_notes.md`, `oeeis_anti_skills_and_mutation_gaps.md`, `lean4/EpistemicImmuneSystem.lean`, `levels/`) alongside `education/anomalon/000_oepfp/lean4/ThymusScreening.lean` (Lemma C `P = E` self-panel soundness), relocated from `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]`.

---

## 2. Three-World Reconciliation (`experiments/pfp/` vs `code/rust/` vs `anomalon`)

| Dimension | World A — `experiments/pfp/` (`omega_codex_1`) | World B — Live `code/rust/` (`omega_codex_1`) | World C — Sibling `C:\Users\a343o\source\repos\anomalon\` |
|---|---|---|---|
| **Dual-Origin `experiments/pfp/eis/`** | **Overlay (a) `omega_codex` `v0.0` `ATL-P006-009` slice:** `experiments/pfp/eis/README.md`, `experiments/pfp/eis/paper_claim_ledger.md`, `experiments/pfp/eis/docs/acceptance.json`, `experiments/pfp/eis/docs/source_claim_packet.json`, `experiments/pfp/eis/docs/source_crosswalk.json`, `experiments/pfp/eis/code/pfp_eis/clonal_selection.py`, `experiments/pfp/eis/code/pfp_eis/self_panel.py`, `experiments/pfp/eis/code/tests/compare_source.py`, `experiments/pfp/eis/code/tests/test_clonal_selection.py`.<br>**Overlay (b) deposited `proposal_fidelity_protocol_pfp` tree (`272` files):** `antibodies/` (`122`), `antiskills/` (`25`), `domain/` (`25`), `use_cases/` (`18`), `infrastructure/` (`14`), `receipts/` (`8`), `tests/` (`52`), `documentation/` (`2`), `entrypoints/` (`2`), `frontend/` (`2`), `controllers/` (`1`). (`experiments/pfp/eis/lean4/` `[ABSENT_ON_DISK]`; `experiments/pfp/eis/code/rust/` `[ABSENT_ON_DISK]`.) | Sovereign Rust `code/rust/protocol/epistemic_immune_system/` (`40` `.rs` files, `17` `[[test]]`, `1` `[[bin]]` `sign_capability_registry`) + `code/rust/protocol/pfp_immune/` (`2` `.rs` files, binary `pfp_immune`), superseding isolated `experiments/pfp/code/rust/core_epistemic_immune_system/`. | `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\` (`domain/`, `use_cases/`, `antibodies/`, `antiskills/`, `receipts/`, `documentation/oeeis_residual_obligations.md`, `tests/architecture/test_clean_architecture_ast_boundaries.py`) + `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_epistemic_immune_system\` + `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_immune\`. |
| **4-Engine Split & Legacy Divergence** | (1) `experiments/pfp/eis/` + `experiments/pfp/pfp_core/immunity.py` + `experiments/pfp/pfp_core/immune_host.py` + `experiments/pfp/pfp_core/caller_feedback.py`; (2) legacy `experiments/pfp/pfp/domain/immune/` (`12` files: `danger_gate.py`, `allostery.py`, `treg.py`, `turn_loop_wiring.py`, `self_panel.json`). | (1) `code/rust/protocol/epistemic_immune_system/` (sovereign) + `code/rust/protocol/pfp_immune/`; (2) `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` (`482` lines, legacy `MAX_HILL_COEFFICIENT = 1024`, Signal-2-alone `DEFENSIVE_LOCKDOWN`); (3) `code/rust/protocol/prompt_civilization/immune/` (`9` files, U16 local kernel); (4) `code/rust/protocol/pfp_operads/families/immune.rs` (`348` lines). Plus renderer `code/rust/runtime/symbol_host_runtime/immune_fence.rs`. | Same 4-engine split observed in `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md` §5.1: `omega_epistemic_immune_system`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\domain\bounded_contexts\governance\immune\danger_gate.py` + `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_epistemic_immune_system\src\pfp_turn_loop.rs` (invoked via `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\src\invoke\pfp_immune.rs` `"pfp_immune_turn_loop"`), `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_operads\src\families\immune.rs`, and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_prompt_civilization\src\immune\`. |
| **Wave-4 Parity & `adequacy.rs` Locus (`CHAL-12`)** | `experiments/pfp/tests/integration/test_eis_wave4_parity_harness.py` checks `immunity.py` parity (`HOLD_OR_REPAIR` on `decide`). | `code/rust/protocol/pfp_immune/main.rs` (lines 324–333) (`handle_decide`) emits `HOLD_OR_REPAIR` on `danger_present` alone (`!match_present && danger_present`); `adequacy.rs` resides at `code/rust/lggr/evaluation/adequacy.rs`, while `code/rust/protocol/epistemic_immune_system/host_checks.rs` has zero `f64`/`f32`. | `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_local_green_global_red_lggr\src\adequacy.rs` holds `adequacy.rs` (`omega_epk` package), never inside `omega_epistemic_immune_system/src/`. |

---

## 3. Core Technical Architecture & Grounded Interfaces

### 3.1 Value-Preserving Normalization (`NormalizedMatcher` / `charpoly_wire`)

- **Rust (`code/rust/protocol/epistemic_immune_system/normalization.rs`, mirrored in `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_epistemic_immune_system\src\normalization.rs`):**
  - `NormalizedMatcher` (`matcher_id = "normalized_charpoly"`, `SCHEMA = "pfp.charpoly-wire.normalization.v1"`) implements `AntigenMatcher` over closed JSON up to `MAX_INPUT_BYTES = 32_768`, `MAX_JSON_DEPTH = 8`, `MAX_TERMS_PER_COEFFICIENT = 125`, `MAX_TOTAL_TERMS = 625`, `MAX_RATIONAL_BITS = 64`, and `MAX_RATIONAL_CHARS = 42`.
  - Rejects UTF-8 BOM, duplicate keys, floats (`FloatOrNonFinite`), `-0`, `DUPLICATE_POWERS` before zero omission, and `NONMONIC_LEADING_COEFFICIENT` in $\lambda^4$, re-serializing compact sorted JSON and attaching explicit `not_established` disclaimers on `NormalizationReceipt`.
- **Python (`C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\domain\normalize.py`, `experiments/pfp/pfp_core/normalize.py`):** Applies strict NFC normalization (avoiding NFKC variable collisions), Trojan Source bidi/isolate control scanning (`U+202A..202E`, `U+2066..2069`), and `MANUAL_CONFUSABLES`.

### 3.2 Central Tolerance (`ThymusGate` Self-Panel Screening & Non-Vacuity)

- **Rust (`code/rust/protocol/epistemic_immune_system/thymus.rs`):**
  - `ThymusGate` enforces `MAX_SAFE_PATTERN_CHARS = 256` (`PATTERN_TOO_LONG`), non-empty pattern (`PATTERN_EMPTY`), `AntiSkillStatus::Proposed` (`SPEC_NOT_PROPOSED`), valid Rust `Regex` compilation (`InvalidPattern`), and SHA-256 `self_panel_hash` binding (`standard_baseline()` protects 10 baseline statements).
  - Any match against a normalized self sample immediately retires the detector (`ThymusVerdict::SelfReactive`, `AntiSkillStatus::Retired`); zero matches advance `Proposed -> Candidate` (`ThymusVerdict::Survived`).
- **Non-Vacuity & Diversity Floor (`experiments/pfp/eis/code/pfp_eis/self_panel.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\domain\thymus.py`, `experiments/pfp/plans/03_eis_v0_migration_plan.md`):**
  - Strips canonical `-- index NNN hash_mod_M` expansion trailers and enforces `distinct_base_contents >= min_distinct_floor` (`EMPTY_SELF_PANEL` / `INSUFFICIENT_PANEL_DIVERSITY`), preventing the historical `1,000` entries / `40` distinct texts inflation defect.
  - Core-only Lean 4 soundness of self-panel equality (`P = E`) is formalized in `education/anomalon/000_oepfp/lean4/ThymusScreening.lean` (`264` lines, alongside `CarrierOrigin.lean`), targeting selective porting into verified `fm/lean/` slices (`C-02`).

### 3.3 Matzinger 4-Conjunct `TwoSignalDangerGate` & `TWO_SIGNAL_COLLAPSE` Guard

1. **Closed `12 + 12` Detector Taxonomies:**
   - Learned EIS motifs (`code/rust/protocol/epistemic_immune_system/anti_skill.rs`): `AntiSkillSpecV2` (`id = "ab_<16-hex>"`, `status: AntiSkillStatus::{Proposed, Candidate, Admitted, Suspended, Retired}`, `authority_effect: "None"`) over `12` `anti_skill::FailureClass` variants (`SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`).
   - Innate mechanical pharmacy (`code/rust/protocol/prompt_civilization/pharmacy.rs`): `12` deterministic detectors (`Refuse`: `SelfCertification`, `FakeReceipt`, `PersonaAuthorityLeak`; `Hold`: `SchemaSemanticLaundering`, `PrivateCotDependency`; `Finding`: `ConclusionPreload`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `VersionDuplication`, `DetectRepairCoupling`), enforcing `UniqueJsonKeys` and zero repair instructions in `Finding`.
2. **Strict 4-Conjunct `TwoSignalDangerGate::evaluate` (`code/rust/protocol/epistemic_immune_system/danger_gate.rs` (lines 55–98)):**
   - Evaluates the 4-part conjunction:
     1. `spec.status == AntiSkillStatus::Admitted` (`RefusedStatus` otherwise),
     2. Signal 1 regex match (`NoMatch` or `Retired` otherwise),
     3. `Some(IndependentDangerSignal)` (`7` variants: `NonZeroDualityGap`, `FloatInExactChannel`, `InvalidSignature`, `BoundaryLeakageDetected`, `TestRegressionObserved`, `UnmechanizedProofClaim`, `AdversarialPromptInfiltration`; otherwise `HoldUncorroborated` with `"TWO_SIGNAL_CONJUNCTION_UNSATISFIED_NO_INDEPENDENT_DANGER"`),
     4. Not `Suspended` $\implies$ `DangerGateVerdict::Finding`.
   - In `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\domain\danger_gate.py:115-185` (and `experiments/pfp/eis/domain/danger_gate.py`), Signal 2 alone returns `DangerDecision.DIAGNOSTIC_ONLY` (`is_suppressed=False`) for all severities (`LOW`..`CRITICAL`); host checks enforce their own predicate refusals without triggering autonomous EIS lockdown.
3. **`assert_signals_independent` & `DangerSignalReceiptV1` (`independence.rs`, `activation.rs`):**
   - `code/rust/protocol/epistemic_immune_system/independence.rs` and `activation.rs` (`producer_kind == "HOST"`, closed `DANGER_KINDS = {MALFORMED_PAYLOAD, MANIFEST_CONTAMINATION, PROTECTED_FIELD_VIOLATION, REPLAY_FAILURE}`) emit **`TWO_SIGNAL_COLLAPSE`** if:
     - `observer_id` (casefolded) is in `{"model", "llm", "agent", "detector", "matcher", "derived_from_signal1"}` or matches `detector_id`/`spec_id`/`failure_code`,
     - `detector_predicates` / `evaluated_kinds` already contains Signal 2's `danger_type` / `signal_kind`,
     - `evidence_digest` matches `signal1_digest(matches)` or `hit_id`, or
     - `match_spans` overlap `evidence_spans` (or `match_spans` is non-empty while `evidence_spans` is empty).
   - Empty `observer_id` emits `UNWITNESSED_DANGER_SIGNAL`.

### 3.4 Exact `BigRational` Hill Allostery (`1..=16`) & 129-Bit `BigUint` `TregSupervisor` (`FDP <= 1/10`)

1. **Exact `BigRational` Hill Consensus (`code/rust/protocol/epistemic_immune_system/allostery.rs`):**
   - `HillParameters` enforces integer `coefficient in 1..=16` (`HILL_COEFFICIENT_OUT_OF_RANGE`) and `constant > 0` (`HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE`).
   - `AllostericConsensusGate` rejects floats, booleans, and `{"not_exact": ...}` (`NOT_EXACT`), enforces `MAX_EXACT_BITS = 256` (`SIGNAL_OUT_OF_RANGE`), caps sensors at `<= 4096`, rejects casefold-duplicate sensor IDs (`DUPLICATE_SENSOR`) and values above `per_sensor_cap` (`SIGNAL_ABOVE_SENSOR_CAP`), and evaluates $H(S) = S^n / (K^n + S^n) \ge t$ in exact `BigRational`.
   - `EvidenceBoundAllostery` (`allostery.rs:303-374`) checks `SensorReceiptV1` against `FORBIDDEN_SENSOR_OBSERVERS = ["MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"]` (`INVALID_SENSOR_OBSERVER`) and `candidate_artifact_sha256 == target_artifact_sha256` (`ARTIFACT_BINDING_MISMATCH`).
2. **129-Bit `BigUint` `TregSupervisor` (`code/rust/protocol/epistemic_immune_system/regulation.rs`):**
   - Policy `POLICY_ID = "omega.eis.false-discovery-proportion.v1"`, default `max_false_discovery_proportion = 1/10`, `min_samples_for_evaluation = 10`.
   - Evaluates strict inequality $\frac{\text{FP}}{\text{TP} + \text{FP}} > \frac{p}{q}$ via **129-bit `BigUint` cross-multiplication** (`FP * q > (TP + FP) * p`, avoiding `u128` overflow), transitioning `Admitted -> Suspended` only when `telemetry.anti_skill_id == spec.id` and `TP + FP >= min_samples_for_evaluation`.
   - **Explicit Telemetry Scope Caveat (`regulation.rs:5-6`):** `TregSupervisor` measures **false-discovery proportion (`FDP`)**, not population false-positive rate (`FP / (FP + TN)`), because `DetectorTelemetry` records no true-negative (`TN`) counts (`E-01`).
3. **Clonal Idle Decay & Anergy (`code/rust/protocol/epistemic_immune_system/clonal_selection.rs`):**
   - `DetectorRule` tracks exact `BigRational` `affinity_score`, linear `runs_idle < half_life_runs`, and `AnergyMonitor` (`destination_queue: "TregSupervisor"`), refusing `autonomous_decay` with `EXTERNAL_EPOCH_DECISION_REQUIRED`.

### 3.5 `EPIC-OE-PHARMACY-001` External Support & `AuthorityCeiling::TestOnly` (`D7`)

1. **`EPIC-OE-PHARMACY-001` Support & Human Gate (`code/rust/protocol/epistemic_immune_system/admission.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\domain\external_admission.py`):**
   - `AntiSkillSpecV2::propose` fixes `status = AntiSkillStatus::Proposed` and `authority_effect = "None"`.
   - `ExternalAdmissionRequest` enforces `status == "CANDIDATE"` (`SELF_ADMISSION`), all 5 bindings (`candidate_digest`, `producer_system`, `source_manifest_digest`, `positive_fixture_digest`, `negative_fixture_digest` -> `MISSING_BINDING`), and `positive_fixture_digest != negative_fixture_digest` (`FIXTURES_IDENTICAL`).
   - Independent support (`admission.rs::support`) rejects `is_propagated_reference` (`PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION`), deduplicates over 4 correlation keys `(generating_model_id, scaffold_digest, precedent_set_digest, inheritance_root)`, runs exact branch-and-bound maximum independent set over **`<= 32` nodes** (`SUPPORT_BUDGET_EXHAUSTED` above `32`), and requires **`support_count >= 3`** and **`>= 2` distinct `observation_digest`s** for `Provisional` (`review_queued: true`, `enforcement_authorized: false`).
   - `HumanAdmissionApplierV1` verifies `issuer`, `scope`, `sha256:` `receipt_sha256`, and rule-byte SHA-256 parity (`DECISION_BINDING_MISMATCH`).
2. **`AuthorityCeiling::TestOnly` (`D7`, `code/rust/protocol/epistemic_immune_system/authorization_envelope.rs`, `capability_registry.rs`):**
   - `authorization_envelope.rs` (`AUTHORIZATION_PREDICATE = "omega-authorization/v1"`) locks `TEST_ONLY_KEY_PREFIX = "test-only/"` (`EIS_AUTHZ_PRODUCTION_KEY` on non-test key IDs), `AuthorityCeiling::TestOnly`, and the verbatim caveat: *"A valid signature shows a key signed; it never shows that a human acted."* Production human signing remains open decision `DX1`.

### 3.6 4-Engine Consolidation, Wave-4 Parity (`CHAL-12`), `OBS-07`/`OBS-11` & Negative Controls

1. **Wave-4 Parity & `pfp_immune::handle_decide` (`CHAL-12`):**
   - Today, `code/rust/protocol/pfp_immune/main.rs` (lines 324–333) (`handle_decide`), `experiments/pfp/pfp_core/immunity.py`, `code/rust/protocol/pfp_operads/families/immune.rs` (line 16), and `experiments/pfp/tests/integration/test_eis_wave4_parity_harness.py` all enforce `HOLD_OR_REPAIR` on `(!match_present && danger_present)`.
   - **Coordinated Repair Requirement:** Changing `pfp_immune::handle_decide` alone to `HOST_PREDICATE_REFUSAL` / `DIAGNOSTIC_ONLY` breaks Wave-4 parity tests; Slice `EIS-2` (`experiments/pfp/docs/06_EXPANSION_PLAN_EIS.md`) must update `pfp_immune/main.rs`, `experiments/pfp/pfp_core/immunity.py`, `code/rust/protocol/pfp_operads/families/immune.rs` (prior to retiring it into `ImmuneScreenPort`), and `test_eis_wave4_parity_harness.py` atomically.
2. **Legacy `pfp_turn_loop.rs` & Clonal Drift (`OBS-07`, `OBS-11`):**
   - `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` (lines 26, 138–153) (and `experiments/pfp/pfp/domain/immune/danger_gate.py`) embeds `MAX_HILL_COEFFICIENT = 1024` (vs `1..=16` in `allostery.rs:63`) and triggers `DEFENSIVE_LOCKDOWN` on Signal 2 alone without `assert_signals_independent`. It must be quarantined behind `#[cfg(test)]` / legacy golden parity (`code/rust/protocol/epistemic_immune_system/tests/fixtures/pfp_immune_turn_loop_golden.json`).
   - `code/rust/protocol/epistemic_immune_system/clonal_selection.rs` (lines 196, 267) carries a dead `_exact: bool` parameter even though `affinity_score` is already `BigRational`, while `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\documentation\oeeis_residual_obligations.md` (and `experiments/pfp/eis/documentation/oeeis_residual_obligations.md`) still documents `affinity_score` as `f64`.
   - `code/rust/protocol/prompt_civilization/immune/` (`9` files) shadows `omega_epistemic_immune_system` with divergent local `AlertOnly` and $\Phi_1 = 0$ Treg rules.
3. **Retained Negative/Null Controls (`WF53`, `R2`–`R4`):**
   - **`WF53` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md:78-92`):** Offline `pfp_eis_pciv_regulated` matched `direct_with_public_checks` identically (`6/7` on `t1`/`t2`/`t4`, `5/6` on `t3` — **zero delivery delta**; token savings came from omitting the `~5,650`-token skill/rule stack and skipping retries on public pass).
   - **`R2`–`R4` (`experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`):** Recorded `-0.001` delta for in-prompt guidance vs `+0.268` for deterministic host enforcement.

---

## 4. Open Human Decisions (`EIS-DEC-01`..`06`) & Phase 2 Targets

| Decision ID | Question Requiring Human Ruling | Default Recommendation (`experiments/pfp/docs/06_EXPANSION_PLAN_EIS.md`) |
|---|---|---|
| **EIS-DEC-01** | Quarantine legacy `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` & `experiments/pfp/pfp/domain/immune/` Signal-2-alone `DEFENSIVE_LOCKDOWN`? | **(A)** Quarantine `pfp_turn_loop.rs` behind test-only golden replay (`OBS-11`), forbidding live invocation. |
| **EIS-DEC-02** | Consolidate the 4 immune engines onto `omega_epistemic_immune_system` + `pfp_immune`? | **(A)** Collapse `code/rust/protocol/prompt_civilization/immune/` and `code/rust/protocol/pfp_operads/families/immune.rs` onto `omega_epistemic_immune_system` / `pfp_immune` (`ImmuneScreenPort`), keeping `experiments/pfp/pfp_core/immunity.py` only as offline fallback. |
| **EIS-DEC-03** | Production key custody (`DX1`) vs `AuthorityCeiling::TestOnly` (`D7`)? | **(A)** Keep `AuthorityCeiling::TestOnly` (`"test-only/"`) fail-closed (`EIS_AUTHZ_PRODUCTION_KEY`) until human operator key policy (`DX1`) is enrolled. |
| **EIS-DEC-04** | `TregSupervisor` mutation vs non-mutating `AnergyProposal` + `TN` telemetry (`E-01`)? | **(A)** Add non-mutating `propose_anergy` (`AuthorityEffect: None`) and optional `true_negatives: Option<u64>`, labeling `FP/(TP+FP)` strictly `FDP`. |
| **EIS-DEC-05** | Remove dead `_exact: bool` and clarify `DetectorRule.affinity_score` in `clonal_selection.rs`? | **(A)** Remove `_exact: bool` (`clonal_selection.rs:196,267`), reject floats unconditionally, and update `oeeis_residual_obligations.md`. |
| **EIS-DEC-06** | Reconcile `experiments/pfp/eis/` `v0.0` (`ATL-P006-009`) with deposited `experiments/pfp/eis/`? | **(A)** Keep `experiments/pfp/eis/code/pfp_eis/` as the finite `ATL-P006-009` oracle and direct new Rust/Lean parity to `code/rust/protocol/epistemic_immune_system/` + `fm/lean/`. |

### Post-Opposition Contract Addendum: `ImmuneScreenPort` Adapter Alignment (`OPP-11`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md), EIS (`epistemic_immune_system` / `TwoSignalDangerGate`) implements the infrastructure adapter side of `ImmuneScreenPort` defined in [operads/DESIGN.md](../operads/DESIGN.md), avoiding any dependency from `pfp_operads` into EIS:
- EIS accepts `ImmuneScreenRequestV1` (`candidate_sha256`, `canonical_bytes`, `lineage_depth`, `terms_id`) and runs both Signal 1 (pattern/antibody match) and Signal 2 (corroborating danger/harm signal).
- Both signals must fire before returning `ImmuneScreenDisposition::Quarantine`; failing transport or missing quorum returns `Err(ImmuneScreenRefusalV1)` fail-closed with `AuthorityEffect: None`.

---

## 5. Claim Hygiene Summary

1. **What this supports:** A disk-verified Three-World component design across `experiments/pfp/eis/` (`ATL-P006-009` + deposited 272-file tree), `experiments/pfp/pfp_core/caller_feedback.py` / `immunity.py` / `immune_host.py`, live `code/rust/protocol/epistemic_immune_system/`, `code/rust/protocol/pfp_immune/`, `education/anomalon/003_oeeis/` + `000_oepfp/lean4/ThymusScreening.lean` (relocated from `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]`), `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md` / `P3_PCIV_AND_EIS_LIFECYCLE.md`, and `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\`, grounding `NormalizedMatcher`, `ThymusGate` (`256`-char + non-vacuity), 4-conjunct `TwoSignalDangerGate` (`TWO_SIGNAL_COLLAPSE`), `BigRational` Hill (`1..=16`), 129-bit `BigUint` `TregSupervisor` (`FDP <= 1/10`), `EPIC-OE-PHARMACY-001` (`<= 32` MIS, `>= 3` support, `>= 2` distinct observations), and `AuthorityCeiling::TestOnly` (`D7`).
2. **What it does not support:** Live or offline task-delivery gains (`WF53` measured **zero offline delivery delta** between `pfp_eis_pciv_regulated` and `direct_with_public_checks`; `R2`–`R4` measured `-0.001` in-prompt vs `+0.268` host enforcement), human operator authentication under `AuthorityCeiling::TestOnly`, population `FPR` measurement from `TN`-free `TregSupervisor` telemetry, or semantic completeness of regex detectors.
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, `code/rust/protocol/epistemic_immune_system/` and `C:\Users\a343o\source\repos\anomalon\omega_engine_epistemic_immune_system\` implement the fail-closed normalization, central-tolerance, two-signal non-collapse, exact-rational consensus, MIS support, and FDP regulation primitives under `AuthorityEffect: None`, while quarantining `pfp_turn_loop.rs` (`OBS-07`/`OBS-11`), coordinating `pfp_immune::handle_decide` Wave-4 parity (`CHAL-12`), collapsing the 4 immune engines, removing dead `_exact: bool`, and resolving `DX1` remain open engineering slices.
4. **Next test needed:** Execute `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_epistemic_immune_system -p pfp_immune` (when no competing Cargo build is active), `py -3.12 -m unittest discover -s experiments/pfp/eis/code/tests -v`, and `py -3.12 -m pytest experiments/pfp/tests/integration/test_eis_caller_feedback_loop.py experiments/pfp/tests/integration/test_eis_wave4_parity_harness.py -q`.
