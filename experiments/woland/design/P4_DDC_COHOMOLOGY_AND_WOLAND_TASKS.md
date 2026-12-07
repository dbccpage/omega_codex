# P4 — DDC Output Pipeline, $C^0 \to C^k$ Prime Algorithms & LLM-Free Woland Solving (`PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS`  
**`generation_id`:** `0`  
**`depends_on_c0_spine`:** [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) (`PROMPT_0_SHARED_SPINE_LOCK`)  
**Target Path:** `experiments/woland/design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`  
**Cross-Checked Baseline:** [`./04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`](./04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md) & [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (§4.5)

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only)
  - `anomalon/omega_engine/crates_rs/omega_types/src/{ddc_op.rs,routing.rs}`
  - `anomalon/omega_engine/crates_rs/omega_wdp/src/ddc/{ddc_alphabet.rs,parser.rs,degree_tower.rs,episode.rs,motif.rs,move_network.rs,ddc_trace.rs,mod.rs}`
  - `anomalon/omega_engine/crates_rs/omega_wdp/src/prime_algos/{prime_candidate.rs,prime_algorithm_0_admission.rs,prime_algorithm_0.rs,licensed_lift_gate.rs,prime_algorithm_1.rs,prime_algorithm_2.rs,descent_engine.rs}`
  - `anomalon/omega_engine/crates_rs/omega_wdp/src/coda/{mod.rs,coda_gtla.rs,layer1_foc.rs,layer9_coda_gtla.rs,pipeline.rs}`
  - `anomalon/omega_engine/crates_rs/{omega_homology,omega_holonomy,omega_sheaf_theory,omega_local_green_global_red_lggr,omega_higher_category_theory,omega_solvers,omega_functional,alpha_engine}/src/`
  - `anomalon/omega_engine/crates_rs/omega_certifiers/src/phi1_certifier.rs`
  - `anomalon/omega_engine/crates_rs/omega_woland/src/{specialization.rs,gluing_wal.rs,scene_plan.rs,stage/ddc_tape_evaluator.rs,stage/scheduler.rs,research_loop/}`
  - `anomalon/omega_engine/crates_rs/omega_woland_bench/src/{lib.rs,arms.rs,disguise.rs,host_solve.rs,runner.rs,learn/}`
  - `anomalon/omega_engine_woland/documentation/seat_cover_correspondence.md`
- **`supplies_terms`:** Pillar 4 specification consumed at [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) seam checks and downstream `PROMPT_5_CROSS_PILLAR_SEAM_GLUING` (`WalGluingLedger` compatibility audit).
- **`non_authority_rule`:** Every type, step, receipt, certificate, and task disposition in this specification carries `AuthorityEffect: None`. Neither `DdcTrace`, `DdcTapeParser`, `DdcTapeEvaluator`, `Prime 000–002`, `Layer9CodaGtla`, `omega_solvers`, `SwarmSpecialization`, nor `omega_woland_bench` mints release or promotion authority.
- **`Receipt` & Legacy Identifier Rule:** A result has force only on declared `Terms` verified by a machine-checked `Receipt`. Prose uses `Terms` rather than legacy `admission` terminology; existing Rust, Lean, and YAML identifiers containing `admission` or `axiom` (`admit`, `AdmissionRefusal`, `AdmittedDeclaration`, `LicensedLiftAdmission`, `BoundLiftAdmission`, `AdmittedMission`, `admit_write`, `admit_rule_a`, `ADMISSION_RULE_A_SHA256`, `EmptyAdmission`, `ALLOWED_LEAN_AXIOMS`) remain verbatim inside backticks only.

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Symbols, line spans, schemas, closed enums, refusal codes, and runtime constraints directly verified on disk in `anomalon@1ccfd859cc`.
- **`[PROPOSED_DESIGN]`**: Target integration seams unifying `DdcTapeEvaluator` / `DdcTapeParser`, wiring `PrimeDescentCoordinator` to `Prime 002`, and feeding deterministic `MoveNetwork` / `EpisodeSegmenter` outputs into Woland tasks.
- **`[OPEN_RESIDUAL]`**: Unresolved discrepancies, unproved converses, and runtime ceilings preserved explicitly without smoothing over them.
- **`[MISSING_SOURCE_SYMBOL]`**: Cited crate/file paths that are relocated or absent on disk at `anomalon@1ccfd859cc`.

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Direct source inspection of anomalon@1ccfd859cc establishes that the canonical
  8-letter DDC alphabet (DdcOp in omega_types/src/ddc_op.rs:21), Hole-7 gated
  terminalization (DdcTrace::emit_gated_terminal and OracleNeeded on import),
  no-float BigRational tape parsing (MAX_DECIMAL_EXPONENT = 4096), 3-dialect
  DDCTapeDFA with rollback/compensation logs, Gamma2 > 0 witness dominance in
  EpisodeSegmenter, futile-cycle and n-gram miners (n <= 6), GF(2) BinaryCochainSegment
  escalation (MAX_SIMPLEX_DEGREE = 62), exact homology/holonomy/sheaf/LGGR I-VI/HCT
  verifiers, Prime -1 -> 000 -> 001 -> 002 linear-permit state machine, SwarmSpecialization
  (11 PortNames, 7 ACTS), WF_RESEARCH_PFP (BudgetLedger, 11 Dispositions), and
  LLM-free HostOnly solving (omega_functional, omega_solvers, coda_gtla, alpha_engine,
  omega_woland_bench) are implemented on disk under AuthorityEffect::None, while
  retaining concrete open residuals (omega_epk package directory relocation,
  adequacy.rs never returning Adequate, phi1_certifier.rs SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY,
  seat_cover_correspondence G1-G10, scene_plan.rs max_parallel == 1, PrimeDescentCoordinator
  detached from Prime 002, and Rational64 vs BigRational evaluator split).
evidence_scope: >
  Read-only source, Cargo.toml, and markdown inspection of C:\Users\a343o\source\repos\anomalon
  at commit 1ccfd859ccfd9f074571f4a463ada4dd6c7b280e cross-checked verbatim against
  experiments/woland/design/P0_SHARED_SPINE_LOCK.md Section 3.3 and
  experiments/woland/design/04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md.
  No Cargo compilation or test execution was run inside anomalon during this design pass.
next_concrete_test: >
  In woland_retinue_review: run Claim Hygiene 14-term scan, banned Terms-substitute
  scan, and relative link check on P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md.
  In anomalon (implementation phase): run cargo test --offline -p omega_types -p omega_wdp
  -p omega_homology -p omega_holonomy -p omega_sheaf_theory -p omega_epk
  -p omega_higher_category_theory -p omega_solvers -p omega_functional -p alpha_engine
  -p omega_woland -p omega_woland_bench, plus a new cross-crate Prime 002 +
  BinaryCochainSegment degree-climb and SameCarrierExhaustion integration test.
```

### 1.1 Claim Hygiene Summary

1. **What it supports:**
   - A source-bound architectural specification of all four tasks in `PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS`: (1) DDC output emission, Hole-7 gated terminalization, exact `BigRational` hash-chain parsing, 3-dialect DFA validation and rollback archiving, witness-dominant episode segmentation, futile-cycle detection, and $n$-gram mining; (2) the $C^0 \to C^1 \to \dots \to C^k$ escalation stack (`BinaryCochainSegment`, `DetectThenRepairPacket`, `omega_homology`, `omega_holonomy`, `omega_sheaf_theory`, `omega_epk` LGGR I–VI, and `omega_higher_category_theory`); (3) binding `Prime -1 -> 000 -> 001 -> 002` linear permits and anti-cheat laws to `SwarmSpecialization` and `WF_RESEARCH_PFP`; and (4) LLM-free `HostOnly` solving, deterministic structural learning, and exact `SameCarrierExhaustion` + carrier-lift (`DdcOp::Lift` / `Λ`) halting criteria.
2. **What it does not support:**
   - Any post-edit compilation or runtime pass claim inside `anomalon@1ccfd859cc` (read-only inspection only).
   - That `adequacy.rs` certifies full detector adequacy (`Adequate` does not exist; `BSC-CERT` stays open), that `phi1_certifier.rs` replays Lean natively (`SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY`), that `WSC-11` has a general Lean proof (`G4`), or that `PrimeDescentCoordinator` already enforces `Prime 002` linear permits (`[OPEN_RESIDUAL]`).
   - Any automated authority promotion (`AuthorityEffect: None` throughout; `Stage10Response.authorized_by: Literal[None]`).
3. **Narrowest defensible claim:**
   - The inspected Rust sources at `anomalon@1ccfd859cc` implement the $C^0$ DDC alphabet, exact `BigRational` / $\mathbb{F}_2$ cochain and functional verifiers, `Prime -1`..`002` typestate permits, and `HostOnly` bench grading under `AuthorityEffect::None`, while exposing exact integration gaps and open residuals (`adequacy.rs`, `phi1_certifier.rs`, `G1`–`G10`, `max_parallel == 1`, `descent_engine.rs`, and `Rational64` vs `BigRational`) that bound the `[PROPOSED_DESIGN]` recomposition targets.
4. **Next test needed:**
   - Verify Claim Hygiene and `Terms` compliance on `P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md` in `woland_retinue_review`, then execute the offline `cargo test --offline` suite across `omega_wdp`, the cohomological/solver crates, `omega_woland`, and `omega_woland_bench` in `anomalon`, followed by the `PrimeDescentCoordinator` + `Prime 002` + `SameCarrierExhaustion` escalation test specified in Section 6.

### 1.2 Verbatim $C^0$ Shared Contract Spine Lock (`P0_SHARED_SPINE_LOCK.md` §3.3)

All types, closed enums, exact arithmetic demarcations, refusal codes, budgets, and `Terms` invariants in this Pillar 4 specification bind verbatim to [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) Section 3.3 (`frozen_c0_contract_table`):

- **`DdcOp` (8), `DdcDialect` (3), `EpisodeStatus` (4) & `BinaryCochainSegment`:** Canonical `DdcOp` single owner in `omega_types/src/ddc_op.rs:21` (`DdcOp = {ExactRepair ("E"), ResidualProjection ("R"), ContextExposure ("C"), Integration ("I"), Lift ("Λ"), Descent ("D"), Refusal ("M"), Terminalize ("T")}`); `DdcDialect = {LegacyV1, OearsV1, ExperimentalZV1}` (`ddc_tape_evaluator.rs:29`); `EpisodeStatus = {OpenObstruction, Resolved, Refused, Terminalized}` (`episode.rs:44`); `Gamma2 > 0` forbids `Resolved` and forbids `E` (remains `OpenObstruction`); `BinaryCochainSegment` checks `d_k o d_{k-1} == 0` over `GF(2)` (`degree_tower.rs:175`).
- **`SwarmSpecialization`, `PortName` (11) & `ACTS` (7):** `omega_woland/src/specialization.rs:17-102` (`WOLAND_ANCESTOR = "omega.woland.swarm.v1"`, `BASE_ID = "woland.base"`, `WOLAND_SKILL = "/woland"`, `ACTS = ["I","II","III","IV","V","VI","VII"]`; `PortName` (11): `WolandRuntime`, `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`; `BudgetDefaults { max_rounds: 1..=10, compute_budget >= 1, max_cost_microusd }`).
- **`RoutingTerminal` (7) & `PfpTerminal` (10):** `omega_types/src/routing.rs:15-100` (`RoutingTerminal`: `CheckPassed`, `RequiresLift`, `Repair`, `Refusal`, `NoRule`, `BudgetUnknown`, `Refused`; `PfpTerminal`: `Exact`, `Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `OpenObstruction`, `BlockedByEvidence`, `InfrastructureFailure`, `Refused`, `BudgetExhausted`).
- **`Disposition` (11):** `omega_woland/src/research_loop/routing.rs:18-45` (`Verified`, `VerifiedWithResiduals`, `StabilizedSurvivor`, `NeedsExternalOracle`, `RepairNextRound`, `InvalidateAndRecheck`, `InfrastructureFailure`, `BlockedByEvidence`, `Refused`, `OpenObstruction`, `BudgetExhausted`; only `RepairNextRound` & `InvalidateAndRecheck` continue rounds; 9 variants are terminal; full `Disposition` retained alongside lossy `RoutingTerminal` projection).
- **`BudgetLedger` & `Limits` (13):** `omega_woland/src/research_loop/{budget.rs, mission.rs:32-66}` (`ReservationState = {Pending, Settled, Reconciled, Released}`; `Limits` (13 fields + defaults): `max_rounds: 3`, `max_model_calls: 32`, `max_total_tokens: 120_000`, `max_cost_microusd: 0`, `max_tool_calls: 64`, `max_parallel_readers: 3`, `max_questions: 8`, `max_sources: 24`, `max_tool_attempts: 2`, `max_stalled_rounds: 2`, `max_wall_seconds: 2700`, `max_model_response_bytes: 131_072`, `max_source_bytes: 16_777_216`). Never resets across retries/repairs/releases; `max_cost_microusd == 0` disables paid dispatch (never unlimited); `release` still increments `model_calls`.
- **Exact Arithmetic vs `f64` Demarcation (`C^0`):** Residuals (`Phi1`, `Gamma2`, `Xi`), `DdcTapeParser`, `StepReceipt`, LGGR `Q * D`, `AllostericConsensusGate`, `TregSupervisor` require `BigRational`, `Rational64`, `Ratio<u64>`, `Ratio<u128>`, `BigInt`/`BigUint`, or Python `Fraction`/`int` (`bool` rejected); cochain complexes (`BinaryCochainSegment`, `BinaryLinearMap`) require `GF(2)` / exact integers `<= MAX_SIMPLEX_DEGREE = 62`. Any float/bool in exact channels refuses with `NOT_EXACT`, `INVALID_RESIDUAL_TEXT`, `FloatInExactChannel`, or `SIGNAL_OUT_OF_RANGE`.
- **Bounded Budgets & Refusal Codes (`C^0`):** `MAX_DECIMAL_EXPONENT = 4096` (`parser.rs:79`), `MAX_LGGR_CELLS = 4096` (`lggr_v.rs:40`), `MAX_SIMPLEX_DEGREE = 62` (`degree_tower.rs:7`), `MAX_EXACT_BITS = 256`, `INVALID_RESIDUAL_TEXT`, `BUDGET_ARITHMETIC_OVERFLOW`, `BUDGET_INVALID`, `REFUSE_EMPTY_HOLDS_ON` / `CLAIM_NO_TERMS` / `EmptyHoldsOnTerms`.
- **Canonical JSON & Envelope Lock (`C^0`):** Fresh receipts use Profile A (`omega-canonical-v1`) or Profile B (`rfc8785-jcs`) under `RuntimeRequestV2` / `RuntimeOutcomeV2` / `RuntimeRefusalV1` (`AuthorityEffect: None`), retiring `python_ascii_json` (`gluing_wal.rs:6`) and `woland_support` multiplexed dispatch onto typed actions while preserving read-only legacy replay.

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Prompt 4 cites omega_epk/src/adequacy.rs as a directory path; direct disk inspection shows omega_epk is the Cargo package name inside omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml, while omega_epk/src/adequacy.rs does not exist as a directory."
  - "Prompt 4 summarizes MoveNetwork FutileCycle detection as len <= 8; direct inspection of move_network.rs:178 shows dfs_find_cycles checks `path.len() > 8` before evaluating the closing edge (meaning paths of 8 internal edges plus 1 closing edge can be checked), a minor off-by-one boundary recorded explicitly."
  - "Prompt 4 cites DDCTapeDFA as supporting OearsV1 terminal M; direct inspection of ddc_tape_evaluator.rs:160,259-276 shows check_m_rule treats M as terminal in OearsV1 while validate_internal still requires tokens.last() == Some(\"T\") when require_complete == true."
  - "Prompt 4 targets full Prime -1 -> 000 -> 001 -> 002 -> Woland integration; direct inspection of descent_engine.rs:3-5 shows PrimeDescentCoordinator currently stops at DIAGNOSTIC_ONLY with laws_passed = false, requiring explicit [PROPOSED_DESIGN] wiring rather than assuming integration already exists."
should_continue: true
```

### 2.1 `[MISSING_SOURCE_SYMBOL]` & Path Relocation Findings (`anomalon@1ccfd859cc`)

| # | Prompt-Cited Path / Symbol | Disk Reality (`anomalon@1ccfd859cc`) | Honest Disposition |
|---|---|---|---|
| **1** | `omega_epk/src/adequacy.rs` | **`[MISSING_SOURCE_SYMBOL]`:** Directory `omega_engine/crates_rs/omega_epk/` does **not** exist (`Test-Path` = `False`). Instead, `omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml:3` sets `name = "omega_epk"`, and `adequacy.rs` lives at `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/adequacy.rs` (3,170 lines). | Recorded with exact disk path; no guessing. |
| **2** | `omega_types/src/ddc_op.rs:21` vs `omega_operad_canon` | `[EXISTING_OBSERVED]` (consistent with P0): `omega_types/src/ddc_op.rs:21` is the single canonical owner of `DdcOp` (`pub type DdaOp = DdcOp;` at L44); `omega_wdp::ddc::ddc_alphabet` and `omega_operad_canon` re-export it. | Bound verbatim to `omega_types::ddc_op::DdcOp`. |

### 2.2 Explicit Refusal Paths & Retained `[OPEN_RESIDUAL]`s

1. **Mandatory Refusal Path — `CochainIdentityViolation` & 6 `AntiCheatLaw`s:**
   - `BinaryCochainSegment::new` (`degree_tower.rs:181-213`) tests $d_k \circ d_{k-1} = 0$ across every basis vector of `previous`; any non-zero coordinate refuses $C^k$ segment construction with `DegreeTowerError::CochainIdentityViolation { source_basis, target_row }`.
   - `ExactCochainComplexQ::try_new` (`omega_functional/src/gamma2.rs`, invoked at `layer1_foc.rs:159-167`) enforces the rational analogue $d_1 d_0 = 0$, routing curved cases ($K = d_1 d_0 \neq 0$) out of quotient-invariant cohomology into `solve_l1_curved_constrained`.
   - `Prime 002` (`prime_algorithm_2.rs:945-992, 1474-1722`) enforces all 6 `AntiCheatLaw::SIX` variants (`NoDegreeLaundering`, `NoLiftLaundering`, `NoAnomalonEvasion`, `OldSkeletonPreservation`, `DetectorRevalidation`, `FirstUnresolvedDegreeHonesty`) plus `BoundedStopping` (`OE003-03`) and `ResidualNonIncrease`. Failing any law returns `LawRefusal::Violations` without spending budget or advancing the tape head.
2. **Mandatory Refusal Path — `WITNESS_DOMINANCE_VIOLATION` ($\Gamma_2 > 0$):**
   - In `EpisodeSegmenter::process_step` (`episode.rs:135-148`), if `after_phi1 == 0` while `after_gamma2 > 0`, the episode is forbidden from closing as `EpisodeStatus::Resolved` and remains `EpisodeStatus::OpenObstruction`.
   - In `assign_letter` (`ddc_trace.rs:94-101`), when `after.residual == 0 && (after.gamma2 > 0 || after.phi1 > 0)`, `DdcOp::ExactRepair` (`"E"`) is strictly forbidden and `DdcOp::Refusal` (`"M"`) is emitted instead.
   - In `Prime 002` (`prime_algorithm_2.rs:91-99, 1992-2031`), `Gamma2Zero::verify` rejects any non-zero rational $\Gamma_2$ with `TerminalRefusal::ClosureDefectNonZero`, and `terminalize` cannot be invoked without both `Gamma2Zero` and a linear `TerminalPermit`.
   - In `WF_RESEARCH_PFP` (`routing.rs:66-85, 168-175`), witness-dominated open obstructions (`Disposition::OpenObstruction`) take priority over `BudgetExhausted` and project to `RoutingTerminal::Refusal`.
3. **Retained `[OPEN_RESIDUAL]`s (Preserved Verbatim Without Omission):**
   - **`omega_local_green_global_red_lggr/src/adequacy.rs` (crate `omega_epk`):** `DetectorAdequacyVerdictKind` (L73-79) has `{Undeclared, StructuralInadequate, NumericalCounterevidence, NumericallySupported, NumericalUnresolved}` and **never** returns `Adequate`; exact `BSC-CERT` remains open (L5).
   - **`omega_certifiers/src/phi1_certifier.rs:60`:** `LEAN_SOURCE_BINDING_STATUS = "SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY"` — Rust certificate replay does not natively invoke Lean 4 kernel checking.
   - **`seat_cover_correspondence.md` (`G1`–`G10`) & `scene_plan.rs:142-147`:** `WSC-11` (connected-context converse) remains open in Lean 4 (`G4`, refuted for disconnected contexts by `seat_no_glue_is_not_instance_obstruction`), no formal update optimizer exists (`G5`), no DDC-operand-to-verdict map exists (`G8`), quorum (`until_quorum`) is an undefined host policy (`G10`), and `ScenePlan::check_envelope` + `DeterministicScheduler::new` (`scheduler.rs:168-174`) enforce `max_parallel == 1` (`SCENE_PLAN_PARALLEL_UNSUPPORTED` / `OEAS_SCHEDULER_CONFIGURATION_REFUSED`).
   - **`PrimeDescentCoordinator` (`descent_engine.rs:3-5, 89-93`):** Stops at `DIAGNOSTIC_ONLY` with `laws_passed: false` without `Prime 002` permits (`[PROPOSED_DESIGN]` closes this seam).
   - **Numeric & Dialect Split (`ddc_tape_evaluator.rs` vs `parser.rs` vs `move_network.rs` vs `episode.rs`):** `DdcTapeEvaluator` uses `Rational64` (`DDC_METRIC_OVERFLOW` beyond `i64`), `DdcTapeParser` uses `BigRational`, `EpisodeSegmenter` / `StateMetrics` use `u64`, `MoveNetwork` uses `i64`, and `DDCTapeDFA` `OearsV1` complete validation (`L160`) expects trailing `"T"` even though `check_m_rule` (`L274`) declares `M` terminal.

---

## 3. `ddc_output_and_tape_pipeline`

### 3.1 Canonical 8-Letter `DdcOp` & Structural Transition Typing `[EXISTING_OBSERVED]`

The single authoritative DDC operational alphabet resides in `omega_types/src/ddc_op.rs:21-100` (re-exported by `omega_wdp::ddc::ddc_alphabet` and `omega_operad_canon`, guarded against duplicate definitions by `tests/omega_wdp/test_ddc_single_alphabet.rs`):

| Canonical Letter | `DdcOp` Variant (`ddc_op.rs:21-41`) | Operational Meaning | Enforced Invariants (`ddc_trace.rs`, `ddc_alphabet.rs`, `parser.rs`, `episode.rs`) |
|---|---|---|---|
| `"E"` | `ExactRepair` | Discharge defect outright (`residual -> 0`) | `assign_letter` (`ddc_trace.rs:85-96`) requires `residual == 0 && phi1 == 0 && gamma2 == 0`; `DdcTapeParser` (`parser.rs:392-403`) records `ExactRepairIncreasedPhi1` if `E` raises `phi_1`. |
| `"R"` | `ResidualProjection` | Carry forward unremoved residual | `assign_letter` (`L102-104`) requires `residual > 0 && phi1 == before.phi1`. |
| `"C"` | `ContextExposure` | Declare/split carrier and 2-window | Emitted when `after.has_carrier && !before.has_carrier` (`L118-120`); prerequisite before measuring $(\Phi_1, \Gamma_2)$. |
| `"I"` | `Integration` | Append to local ledger | Fallback non-refused, non-descent integration step (`L105`). |
| `"Λ"` | `Lift` | Structural lift / carrier extension | Strict canonical letter `"Λ"` (`from_canonical_letter` L83); alias-tolerant `from_letter` accepts `"Λ" \| "\\Lambda" \| "Lambda" \| "Meta"` (L68); `parser.rs:240-245` also normalizes `"L"`. Requires `is_licensed_lift` (`L115-117`); lift trigger is never lift license. |
| `"D"` | `Descent` | Window refinement / re-indexing ($P_n \to P_{2n}$) | `is_descent_transition` (`L81-83`) requires `after.has_loss_ledger && (after.phi1 < before.phi1 || after.gamma2 < before.gamma2)`. |
| `"M"` | `Refusal` | Typed refusal (lawful terminal) | Emitted on explicit `after.refusal.is_some()` (`L112-114`) OR witness-dominance guard `after.residual == 0 && (after.gamma2 > 0 || after.phi1 > 0)` (`L99-101`). |
| `"T"` | `Terminalize` | Terminalization (`AuthorityEffect::None`) | Emitted when `after.is_terminal` (`L109-111`); absorbing in `DdcTapeParser` and `DDCTapeDFA`. |

Inside `omega_wdp/src/ddc/ddc_alphabet.rs`:
- **`DdcStep` & `StepOutcome` (`L172-212`):** Every `DdcStep` contains `op: DdcOp` and `outcome: StepOutcome::{Executed { log: String }, RefusedToExecute { reason: RefusalReason }}`. A logless transition is unrepresentable.
- **Closed 10-Variant `RefusalReason` (`L45-82`):** `REFUSED_INVALID_WITNESS`, `REFUSED_BUDGET_EXHAUSTED`, `REFUSED_NON_ZERO_CURL`, `REFUSED_UNLICENSED_LIFT`, `REFUSED_LIFT_TRIGGER`, `REFUSED_MISSING_LOSS_LEDGER`, `REFUSED_MISSING_RECEIPT`, `REFUSED_REQUIRES_LIFT`, `REFUSED_DETECTOR_INADEQUATE`, `REFUSED_OPEN_OBSTRUCTION`.
- **Hole-7 Gated Terminalization & Out-of-Window Import Firewall (`DdcTrace`, `L234-327`):**
  1. Calling `DdcTrace::emit(&mut self, step)` with `DdcOp::Terminalize` yields `TraceTerminal::UnverifiedTerminal` (L257-260, L306-311) — raw `emit` cannot produce `TraceTerminal::Terminalized`.
  2. Only `DdcTrace::emit_gated_terminal(&mut self, step)` sets `self.gated_terminal = true` (L264-268), producing `TraceTerminal::Terminalized` (closing Hole 7).
  3. `DdcTrace::import(&mut self, what)` (L276-279) sets `self.oracle = Some(what.into())`. In `terminal(&self)` (L298-303), `self.oracle` is checked **first**, forcing `TraceTerminal::OracleNeeded { import }` regardless of any subsequent `emit_gated_terminal(T)`.
  4. `DdcTrace::authority_effect(&self)` (L324-326) unconditionally returns `AuthorityEffect::None` (`OE010-04`).

### 3.2 Exact `BigRational` Hash-Chain Parsing, 3-Dialect DFA & Rollback Archiving `[EXISTING_OBSERVED]`

```text
  DDC Step Source (JSONL / Runtime)
     │
     ├──► DdcTapeParser (omega_wdp/src/ddc/parser.rs)
     │      ├─ SHA-256 chain: parent_sha256 == prev computed record_sha256 -> HASH_CHAIN_BROKEN
     │      ├─ Exact rational parsing (BigRational, MAX_DECIMAL_EXPONENT = 4096):
     │      │    • "p/q", integer, decimal [+-]d[.d][(e|E)[+-]d], null/"None"/"" -> Ok
     │      │    • JSON float (0.1), bool, "NaN", "inf", "1/0", exp > 4096 -> INVALID_RESIDUAL_TEXT
     │      ├─ Candidate law checks -> law_violations[]:
     │      │    • CanonicalAlphabet (letter in {E,R,C,I,Λ,D,M,T})
     │      │    • TerminalAbsorbing (no letter after T)
     │      │    • ExactRepairIncreasedPhi1 (E cannot raise phi_1)
     │      └─ DdcTapeReceipt (residual_delta = terminal_total - initial_total,
     │                         residual_effect in {exact, contractive, non_contractive, unknown},
     │                         authority_effect: "None")
     │
     └──► DDCTapeDFA & DdcTapeEvaluator (omega_woland/src/stage/ddc_tape_evaluator.rs)
            ├─ Dialects (DdcDialect):
            │    • LegacyV1:        M -> T or end-of-tape; T absorbing; complete ends in T
            │    • OearsV1:         M cannot be followed by any letter (including T); complete ends in T
            │    • ExperimentalZV1: starts with E|R; replaces M with Z; I|Z -> T strictly
            ├─ Per-step check: eval_step_verified(seq, parent_sha256) + AuthorityEffect == "None"
            │    + Rational64 extraction (DDC_METRIC_OVERFLOW on i64 overflow)
            └─ Checkpoints & recovery:
                 • checkpoint() -> rollback(idx, reason) archives RolledBackStep[] + hash-chained "rollback"
                 • record_compensation_branch(branch_id, steps) refuses duplicates (DDC_DIVERGENT_BRANCH)
                 • audit_and_reconstruct_from_jsonl verifies sequence, SHA-256 chain, and DFA
```

Key verified edge cases (`[EXISTING_OBSERVED]` & `[OPEN_RESIDUAL]`):
- **Zero-Allocation Sliding Windows (`ddc_tape_evaluator.rs:597-645`):** `sliding_window_metric`, `sliding_window_gamma2`, and `sliding_window_mean` operate over `Rational64` slices without heap allocation.
- **Dialect / Complete-Check Tension (`[OPEN_RESIDUAL]`):** `DDCTapeDFA::check_m_rule` (`ddc_tape_evaluator.rs:259-276`) rejects any letter following `M` under `OearsV1`, while `validate_internal` (`L160-165`) requires `tokens.last() == Some("T")` whenever `require_complete == true`. Under `OearsV1`, a tape ending in `M` therefore passes `validate_prefix` but fails `validate` with `DDC_DFA_INCOMPLETE_TAPE` — a concrete seam item for the unified `[PROPOSED_DESIGN]` below.

### 3.3 Witness-Dominant Episode Segmentation, Futile Cycle Detection & $N$-Gram Mining `[EXISTING_OBSERVED]`

1. **`EpisodeSegmenter` (`omega_wdp/src/ddc/episode.rs:43-158`):**
   - Opens `ObstructionEpisodeV1` (`status: EpisodeStatus::OpenObstruction`) whenever `after_phi1 > 0 || after_gamma2 > 0`.
   - Closes on `"M"` -> `EpisodeStatus::Refused`, `"T"` -> `EpisodeStatus::Terminalized`, or `after_phi1 == 0 && after_gamma2 == 0` -> `EpisodeStatus::Resolved`.
   - **Witness Dominance (`WITNESS_DOMINANCE_VIOLATION` guard, L135-148):** If `after_phi1 == 0` while `after_gamma2 > 0`, `EpisodeSegmenter` refuses resolution and retains `EpisodeStatus::OpenObstruction`.
2. **`MoveNetwork` (`omega_wdp/src/ddc/move_network.rs:15-238`):**
   - Directed graph of `MoveNode { state_id, phi1: i64, gamma2: i64 }` and `MoveEdge { from_state, to_state, action_rune, token_cost: u64, delta_phi1: i64, delta_gamma2: i64 }`.
   - `detect_futile_cycles()` executes bounded DFS (`dfs_find_cycles`, returning when `path.len() > 8` at L178; canonical rotation deduplication in `seen_cycles`) and emits `FutileCycle { is_futile: true, ... }` whenever a simple directed cycle satisfies `net_delta_phi1 == 0 && net_delta_gamma2 == 0 && total_token_cost > 0`.
   - `count_cycle_traversals(trajectory, cycle)` counts repeated traversals of a detected futile loop.
   - *Verified boundary note (`[OPEN_RESIDUAL]`):* Because `dfs_find_cycles` checks `path.len() > 8` on entry before inspecting the closing edge, a cycle with 8 intermediate edges plus the closing edge reaches 9 edges (whereas the comment at L100 specifies length up to 8); downstream `[PROPOSED_DESIGN]` tightens the guard to `path.len() >= 8` on expansion if strict edge-count $\le 8$ is required.
3. **`mine_ddc_ngrams` (`omega_wdp/src/ddc/motif.rs:14-61`):**
   - Computes exact integer counts of contiguous character $n$-grams for `1..=max_n.min(6)` over DDC words into `DdcMotifLedgerV1 { total_words, total_letters, ngrams: BTreeMap<usize, BTreeMap<String, u64>>, authority_effect: "None" }`.

### 3.4 `[PROPOSED_DESIGN]` Unified DDC Output Management Pipeline

To eliminate the `[OPEN_RESIDUAL]` split between `DdcTapeParser` (`BigRational`), `DdcTapeEvaluator` (`Rational64`), `EpisodeSegmenter` (`u64`), and `MoveNetwork` (`i64`):
1. **Canonical Producer-Consumer Pipeline:** Emit all runtime steps as `omega_types::ddc_op::DdcOp` records serialized under $C^0$ Profile A (`omega-canonical-v1`, string-encoded exact rationals, zero floats) and validated by `DdcTapeParser` (`BigRational`, `MAX_DECIMAL_EXPONENT = 4096`) as the exact ground-truth metric layer, keeping `DdcTapeEvaluator`'s `Rational64` buffers as a checked fast-path view that escalates to `BigRational` rather than dropping precision.
2. **Dialect-Aligned `DDCTapeDFA`:** Bind `DdcDialect` into `SwarmSpecialization` and allow `OearsV1` complete validation (`validate`) to accept terminal `M` (as documented in `check_m_rule`) while keeping `LegacyV1` (`M -> T | end`, `T` absorbing) and `ExperimentalZV1` (`Z -> T`) strict.
3. **Closed Post-Step Digestion:** Pipe every verified step stream deterministically through `EpisodeSegmenter` -> `MoveNetwork::detect_futile_cycles` -> `mine_ddc_ngrams` ($n \le 6$), feeding `FutileCycle` signatures back into `DdcTapeEvaluator::checkpoint`/`rollback` and `SwarmRuntime::oscillation_detector` (`AuthorityEffect: None`).

---

## 4. `cochain_escalation_and_prime_triad_binding`

### 4.1 $C^0 \to C^1 \to C^2 \to \dots \to C^k$ Mathematical & Verification Infrastructure `[EXISTING_OBSERVED]`

The multi-degree cochain, homology, holonomy, sheaf, LGGR, and higher-category stack spans seven crates/modules, all exact (zero `f64` in verdicts) and all fenced to `AuthorityEffect: None`:

| Crate / Module | Core Verified Symbols (`anomalon@1ccfd859cc`) | Exact Operations & Invariants | Verified Bounds / Open Residuals |
|---|---|---|---|
| **`omega_wdp::ddc::mod`** (2-window $C^0 \to C^1 \to C^2$) | `FiniteWindow<V>`, `FiniteWindowScan<V>`, `Boundary1<V>` / `Cochain1<V>`, `OrientedEdge<V>`, `OrientedTriangle<V>`, `LambdaAlgebraError` | Canonical edge orientation; total signed coefficient reads (write paths reject `i64::MIN` with `CapacityOverflow`); exact $\ell^1$ tension and $\Gamma_2$ face closure. | Finite 2-window only; `FiniteDiagnostic` carries unverified provenance unless bound via `QuotientIrreducibilityCertificate`. |
| **`omega_wdp::ddc::degree_tower`** ($C^{k-1} \to C^k \to C^{k+1}$ over $\mathbb{F}_2$) | `BinaryLinearMap`, `BinaryCochainSegment`, `DegreeDiagnostic`, `DegreeTrichotomy`, `DetectThenRepairPacket::verify`, `DdaOperationKind`, `simplex_boundary_segment`, `DegreeTowerError` | Enforces `d_k o d_{k-1} == 0` on every basis vector (`CochainIdentityViolation`); computes exact binary $\Phi$ (`Phi1Functional::binary`) and $\Gamma$ (`Gamma2Functional::binary`); classifies `Exact` / `StabilizedSurvivor` / `Open`; verifies minimal-Hamming repair (`repair_cost == before.phi`, `after == Exact`, `after.gamma == 0`). | `MAX_SIMPLEX_DEGREE = 62` (`L7`); exhaustive domain search capped at `MAX_EXHAUSTIVE_DOMAIN_DIM`. |
| **`omega_homology`** | `F2ChainComplex` (`f2_cohomology.rs:90`), `invariant_factors` (`smith_normal_form.rs`), `SpectralSequence`, `SpectralDegreeWitness` (`spectral_sequence.rs`), `GraphCohomologyF2` (`graph_f2.rs`) | Exact $\mathbb{F}_2$ boundary composition checks (`BoundaryNotZero`), cohomology bases, lift torsors over $Z^k$ and $H^k$; integer SNF torsion $\bigoplus \mathbb{Z}/d_i$; spectral differential degree-drop witness `(-r, r-1)`. | SNF refuses `i128` overflow (`TorsionError::OverflowCeiling`); `spectral_sequence.rs:4` is explicitly marked best-effort shell (`Not PROVED; not GlobalGreen`). |
| **`omega_holonomy`** | `DiscreteConnection`, `curvature_commutator`, `group_commutator`, `plaquette_curvature`, `verify_discrete_bianchi_identity` (`curvature.rs:14-100`) | Plaquette curvature $F_\Box = U(\partial \Box) - I_d$; Lie & group commutators; discrete Bianchi product $\prod_{f=1}^k U(\ell_f) = I_d$. | `verify_discrete_bianchi_identity` requires non-abelian loops transported to one common basepoint (`Q8` tetrahedron gives $-1$ without basepoint transport, `curvature.rs:84-88`). |
| **`omega_sheaf_theory`** | `CechCochain`, `cech_coboundary_rational`, `compute_cech_h0`, `compute_cech_h1_obstruction`, `check_h1_vanishing_on_intersections` (`cech.rs:13-225`); `FunctionCover`, `glue_on_union`, `classify_presheaf_gluing` (`finite_report_gluing.rs`) | Exact rational Čech $\delta^p: C^p \to C^{p+1}$ and $H^0$/$H^1$ on the nerve 2-skeleton (`is_cocycle`, `is_coboundary`); unique function gluing vs general presheaf fiber classification (`0` / `1` / `>1`). | `check_h1_vanishing_on_intersections` notes $H^1 = 0$ alone does not establish full Leray acyclicity (`cech.rs:202`). |
| **`omega_epk`** (`omega_local_green_global_red_lggr/src/`) | `FormalExponent`, `FormalSeries`, `GluingDefect` (`lggr_engine.rs`); `FiniteInverseTower`, `check_completion_reflection` (`lggr_iv.rs`); `check_soundness`, `verify_unsoundness_witness` (`lggr_v.rs`); `check_postprocessing_and_probing` (`lggr_vi.rs`); `adequacy.rs`; `prime_seam.rs` | LGGR I–III: symbolic $c \cdot e^{-\beta A}$ over $\mathbb{Q}$ (zero `exp`, zero floats); LGGR IV: compatible inverse threads vs original source $S$; LGGR V: exact `BigRational` Bareiss/RREF rank soundness $\operatorname{rank}(QD) = \operatorname{rank}(D)$ with witness $v \in \ker(QD) \setminus \ker(D)$; LGGR VI: $\operatorname{rank}(FQ) \le \operatorname{rank}(Q)$, $\operatorname{rank}(Q^T Q) = \operatorname{rank}(Q)$, target query vs full state recoverability. | `MAX_LGGR_CELLS = 4096` (`lggr_v.rs:40`); `[OPEN_RESIDUAL]` `adequacy.rs` never returns `Adequate`; `prime_seam.rs` quarantines v1 schemas (`REJECTED_UNSOUND`) in favor of `VerifiedContinuationContextV2`. |
| **`omega_higher_category_theory`** | `ColouredOperad`, `MultiAryOp`, `fill_inner_horn_2_1` (`operadic_nerve.rs`), `check_pentagon_coherence`, `ExchangeQuadruple`, `OperationLimits` (`reserve_exact`) | Maps coloured operad unary spines to Joyal quasi-categories with constructive inner horn $\Lambda^2_1$ filling (`d_0, d_2` -> composite `d_1`); bicategory pentagon and middle-four interchange checks under bounded allocations. | Finite bounded checks only; zero floats. |

### 4.2 Decision Criterion: Degree Escalation ($C^k \to C^{k+1}$) vs Carrier Lift ($\Lambda$) `[EXISTING_OBSERVED]`

Failing to resolve a residual at degree $k$ **never** licenses climbing to degree $k+1$ or lifting the carrier. Escalation follows the strict trichotomy in `BinaryCochainSegment::diagnose` (`degree_tower.rs:219-247`) coupled to `Prime 002` (`prime_algorithm_2.rs:1474-1921`):

```text
  BinaryCochainSegment (C^{k-1} --d_{k-1}--> C^k --d_k--> C^{k+1}, verified d_k o d_{k-1} == 0)
         │
         ▼  diagnose(residual) -> DegreeDiagnostic { degree: k, phi, gamma, classification }
         │
         ├──[1] Exact (phi == 0, gamma == 0)
         │       └─ Same-carrier exactness; no C^{k+1} climb needed.
         │          Eligible for ObligationClosure + Gamma2Zero -> Prime 002 terminalize() -> T.
         │
         ├──[2] Open (gamma > 0)
         │       └─ Closure defect live (not a cocycle). Stay at degree k!
         │          Execute ResidualUpdate (E / D) reducing gamma -> 0.
         │          Verified by DetectThenRepairPacket::verify (after == Exact, after.gamma == 0,
         │          repair_cost == before.phi); refuses with DetectionIsNotOpen / RepairIsNotResolved /
         │          RepairIsNotMinimal on violation.
         │
         └──[3] StabilizedSurvivor (phi > 0 AND gamma == 0)
                 └─ Genuine cohomology class [r] in H^k != 0.
                    Never repairable by same-carrier ResidualUpdate.
                    Requires one of two explicit, fail-closed gates:
                      │
                      ├── Gate A: Higher-Degree Escalation (C^k -> C^{k+1} via Prime 002 can_continue_n)
                      │     1. Exhibit higher-degree obligation:
                      │        ObligationWitness::exhibit(h, deg > state.degree_window, site)
                      │        [AntiCheatLaw::NoDegreeLaundering]
                      │     2. Revalidate detector at exact new degree (== claim.degree, never >=):
                      │        DetectorAdequacy::by_running(detector, claim, counterclaim, deg, site)
                      │        [AntiCheatLaw::DetectorRevalidation]
                      │     3. Keep claims above n_0 explicitly conditional:
                      │        claim.claims_above_n0_are_conditional == true
                      │        [AntiCheatLaw::FirstUnresolvedDegreeHonesty]
                      │     4. Preserve skeleton or book sound LossLedger [OldSkeletonPreservation],
                      │        satisfy ResidualDelta non-increase on same d0 [ResidualNonIncrease],
                      │        and stay within Budget [BoundedStopping].
                      │
                      └── Gate B: Carrier Lift / Representation Extension (DdcOp::Lift / Λ)
                            1. Exhaust same-carrier space by executing predicate over non-empty space:
                               SameCarrierExhaustion::by_searching(candidates, repairs, site)
                               (refuses EmptySearchSpace and SameCarrierRepairExists)
                               [AntiCheatLaw::NoLiftLaundering; trigger != license]
                            2. Clear 9-bit + checklist gate:
                               step9_licensed_lift_gate(generators, NineUpLiftBits, PaperEr003LiftCertificate)
                               -> LicensedLiftAdmission (Serialize only, no Deserialize)
                            3. Bind to exhaustion & site:
                               BoundLiftAdmission::bind(&admission, &exhaustion, site) -> StepOp::Lift(bound)
                            4. Cross carrier via Prime 001 transport() -> TransportStatus::Proposed
                               with sealed LossLedger ("oeprm.ledger.v1").
```

### 4.3 Binding Prime `-1` $\to$ `000` $\to$ `001` $\to$ `002` to Woland Tasks `[EXISTING_OBSERVED]` & `[PROPOSED_DESIGN]`

1. **Prime Triad State Machine (`omega_wdp/src/prime_algos/`):**
   - **Prime `-1` (`prime_candidate.rs:18-214`):** `CandidateProposalV1` quarantines untrusted raw bytes (`raw_payload_hash`, `enters_dda_trace: false`, `authority_effect: "None"`), logged across `PrimeStage::{PrimeMinus1, Prime000, Prime001, Prime002}` by hash-chained `PrimeTraceLogger`.
   - **Prime `000` (`prime_algorithm_0_admission.rs` & `prime_algorithm_0.rs`):** Two-phase typestate separation:
     - *Phase 1 (`admit()`):* 7-step declaration gate (carrier, $\delta$, `ZeroRel`, cochain justified + $d_1 \circ d_0 = 0$, observer declared, witnesses non-empty) executed **before** any $(\Phi_1, \Gamma_2)$ measurement. Failure returns `AdmissionRefusal` whose `to_receipt()` logs `PrimeTerminal::Refusal` with `phi1: None, gamma2: None`.
     - *Phase 2 (`run_admitted(&AdmittedDeclaration)`):* 12-step fill executing $Q^1$ projection, $(\Phi_1, \Gamma_2)$ measurement (`DefectBranch`), `step9_licensed_lift_gate` (`NineUpLiftBits` + `PaperEr003LiftCertificate`), survivor routing, `PrimeTerminal` emission, and post-terminal literature comparison, stamped with `EvidenceProvenance::{FixtureDrivenStructuralDemo, VerifierProduced}`.
   - **Prime `001` (`prime_algorithm_1.rs:49-245`):** `transport(from, to, payload, ledger, _source_was_admitted)` refuses `SameCarrier` and `UnsoundLedger` (blank keys or zero-count losses), seals `LossLedger` (`"oeprm.ledger.v1"`), and **always** returns `TransportedPacket` with `TransportStatus::Proposed` regardless of `_source_was_admitted`.
   - **Prime `002` (`prime_algorithm_2.rs:1389-2031`):**
     - `OpenControlState` (alias `ControlState`), `StepPermit`, and `TerminalPermit` are **neither `Clone` nor `Deserialize`** (blocking snapshot-rewind evasion and JSON forgery).
     - `can_continue_n` evaluates all `9` `CONTINUATION_CONJUNCTS` (`outstanding_obligation`, `higher_obligation_witness`, `next_carrier_declared`, `adapter_sound`, `detector_adequate`, `minimal_licensed_lift`, `skeleton_preserved`, `budget_available`, `gtla_continuation_refusal`), all `6` `AntiCheatLaw::SIX`, `BoundedStopping`, and `ResidualNonIncrease` (matching `d0_commitment`), returning a single-use `StepPermit` bound to `(scope, evidence.commit(), claim.commit())`.
     - `write_step` consumes `StepPermit` by value after re-running `admit_write` and `check_laws`, spends `1` unit from `Budget`, updates `seen_residuals` (`NoAnomalonEvasion`), and emits a `DdaStep` (`StepOp` has **no `Terminalize` variant**).
     - `terminalize` consumes `OpenControlState`, `TerminalPermit` (issued by `ObligationRegistry::issue_terminal_permit` only when `open_obligations.is_empty()`), and `Gamma2Zero` (verified exact `0` over `BigRational`), returning `TerminalControlState` (`TerminalState`) so post-terminal `can_continue_n` is a compile-time error.
2. **Woland Task Binding (`SwarmSpecialization`, `WF_RESEARCH_PFP`, `coda/`):**
   - **Narrowing Specialization (`omega_woland/src/specialization.rs:20-243`):** Every Woland task validates a `SwarmSpecialization` via `validate_within(&ceiling)` against `WOLAND_ANCESTOR = "omega.woland.swarm.v1"` (`BASE_ID = "woland.base"`), `/woland` skill, `authority_effect == "None"`, monotonic 7-act `stage_plan` (`ACTS = ["I".."VII"]`), subset of the 11 closed `PortName`s (`CodaEvaluation`, `LggrGluing`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, etc.), subset of `RoutingTerminal`s, and `BudgetDefaults { max_rounds: 1..=10, compute_budget >= 1, max_cost_microusd }`.
   - **Deterministic $N=1$ Arena & `WF_RESEARCH_PFP` (`scheduler.rs`, `scene_plan.rs`, `research_loop/`):** `DeterministicScheduler` (`max_parallelism == 1`) and `ScenePlan` (`max_parallel == 1`) walk `omega.oeas.scene-graph.v1` stages sequentially. In `WF_RESEARCH_PFP`, 9 `Phase`s (`Ingest`..`Receipt`) drive 8 PFP stages with Stage 5 (`Delta`) pinned to `Executor::Host`, backed by the never-reset `BudgetLedger` (`Pending -> Settled | Reconciled | Released`, 13-field `Limits`) and host-only `routing::route` over all 11 `Disposition`s.
   - **CODA 9-Layer Pipeline (`omega_wdp/src/coda/`):** `Layer1Foc` partitions flat ($K=0$, `ExactCochainComplexQ` + `solve_l1_quotient`) vs curved ($K \neq 0$, `solve_l1_curved_constrained`), and `Layer9CodaGtla::terminalize_with_payload` (`layer9_coda_gtla.rs:54-117`) emits `MasterNormalFormOutcome` with `authority_token: None`.
   - **`[PROPOSED_DESIGN]` Seam Closure (`PrimeDescentCoordinator` -> `Prime 002`):** Replace `descent_engine.rs`'s `DIAGNOSTIC_ONLY` stub (`laws_passed: false`) with an explicit `OpenControlState` session bound to `SwarmSpecialization`'s `CodaEvaluation` + `LggrGluing` ports, issuing `StepPermit` per $C^k$ transition, feeding `DdcStep` rows into `DdcTapeEvaluator` / `EpisodeSegmenter`, and permitting `T` solely through `Prime 002::terminalize` + `DdcTrace::emit_gated_terminal`.

---

## 5. `llm_free_hostonly_solving_and_woland_tasks`

### 5.1 LLM-Free Exact Solving Substrates `[EXISTING_OBSERVED]`

Five deterministic Rust subsystems solve, verify, and grade tasks with zero LLM calls (`calls: 0, cost_microusd: 0`):

1. **`omega_functional` + `omega_solvers`:**
   - `Phi1Functional::verify_exact_certificate` (`omega_functional/src/phi1.rs`) replays primal-dual $L^1$ exactness over `BigRational` into sealed `VerifiedExactPhi1`.
   - `Gamma2Functional` (`gamma2.rs`) computes exact closure defect $\Gamma_2$ over `BigRational` and $\mathbb{F}_2$.
   - `omega_solvers/src/lib.rs` exports exact deterministic solvers across algebraic/combinatorial/flow/SAT families: `solver_cohomology_simplicial_l1` (`solve_l1_quotient`, `solve_l1_curved_constrained`), `solver_lp_exact_simplex`, `solver_convex_farkas_feasibility`, `solver_hodge_rational_decomp`, `solver_sat_dpll`, `solver_sat_unsat_core`, `solver_cohomology_mayer_vietoris`, `solver_flow_network_simplex`, `solver_flow_gomory_hu`, `solver_crn_deficiency`, and `cert_normal_forms`.
2. **`omega_wdp::coda::coda_gtla::evaluate_exact` & `evaluate_coda_pipeline` (`coda_gtla.rs`, `pipeline.rs`):**
   - Deterministically executes `validate_primitive_difference` -> `ExactPhi1Certificate` + `ExactCochainComplexQ` -> `classify_exact` -> `CheckedPacket` -> `CheckedPacketCertificateV1` (`AuthorityEffect: None`).
3. **`omega_woland_bench` Exam Lane 1 & `HostOnly` Arm (`arms.rs`, `disguise.rs`, `host_solve.rs`, `runner.rs`):**
   - Renders identical $\mathbb{Z}_2$ 1-cochain sign/gauge tasks in 4 disguises (`Math`, `Physics`, `Alliances`, `Ledger`) plus `Condorcet` controls (`disguise.rs:14-49`).
   - In `runner.rs:763-773`, for every instance with a ground-truth carrier, the host independently executes the `HostOnly` arm (`"{id}:HostOnly:0"`, `calls: 0, cost_microusd: 0, authority_effect: "None"`) via `host_solve` (`omega_homology::GraphCohomologyF2::solve_coboundary` / `parity_certificate`, `host_solve.rs:118-133`), cross-checked by `host_solve_independent` (`omega_symbol_game_runtime::f2::GaugeBoard`, `host_solve.rs:137-150`).
   - In `WCold` / `WWarm`, the model only extracts a carrier checked keylessly by `check_carrier` (`arms.rs:60-100`); the host solves the gauge or parity separator, grading every reply into 6 classes (`CORRECT_WITNESSED`, `CORRECT_UNWITNESSED`, `WRONG`, `MALFORMED`, `REFUSED_JUSTIFIED`, `REFUSED_UNJUSTIFIED`, flagging `is_bluff() == true` on `CORRECT_UNWITNESSED` and `WRONG`).
4. **`alpha_engine` (`alpha_engine/src/engine.rs`):**
   - Offline Paper-6 three-phase engine (`Proposal`, `Evaluation`, `Authorization`) over `omega_wdp::primitives` (`replay`, `separable`, `collapsed_pairs`, `certifies`), keeping tied classes and refusing auto-apply.
5. **`omega_wdp_action_host` & `WalGluingLedger` (`gluing_wal.rs`):**
   - Minimal stdin/stdout host around `omega_wdp::action_observation` and fsynced hash-chained `WalGluingLedger::check_presheaf_gluing` / `check_report_query_factorization`.

### 5.2 Deterministic Learning Loop Without LLMs `[EXISTING_OBSERVED]` & `[PROPOSED_DESIGN]`

- **Existing Deterministic Memory & Screening (`[EXISTING_OBSERVED]`):**
  - `omega_woland_bench::learn`: `mine()` extracts `OperandText` + `AntiSkillSpecV2` from graded failures; `reproduce_twice()` cross-checks with `host_solve` + `host_solve_independent`; `WarmLearner::self_panel` (`learn/warm.rs:26-37`) builds a 24-instance Condorcet `ThymusGate`; `BenchFormulary::admit_rule_a` (`learn/formulary.rs:37-70`) requires `ADMISSION_RULE_A_SHA256`, `issuer != producer`, `ThymusVerdict::Survived`, and `reproduced == true`; `ReuseIndex::from_ledger` (`learn/reuse.rs:28-66`) caches `CORRECT_WITNESSED` parts by SHA-256 for zero-call `T9a` lookup; `learn/transport.rs:25-55` rewrites `OperandText` across disguises via host-declared `RELATION_ROLES`.
  - `omega_wdp::ddc`: `EpisodeSegmenter`, `MoveNetwork::detect_futile_cycles`, and `mine_ddc_ngrams` ($n \le 6$) run offline on any DDC tape.
  - `omega_prompt_civilization::lamarckian` & `omega_engine_woland/use_cases/self_digestion.py`: enforce exact rational attenuation (`(1/2)^d`) and zero-counterexample corpus rule validation (`MIN_SUPPORT_RUNS = 2`).
- **Target Pure-Offline Learning Loop (`[PROPOSED_DESIGN]`):**
  1. Key `ReuseIndex` on canonical `GraphCohomologyF2` quotient invariants rather than raw byte digests of `instance.text` so isomorphic disguised carriers reuse verified solutions with `calls == 0`.
  2. Emit verified `omega_solvers` repair certificates and `MoveNetwork` `FutileCycle` patterns as `DdcMotifLedgerV1` -> `SkillOperandV1` (`OperandStatus::Candidate`, gated behind human sign-off for `Promoted`) so structural anti-loop guards and solver lemmas accumulate without LLM synthesis.

### 5.3 Exact Halting Conditions & Carrier-Lift (`DdcOp::Lift` / `Λ`) Transition Rules `[EXISTING_OBSERVED]`

A task running over `Prime 002` + `WF_RESEARCH_PFP` + `DdcTrace` halts or transitions under the following exact, mutually exclusive host rules:

| Condition / State | Exact Predicate | Halting / Transition Action | Terminal / Output Type |
|---|---|---|---|
| **Exact Discharge & Obligation Closure** | `Phi1 == 0 && Gamma2 == 0` AND `ObligationRegistry.is_empty()` AND `Gamma2Zero::verify(&0, site)` passes | `Prime 002::terminalize(open_state, TerminalPermit, Gamma2Zero)` + `DdcTrace::emit_gated_terminal(T)` | `TerminalControlState` + `TraceTerminal::Terminalized` (`Disposition::Verified` / `RoutingTerminal::CheckPassed`) |
| **Same-Carrier Exhaustion + Licensed Lift (`Λ`)** | `Phi1 > 0 && Gamma2 == 0` (`StabilizedSurvivor`) AND `SameCarrierExhaustion::by_searching` exhausts non-empty space AND `step9_licensed_lift_gate` passes all 9 `NineUpLiftBits` + `PaperEr003LiftCertificate` | `BoundLiftAdmission::bind` -> `write_step(StepOp::Lift(bound))` (`DdcOp::Lift` = `"Λ"`) -> `Prime 001::transport` (`LossLedger` sealed) | `TransportedPacket { status: TransportStatus::Proposed }` on target carrier (`RoutingTerminal::RequiresLift`) |
| **Same-Carrier Repair Exists** | `SameCarrierExhaustion::by_searching` finds candidate where `repairs(&candidate) == true` | **Halts lift (`Λ`)** with `LiftRefusal::SameCarrierRepairExists`; keeps execution on current carrier via `D` / `E` | `Disposition::RepairNextRound` (`RoutingTerminal::Repair`) |
| **Empty Search Space** | `SameCarrierExhaustion::by_searching` runs 0 candidates | **Halts lift (`Λ`)** with `LiftRefusal::EmptySearchSpace` (`NoLiftLaundering`) | `LawRefusal` / `Disposition::OpenObstruction` (`RoutingTerminal::Refusal`) |
| **Witness-Dominated Open Obstruction** | `Gamma2 > 0` (even when `Phi1 == 0`) | Forbids `Resolved`, forbids `E`, forbids `terminalize` (`ClosureDefectNonZero`); stays `OpenObstruction` | `EpisodeStatus::OpenObstruction` / `Disposition::OpenObstruction` (`RoutingTerminal::Refusal`) |
| **Out-of-Window Import** | `DdcTrace::import(what)` invoked | Overrides any later `T`; forces `OracleNeeded` | `TraceTerminal::OracleNeeded { import }` (`Disposition::NeedsExternalOracle` / `RoutingTerminal::RequiresLift`) |
| **Stall / Futile Cycle / Budget Exhaustion** | `stalled_rounds >= max_stalled_rounds`, or `MoveNetwork` `FutileCycle` repeated, or `Budget::remaining() == 0` / `RouteFacts::budget_exhausted()` | Note priority: witnessed `OpenObstruction` / stall dominates `BudgetExhausted` (`routing.rs:168-175`); `BoundedStopping` halts `can_continue_n` | `Disposition::OpenObstruction` or `Disposition::BudgetExhausted` (`RoutingTerminal::BudgetUnknown`) |
| **Anti-Cheat / Cochain / Identity Refusal** | `d_k o d_{k-1} != 0` (`CochainIdentityViolation`) or any `AntiCheatLaw::SIX` / `ResidualNonIncrease` fails | Refusal logged in `OpenControlState::refusals` without advancing `tape_head` or spending `Budget` | `LawRefusal::Violations` / `DdcOp::Refusal` (`"M"`) / `TraceTerminal::Refused` |

---

## 6. Source & Contract Grounding Table & Falsifiable Next Gates

### 6.1 Source & Contract Grounding Table (`anomalon@1ccfd859cc`)

| Component | Directly Inspected Disk Path | Key Verified Symbols |
|---|---|---|
| **DDC Single Alphabet** | `omega_engine/crates_rs/omega_types/src/ddc_op.rs` | `DdcOp` (L21), `DdaOp` (L44), `CANONICAL_LETTERS` (L77), `from_letter` (L62), `from_canonical_letter` (L83) |
| **DDC Trace & Hole 7** | `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_alphabet.rs` | `RefusalReason` (10 variants, L45), `StepOutcome` (L172), `DdcStep` (L181), `TraceTerminal` (L216), `DdcTrace` (L235), `emit_gated_terminal` (L264), `import` (L276), `authority_effect` (L324) |
| **DDC Parser & Rationals** | `omega_engine/crates_rs/omega_wdp/src/ddc/parser.rs` | `MAX_DECIMAL_EXPONENT` (`4096`, L79), `parse_fraction_str` (L166), `parse_residual_field` (L204), `DdcTapeParser` (L248), `DdcTapeReceipt` (L57), `INVALID_RESIDUAL_TEXT` (L83), `HASH_CHAIN_BROKEN` (L273) |
| **DDC Trace, Episodes, Cycles, Motifs** | `omega_engine/crates_rs/omega_wdp/src/ddc/{ddc_trace,episode,move_network,motif}.rs` | `DdcStepRowV1`, `assign_letter` (`ddc_trace.rs:108`), `EpisodeStatus` (`episode.rs:44`), `EpisodeSegmenter` (`episode.rs:67`), `MoveNetwork` (`move_network.rs:44`), `FutileCycle` (`move_network.rs:33`), `detect_futile_cycles` (`move_network.rs:91`), `mine_ddc_ngrams` (`motif.rs:34`) |
| **2-Window & Degree Tower** | `omega_engine/crates_rs/omega_wdp/src/ddc/{mod,degree_tower}.rs` | `FiniteWindow`, `Boundary1` (`mod.rs:178`), `MAX_SIMPLEX_DEGREE` (`62`, `degree_tower.rs:7`), `BinaryLinearMap` (L85), `BinaryCochainSegment` (L175), `CochainIdentityViolation` (L24), `DegreeTrichotomy` (L160), `DetectThenRepairPacket` (L263) |
| **DFA & Tape Evaluator** | `omega_engine/crates_rs/omega_woland/src/stage/ddc_tape_evaluator.rs` | `DdcDialect` (L29), `StepReceipt` (L57), `RolledBackStep` (L77), `DDCTapeDFA` (L97), `DdcTapeEvaluator` (L315), `rollback` (L655), `record_compensation_branch` (L716) |
| **Cohomology, Holonomy, Sheaf, LGGR, HCT** | `omega_engine/crates_rs/{omega_homology,omega_holonomy,omega_sheaf_theory,omega_local_green_global_red_lggr,omega_higher_category_theory}/src/` | `F2ChainComplex`, `TorsionError::OverflowCeiling`, `SpectralDegreeWitness`; `verify_discrete_bianchi_identity`; `cech_coboundary_rational`, `compute_cech_h1_obstruction`; `FormalExponent`, `check_completion_reflection`, `check_soundness` (`MAX_LGGR_CELLS = 4096`), `check_postprocessing_and_probing`, `adequacy.rs` (package `omega_epk`), `prime_seam.rs`; `ColouredOperad`, `fill_inner_horn_2_1` |
| **Prime Algorithms (-1..002 & Descent)** | `omega_engine/crates_rs/omega_wdp/src/prime_algos/{prime_candidate,prime_algorithm_0_admission,prime_algorithm_0,licensed_lift_gate,prime_algorithm_1,prime_algorithm_2,descent_engine}.rs` | `CandidateProposalV1`, `admit`, `AdmittedDeclaration`, `AdmissionRefusal`, `run_admitted`, `EvidenceProvenance`, `NineUpLiftBits`, `step9_licensed_lift_gate`, `LossLedger`, `TransportStatus::Proposed`, `Gamma2Zero`, `DetectorAdequacy::by_running`, `SameCarrierExhaustion::by_searching`, `BoundLiftAdmission`, `AntiCheatLaw::SIX`, `StepPermit`, `TerminalPermit`, `OpenControlState`, `TerminalControlState`, `can_continue_n`, `write_step`, `terminalize`, `PrimeDescentCoordinator` |
| **CODA 9-Layer & Certifiers** | `omega_engine/crates_rs/omega_wdp/src/coda/{coda_gtla,layer1_foc,layer9_coda_gtla,pipeline}.rs`, `omega_certifiers/src/phi1_certifier.rs` | `validate_primitive_difference`, `Layer1Foc`, `Layer9CodaGtla`, `evaluate_coda_pipeline`, `LEAN_SOURCE_BINDING_STATUS` |
| **Woland Specialization, Routing, Bench & Solvers** | `omega_engine/crates_rs/omega_woland/src/{specialization,gluing_wal,scene_plan,stage/scheduler,research_loop/}.rs`, `omega_woland_bench/src/`, `omega_solvers/src/lib.rs`, `omega_functional/src/phi1.rs`, `alpha_engine/src/engine.rs`, `omega_engine_woland/documentation/seat_cover_correspondence.md` | `SwarmSpecialization`, `PortName` (11), `ACTS` (7), `WalGluingLedger`, `ScenePlan` (`max_parallel == 1`), `DeterministicScheduler` (`max_parallelism == 1`), `BudgetLedger`, `Limits` (13), `Phase` (9), `Disposition` (11), `host_solve`, `host_solve_independent`, `WarmLearner`, `ReuseIndex`, `Phi1Functional`, `VerifiedExactPhi1`, `WSC-01`..`WSC-18`, `G1`–`G10` |

### 6.2 Falsifiable Next Gates (`[PROPOSED_DESIGN]`)

| Gate ID | Target Invariant | Executable Command / Assertion | Falsifier (What Turns It Red) |
|---|---|---|---|
| **G-P4-01** | Pillar 4 Doc Hygiene & `Terms` Lock (`woland_retinue_review`) | Scan `experiments/woland/design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md` for the 14 forbidden Claim Hygiene tokens, unbackticked banned `Terms` substitutes, and relative link targets; check `git status --short`. | Any hit on the 14 banned tokens or unbackticked banned `Terms` substitutes, broken relative links, or modifications outside `P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`. |
| **G-P4-02** | Existing Rust DDC / Cohomology / Prime / Bench Suite (`anomalon`) | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_types -p omega_wdp -p omega_homology -p omega_holonomy -p omega_sheaf_theory -p omega_epk -p omega_higher_category_theory -p omega_solvers -p omega_functional -p alpha_engine -p omega_woland -p omega_woland_bench` | Any compilation or test failure, any `DdcOp` duplication caught by `test_ddc_single_alphabet`, or any `Adequate` verdict appearing in `omega_epk`. |
| **G-P4-03** | `PrimeDescentCoordinator` + `Prime 002` + `WITNESS_DOMINANCE` Integration (`[PROPOSED_DESIGN]`) | Run a $C^0 \to C^1 \to C^2$ instance through `admit()` -> `PrimeDescentCoordinator` -> `can_continue_n()` -> `write_step()` -> `terminalize()`, plus negative controls: (a) $\Phi_1 = 0, \Gamma_2 > 0$ (`EpisodeSegmenter` & `Gamma2Zero`), (b) $d_k \circ d_{k-1} \neq 0$ (`CochainIdentityViolation`), (c) empty/repairable `SameCarrierExhaustion`, (d) missing `ObligationWitness` (`NoDegreeLaundering`). | Any episode resolving with $\Gamma_2 > 0$, any `StepOp::Lift` accepted without `SameCarrierExhaustion`, or `T` emitted without `Gamma2Zero` + `TerminalPermit`. |
| **G-P4-04** | `HostOnly` Offline Solving & `DDCTapeDFA` `BigRational` Alignment (`[PROPOSED_DESIGN]`) | Replay `omega_woland_bench` under `HostOnly` + `ReuseIndex` (`calls == 0`, `cost_microusd == 0`), and replay a `BigRational` corpus ($1/10^{25}$) across `DdcTapeParser` and `DdcTapeEvaluator` for `LegacyV1` and `OearsV1` (including `OearsV1` terminal `M`). | Any `calls > 0` on `HostOnly` / `ReuseIndex` hit, any `DDC_METRIC_OVERFLOW` on exact rationals, or `OearsV1` terminal `M` rejected by `DDCTapeDFA::validate`. |
