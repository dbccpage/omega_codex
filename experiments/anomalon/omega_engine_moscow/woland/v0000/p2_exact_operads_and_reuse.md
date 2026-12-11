# P2 — Exact Colored Operads, Capture, Real-Time Injection & Cross-Domain Reuse (`PROMPT_2_EXACT_OPERADS_AND_REUSE`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_2_EXACT_OPERADS_AND_REUSE`  
**`generation_id`:** `0`  
**`depends_on_c0_spine`:** `PROMPT_0_SHARED_SPINE_LOCK` ([`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md))  
**Document Role:** Pillar 2 Architecture & Design Specification (`experiments/woland/design/`)  
**Target Path:** `experiments/woland/design/P2_EXACT_OPERADS_AND_REUSE.md`

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only)
  - [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) (Section 3.3 `frozen_c0_contract_table` bound verbatim)
  - [`./02_EXACT_OPERADS_AND_REUSE.md`](./02_EXACT_OPERADS_AND_REUSE.md) and [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (Section 4.3)
  - `anomalon/omega_engine/crates_rs/omega_types/src/ddc_op.rs` & `omega_operad_canon/src/{lib.rs,types.rs,subcolour.rs}`
  - `anomalon/omega_engine/crates_rs/omega_operad_theory/src/{lib.rs,foundation/*,realization/*,deformation/*,geometric/*,applications/*,kernel/*,catalog/operad_colours.v1.json}`
  - `anomalon/omega_engine/crates_rs/omega_operads/src/{lib.rs,workflow_quotient.rs,operad_runtime.rs,skill_garden.rs,immune_guards.rs,immune_ports.rs}`
  - `anomalon/omega_engine/crates_rs/pfp_operads/src/{lib.rs,term.rs,laws.rs,ledger.rs,mining.rs,grounding.rs,envelope.rs,running.rs,turns.rs,loading.rs,families/wf49.rs,families/immune.rs}`
  - `anomalon/omega_engine/crates_rs/omega_symbol_game_runtime/src/{operad.rs,operand.rs,catalog/prompt_operads.v1.json}`
  - `anomalon/omega_engine/pfp/infrastructure/yaml/prompts/templates/{template_operad_categorical.yaml,template_operad_compressed.yaml}`
  - `anomalon/omega_engine/crates_rs/omega_woland_bench/src/learn/{reuse.rs,transport.rs,mine.rs,formulary.rs,warm.rs}`
  - [`../../pfp/docs/governance/rust_ownership_ruling_2026-11-16.md`](../../pfp/docs/governance/rust_ownership_ruling_2026-11-16.md) (`D-wo_005-1`)
- **`supplies_terms`:** Pillar 2 exact coloured operad alignment, capture/anti-contamination pipeline, bounded real-time injection vs. longitudinal reuse specification, and 4-crate consolidation plan consumed at `PROMPT_5_CROSS_PILLAR_SEAM_GLUING`.
- **`non_authority_rule`:** All designs, mappings, and consolidation cuts in this document carry `AuthorityEffect: None`. No automated step promotes any operand or rule to `Promoted`, `Admitted`, or `ACCEPT`.
- **`Receipt` & Legacy Identifier Discipline:** Results hold only on declared `Terms` checked by a machine-verified `Receipt`. Prose uses `Terms` rather than legacy `admission` terminology and avoids all banned `Terms` substitutes (`AGENTS.md`); legacy Rust, JSON, and YAML identifiers containing `admission` or `presupposed` (`PromptColour::admit`, `admit_colour`, `admission_rule`, `Record::Admission`, `ADMISSION_RULE_A_SHA256`, `BenchFormulary::admit_rule_a`, `AdmissionReceiptV1`, `HumanAdmissionApplierV1`, `lifecycle_admission`, `EmptyAdmission`, `BoundaryRecord*::try_admit`, `presupposed_conclusion`) appear strictly backticked verbatim.

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Symbols, line numbers, schemas, constants, and behaviors directly inspected on disk in `anomalon@1ccfd859cc` and `woland_retinue_review`.
- **`[PROPOSED_DESIGN]`**: Target operadic consolidations, strict refusal returns, `CarrierMorphism` generalization, and 4-crate unification cuts not yet enacted on disk.
- **`[OPEN_RESIDUAL]`**: Unresolved discrepancies, open string constructors, signature-only witnesses, uncomputed Koszul duals, and unlearned cross-domain transfer boundaries retained explicitly.
- **`[MISSING_SOURCE_SYMBOL]`**: Prompt-cited ownership assumptions or symbol locations that differ on disk in `anomalon@1ccfd859cc`.

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Direct inspection of anomalon@1ccfd859cc confirms that deterministic planar coloured operad
  composition, content-addressed canonical_id hashing, CongruenceIdeal -> NullTree absorption,
  AnnihilatorDecoy refutation checks, pre-mining NUMERICAL_GUIDANCE_FORBIDDEN screening, bounded
  Promoted-only injection ceilings (<=3 ops, <=1600 B/op, <=400 tok/op, <=1200 total tok),
  SHA-256 ledger seed verification (loading::load/loaded), OperationalWorkflowQuotient, and
  wf49 multi-dialect seal_chain invariance already execute in Rust without floats in the exact
  path; however, the operad estate remains split across four Cargo crates with unbridged colour
  universes, an open String constructor in omega_operad_theory::foundation::OperadColour::new,
  a silent filter in select_operands_for_injection (instead of returning UnpromotedOperandRefused),
  a duplicate immune module in pfp_operads/src/families/immune.rs, and host-supplied lexical
  relation_roles transport (not autonomous structural transfer). Consolidating the 4 crates under
  P0 C^0 invariants and D-wo_005-1 versioned adapters closes these structural seams while keeping
  AuthorityEffect: None and preserving all negative empirical baselines.
evidence_scope: >
  Read-only source, Cargo.toml, JSON catalog, and YAML template inspection of
  C:\Users\a343o\source\repos\anomalon at commit 1ccfd859ccfd9f074571f4a463ada4dd6c7b280e,
  cross-checked against experiments/woland/design/P0_SHARED_SPINE_LOCK.md,
  02_EXACT_OPERADS_AND_REUSE.md, 05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md, and
  experiments/pfp/docs/governance/rust_ownership_ruling_2026-11-16.md (D-wo_005-1).
  No Rust compilation or test execution was performed in anomalon during this specification pass.
next_concrete_test: >
  In woland_retinue_review: verify zero Claim Hygiene violations, zero unbackticked banned Terms
  substitutes, and valid Markdown links on P2_EXACT_OPERADS_AND_REUSE.md.
  In anomalon (implementation phase): run cargo test --offline -p omega_types -p omega_operad_canon
  -p omega_operad_theory -p omega_operads -p pfp_operads -p omega_symbol_game_runtime
  -p omega_woland_bench, then add failing-closed tests for OperadColour::new("UndeclaredSort"),
  select_operands_for_injection Candidate refusal, and immune.rs removal parity.
```

### 1.1 Claim Hygiene Summary

1. **What it supports:**
   - A source-verified mapping aligning all three operadic type strata in `anomalon@1ccfd859cc`: `omega_operad_canon` ($\mathcal{C}_{10}$ + `DdcOp` owned in `omega_types/src/ddc_op.rs`), `omega_operad_theory` (5-tier hierarchy + `kernel/` + `operad_colours.v1.json`), and prompt-level `PromptColour` / `COPP-v1` / `COPP-v2-COMPACT` + `pfp_operads::term::Colour`.
   - An end-to-end capture, anti-contamination, content-addressed storage, bounded real-time injection, and longitudinal quotient/reuse specification bound verbatim to `P0_SHARED_SPINE_LOCK.md` Section 3.3 (`AuthorityEffect: None`, `Terms`, exact arithmetic vs `f64` boundary).
   - A concrete 4-crate consolidation cut removing `pfp_operads/src/families/immune.rs` into `omega_epistemic_immune_system` / `ImmuneScreenPort` while respecting `D-wo_005-1` versioned adapter boundaries.
2. **What it does not support:**
   - That `template_operad_compressed.yaml` (`18162/1270 = 14.3007874016x`, `7/7` stored lexical flags across `pilot_004`–`pilot_010`) demonstrates semantic validity, provider authentication, or mathematical soundness (`pilot_008` records a zero-output seed arm with `passed=true`; `fresh_provider_replay: false`).
   - Autonomous cross-domain structural transfer without host-declared mappings (`omega_woland_bench::learn::transport` uses host-supplied `relation_roles`; `reuse.rs` uses byte-exact text SHA-256; `pfp_operads::mining::reuse` matches signature tuples only).
   - Compiled or tested execution in `anomalon@1ccfd859cc` after any `[PROPOSED_DESIGN]` consolidation cut (read-only inspection only).
3. **Narrowest defensible claim:**
   - The inspected crates at `anomalon@1ccfd859cc` implement deterministic, float-free (outside `LittleDisksConfiguration` and `skill_garden` `span_days` / `fraction` ratios) planar coloured operad composition, `NullTree` congruence ideals, decoy refutations, pre-mining digit fences, bounded `Promoted`-only injection, SHA-256 ledger seed verification, and idempotent workflow quotienting under `AuthorityEffect: None`, while leaving 4-crate consolidation, strict `OperadColour::new` catalog gating, explicit `UnpromotedOperandRefused` propagation, and `immune.rs` retirement as `[PROPOSED_DESIGN]` / `[OPEN_RESIDUAL]` slices.
4. **Next test needed:**
   - Execute `cargo test --offline -p omega_operad_canon -p omega_operad_theory -p omega_operads -p pfp_operads -p omega_symbol_game_runtime -p omega_woland_bench` on `anomalon`, followed by gated mutation/falsifier tests for `OperadColour::new`, `OperationId::is_identity`, `AgentCapabilitySlice`, `select_operands_for_injection` explicit `OperandFilterRefusal`, and `immune.rs` retirement parity.

### 1.2 Inspected Source Verification Ledger (`anomalon@1ccfd859cc`)

| # | Cited `terms.holds_on` Target | Disk Reality & Verified Line Spans (`anomalon@1ccfd859cc`) | Honest Finding / Drift Status |
|---|---|---|---|
| **1** | `omega_types/src/ddc_op.rs` & `omega_operad_canon/src/{lib,types,subcolour}.rs` | `DdcOp` defined at `omega_types/src/ddc_op.rs:21-100` (`DdaOp = DdcOp` L44, `CANONICAL_LETTERS` L77); re-exported at `omega_operad_canon/src/lib.rs:16`. Closed `OperadColour` (10 variants) at `omega_operad_canon/src/lib.rs:89-167`; `Family` (6) at L22-51; `OPERAD_TYPES` at `types.rs:22-707` (5 `Status::Proposed` entries); `SUBCOLOUR_SCHEMAS` (8) at `subcolour.rs:9-42`. | `[MISSING_SOURCE_SYMBOL]` (Ownership note per `P0` §1.2): `DdcOp` is owned by `omega_types`, not defined inside `omega_operad_canon`. `[OPEN_RESIDUAL]`: 5 `Status::Proposed` entries in `types.rs` (`operand_ddc_motif` `CP` vs `CM`, `operand_colour` `Open`/`Closed`, `obstruction_class` axis mix, `residual_effect`, `runtime_action`). |
| **2** | `omega_operad_theory/src/{lib.rs,foundation/,realization/,deformation/,geometric/,applications/,kernel/,catalog/operad_colours.v1.json}` | All 5 tiers + `kernel/` + `catalog/operad_colours.v1.json` exist on disk. `Cargo.toml` depends only on `anyhow`, `thiserror`, `serde`, `serde_json`, `sha2`, `hex`, `num-rational`, `num-traits` (+ optional `pyo3`) — **no dependency on `omega_operad_canon` or `omega_types`**. | `[OPEN_RESIDUAL]`: `foundation/colour.rs:16-25` `OperadColour::new` accepts any non-empty trimmed string; `foundation/operation.rs:79-81` `OperationId::is_identity` checks `starts_with("id_")`; `realization/associativity_witness.rs:105` checks signatures only; `deformation/koszul_duality.rs:42` sets `is_pairing_computed: false`; `deformation/bar_cobar.rs:19` uses hardcoded list; `geometric/little_disks.rs:10-50` uses `f64` (`1e-9`); `applications/oeas_workflow_operad.rs:136` ignores `_capability_slice`. |
| **3** | `omega_operads/src/{lib,workflow_quotient,operad_runtime,skill_garden,immune_guards,immune_ports}.rs` | All files exist on disk. `Cargo.toml` depends on `omega_types` and `omega_operad_theory` (not `omega_operad_canon`). `OperationalWorkflowQuotient` (`workflow_quotient.rs:159-315`), `operad_runtime::execute` (`operad_runtime.rs:369-402`), `skill_garden::execute` (`skill_garden.rs:126-217`), `immune_guards` (`immune_guards.rs:19-90`), `ImmuneScreenPort` (`immune_ports.rs:168-181`). | `[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`: `skill_garden.rs:159,171,202` uses `f64` for `span_days` and `fraction` (`max_candidate_fraction: f64`). `immune_guards.rs` cleanly depends only on workflow-owned `immune_ports`. |
| **4** | `pfp_operads/src/{lib,term,laws,ledger,mining,loading,families/wf49,families/immune}.rs` | All files exist on disk (`pfp_operads/Cargo.toml` depends on `core_operad_canon = { package = "omega_operad_canon" }` ONLY — zero edge to `omega_operad_theory` or `omega_operads`). `families/immune.rs` (348 lines) exists on disk with `screen`, `decide`, `custody`, `HOST_OBSERVERS` (4), `FORBIDDEN_OBSERVERS` (5), `DANGER_KINDS` (4). | `[EXISTING_OBSERVED]`: `families/immune.rs` duplicates EIS (`omega_epistemic_immune_system`) logic inside `pfp_operads` with minor normalization note (`to_lowercase()` vs Python casefold on `ß`, L31-32). |
| **5** | `omega_symbol_game_runtime/src/{operad.rs,operand.rs,catalog/prompt_operads.v1.json}` | All three exist (`operad.rs`: 1249 lines; `operand.rs`: 182 lines; `prompt_operads.v1.json`: 123 lines). `PromptColour` (7 + `Custom(AdmittedColour)` via `PromptColour::admit`, L39-98), `LeafTextSpan` (L165-242), `OperadTree` (L342-576), `CongruenceIdeal` (L580-683), `AnnihilatorDecoy` (L708-772), `SkillOperandV1` (L31-45), `OperandStatus` (L23-27), `select_operands_for_injection` (L113-151). | `[OPEN_RESIDUAL]`: `operand.rs:94-103` defines `OperandFilterRefusal::UnpromotedOperandRefused`, yet `select_operands_for_injection` (L122-124) currently skips non-`Promoted` items (`continue;`) instead of returning an explicit refusal. |
| **6** | `omega_engine_pfp/infrastructure/yaml/prompts/templates/{template_operad_categorical.yaml,template_operad_compressed.yaml}` | Both YAML templates exist (`COPP-v1`: 178 lines; `COPP-v2-COMPACT`: 206 lines). `COPP-v2-COMPACT` records `18162/1270 = 14.3007874016x`, `compressed_stored_lexical_pass_count: 7`, `pilot_008` zero-output seed arm `passed=true`, `fresh_provider_replay: false`, `general_efficacy_established: false`. | `[EXISTING_OBSERVED]`: Explicit non-semantic disclaimer on disk; lexical compression must never be promoted into semantic verification (`LEXICAL_COMPRESSION_NOT_VERIFICATION`). |
| **7** | `omega_woland_bench/src/learn/{reuse.rs,transport.rs,mine.rs,formulary.rs,warm.rs}` | `reuse.rs` (75 lines) implements **T9a `ReuseIndex`** (byte-exact SHA-256 index over `CORRECT_WITNESSED` W triples). **T6 `RELATION_ROLES`** lives in sibling `transport.rs` (55 lines, L16 `pub const RELATION_ROLES: &str = "relation_roles"`, L25 `pub fn transport`). `mine.rs` (140 lines), `formulary.rs` (103 lines), `warm.rs` (199 lines). | `[MISSING_SOURCE_SYMBOL]` (Location clarification): `PROMPT_2` cited `reuse.rs` for `relation_roles`; on disk `reuse.rs` owns T9a exact text index while `transport.rs` owns T6 `RELATION_ROLES` disguise translation (`"extra structure the bench supplies, not something the model learned"`, L7-8). |

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Compression-efficacy bias: template_operad_compressed.yaml (14.30x token ratio, 7/7 stored lexical flags) looks like performance evidence if read superficially; its own scope block (L49-65) states pilot_008 accepted empty output with passed=true and fresh_provider_replay=false."
  - "Transfer-autonomy bias: T6 cross-disguise transport in omega_woland_bench looks like autonomous cross-domain generalization unless transport.rs:5-10 is read directly, which explicitly states relation_roles is host-supplied bench structure, not model-learned abstraction."
  - "Crate-ownership bias: Prompt assumptions that DdcOp is defined inside omega_operad_canon or that relation_roles lives inside reuse.rs are corrected from disk (omega_types/src/ddc_op.rs and transport.rs)."
  - "Structural-vs-behavioral law bias: omega_operad_theory::StructuralAssociativityWitness checks signature equality only, whereas pfp_operads::laws::run_battery checks values, exact u64 costs, and normalized trees over finite Panels; conflating the two creates Local-Green / Global-Red gaps."
  - "D-wo_005-1 ownership tension: rust_ownership_ruling_2026-11-16.md remains PROPOSED (Jeremy has not ruled), so consolidation inside anomalon must preserve versioned adapter boundaries rather than breaking PFP parity unilaterally."
should_continue: true
```

### 2.1 Explicit Refusal Paths Enforced (`PROMPT_2` + `P0`)

1. **`UNDECLARED_COLOUR`** (`omega_operad_theory::foundation::colour_catalog::admit_colour`, `omega_symbol_game_runtime::operad::PromptColour::admit`, `pfp_operads::term::Colour::new` [`UNKNOWN_COLOUR` / `UNKNOWN_COLOUR_TYPE`]): Any colour string outside the closed `operad_colours.v1.json` catalog (or outside `core_operad_canon` in `pfp_operads`) fails closed at deserialization and construction. `[PROPOSED_DESIGN]`: route `omega_operad_theory::foundation::OperadColour::new` through `admit_colour` / $\mathcal{C}_{10}$ to eliminate the open-string bypass (`OR-OP-01`).
2. **`UNPROMOTED_OPERAND_REFUSED`** (`omega_symbol_game_runtime::operand::OperandFilterRefusal::UnpromotedOperandRefused`): Only `OperandStatus::Promoted` operands within byte/token caps may enter live prompts. `[PROPOSED_DESIGN]`: replace the silent `continue` in `select_operands_for_injection` with an explicit partition/refusal return (`selected` + `refused: Vec<OperandFilterRefusal>`) so `Candidate` or `Suppressed` injection attempts emit `UNPROMOTED_OPERAND_REFUSED` in machine-checked receipts.
3. **`LEXICAL_COMPRESSION_NOT_VERIFICATION`** (`[PROPOSED_DESIGN]` policy gate bound to `template_operad_compressed.yaml` §`benchmark_metrics.scope`): Any report, receipt, or candidate promotion argument that uses `COPP-v2-COMPACT` input-token compression ratios (`14.30x`) or stored lexical flags (`7/7`, including `pilot_008` zero-output `passed=true`) as evidence of semantic correctness, provider identity, or mathematical validity is refused fail-closed with `LEXICAL_COMPRESSION_NOT_VERIFICATION`.
4. **Ancillary Guard Refusals Inherited from Inspected Code:** `NUMERICAL_GUIDANCE_FORBIDDEN` (`pfp_operads::mining`), `CONGRUENCE_IDEAL_VIOLATION` / `DECOY_TRAP_UNREFUTED` / `IMMUTABLE_SPAN_VIOLATION` (`operad.rs`), `DANGER_GATE_SUPPRESSION` / `ALLOSTERIC_QUORUM_NOT_MET` (`immune_guards.rs`), `SPLIT_OVERLAP` / `NOT_EARNED` (`pfp_operads::ledger`), `RULE_A_UNSIGNED` / `ISSUER_IS_PRODUCER` (`formulary.rs`), `BASELINE_SEED_MISMATCH` / `TREATED_SEED_MISMATCH` (`turns.rs`), and `OPERATION_CAPABILITY_ESCAPE` / `ENTRY_OVER_ENTRY` (`kernel::capability`).

### 2.2 Verbatim $C^0$ Shared Contract Binding (`P0_SHARED_SPINE_LOCK.md` §3.3)

The following section is pasted verbatim from `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` Section 3.3 (`frozen_c0_contract_table`) and serves as the authoritative $C^0$ boundary for Pillar 2:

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

---

## 3. `exact_operadic_model_and_type_mapping`

### 3.1 Formal Multicategory Definition `[EXISTING_OBSERVED]`

Across `omega_operad_theory`, `omega_symbol_game_runtime`, and `pfp_operads`, an estate operad is a typed, multi-sorted algebraic structure $\mathcal{O} = (\mathcal{C}, \mathcal{O}(\vec{c}; c), \circ_i, \mathrm{id}_c, \Sigma_n, \otimes, \mathcal{I}, \mathcal{O}^-)$:
1. **Colours (Sorts) $\mathcal{C}$:** Ordered input signatures $\vec{c} = (c_0, \dots, c_{n-1}) \in \mathcal{C}^n$ and single output colour $c_{\mathrm{out}} \in \mathcal{C}$ (`OperadSignature` in `omega_operad_theory/src/foundation/colour.rs:40`, `PromptOperator` in `operad.rs:246`, `Operation` in `pfp_operads/src/term.rs:141`).
2. **Planar Partial Composition $\circ_i$:** For $f \in \mathcal{O}(c_0, \dots, c_{n-1}; c)$ and $g \in \mathcal{O}(d_0, \dots, d_{m-1}; c_i)$ with $0 \le i < n$ and exact match $d_{\mathrm{out}} = c_i$:
   $$(f \circ_i g)(c_0, \dots, c_{i-1}, d_0, \dots, d_{m-1}, c_{i+1}, \dots, c_{n-1}; c)$$
   implemented across `PlanarColoredOperad::partial_compose` (`colored_operad.rs:106`), `PlanarTree::graft` (`planar_tree.rs:146`), `kernel::terms::substitute` (`terms.rs:450`), `OperadTree::graft` (`operad.rs:552`), and `pfp_operads::term::Term::substitute` (`term.rs:246`).
3. **Algebraic Laws Checked Over Finite Panels & Trees:**
   - **Sequential Associativity:** $(f \circ_i g) \circ_{i+j} h = f \circ_i (g \circ_j h)$ (`laws::sequential`, `associativity_witness::verify_sequential`, `operad_runtime::tests::nested_reindexing_disjoint_interchange_and_units`).
   - **Parallel Associativity (Interchange, $i < k$):** $(f \circ_k h) \circ_i g = (f \circ_i g) \circ_{k + |\mathrm{in}(g)| - 1} h$ (`laws::parallel`).
   - **Left/Right Unit:** $\mathrm{id}_{c_{\mathrm{out}}} \circ_0 f = f = f \circ_i \mathrm{id}_{c_i}$ under identity erasure (`Term::normalise`, `kernel::terms::normalize_term`).
   - **Symmetric Equivariance ($\Sigma_n$) & Reindexing:** `SymmetricColoredOperad::permute_operation` and `ReindexedTerm::substitute` (`kernel/reindex.rs:178`) shift external slot indices cleanly across $\circ_{\text{slot}}$, including nullary inner terms (`arity = 0`).
   - **Parallel Tensor $\otimes$:** `MonoidalOperad::parallel_tensor_operations` (`monoidal_operad.rs:29`) with `TensorArityWitness::try_check` checking $\mathrm{arity}(f \otimes g) = \mathrm{arity}(f) + \mathrm{arity}(g)$.
4. **Polarized Ideal & Annihilator Extension ($\mathcal{I}, \mathcal{O}^-$):** In `omega_symbol_game_runtime/src/operad.rs`, congruence ideals $\mathcal{I}$ project invalid rational scalars, mutated byte spans, or unwitnessed targets to absorbing `OperadTree::NullTree`, while $\mathcal{O}^-$ `AnnihilatorDecoy` requires explicit `RefutationWitness` containing `"!="` (`DecoyTrapUnrefuted` otherwise).
5. **Constitutional `AuthorityEffect` & `Terms`:** Every operad evaluation, term hash, and tree receipt carries `AuthorityEffect: None` and binds to declared `Terms` (`holds_on`).

### 3.2 Exact Alignment Table Across the 3 Operadic Type Strata (Task 1) `[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`

| Architectural Role | Stratum 1: `omega_operad_canon` ($\mathcal{C}_{10}$ + `DdcOp`) | Stratum 2: `omega_operad_theory` (5-Tier + `kernel/` + `operad_colours.v1.json`) | Stratum 3: Prompt-Level (`omega_symbol_game_runtime::operad`, `COPP-v1`, `COPP-v2-COMPACT`) + `pfp_operads::term` | Observed Stratum Gap / Alignment Rule |
|---|---|---|---|---|
| **Sort / Colour Universe** | Closed 10-sort **`OperadColour`** (`Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`; `lib.rs:89-167`) + 8 `SUBCOLOUR_SCHEMAS` (`subcolour.rs:9-42`). `types.rs` defines 6 `Family` namespaces (`OPERAD_TYPES`). | **Dual representation:** (a) Open `foundation::OperadColour(String)` (`colour.rs:10`); (b) Closed **`operad_colours.v1.json`** (`5` families: `span_sort` [10 `ADMITTED_FINITE_COLOURS`], `oeas_port` [11 `OEAS_ADMITTED_PORT_COLOURS`], `prompt` [7], `clause` [7], `pattern` [5] + `15` `declared_extensions`) gated by `admit_colour` (`UNDECLARED_COLOUR`); (c) `kernel::model::ColourSpec` (`colour_id`, `family`, `schema_ref`, `schema_digest`). | **`PromptColour`** (7 built-in: `RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult` + `Custom(AdmittedColour)` via `PromptColour::admit`, `operad.rs:39-98`); `COPP-v1` `colours[]`; `COPP-v2-COMPACT` `layer_0_environment` + `layer_2_span_table`; `pfp_operads::term::Colour` reads `COLOUR_TYPES = ["operad_colour", "prompt_colour", "task_value_colour"]` from `omega_operad_canon`. | **`[OPEN_RESIDUAL]` (OR-OP-01):** `omega_operad_theory::foundation::OperadColour::new` is unvalidated; `omega_operad_canon` has no Cargo edge from `omega_operad_theory`; 4/7 `operand_colour` values in `types.rs` still use `Open`/`Closed` instead of $\mathcal{C}_{10}$. **Alignment:** Skill ports use $\mathcal{C}_{10}$ (`span_sort`) or `oeas_port`; prompt internal spans use `PromptColour` (`prompt`/`clause`/extensions); task values use `task_value_colour`. |
| **DDC Operational Alphabet** | Re-exports **`DdcOp`** at `lib.rs:16` from `omega_types/src/ddc_op.rs:21` (`{E, R, C, I, Λ, D, M, T}`); `OPERAD_TYPES` `ddc_letter` (`types.rs:324`) & `ddc_repair_stage` (`C, R, E, I, M, T`, L336). | Referenced in `kernel::trace` and `applications` metadata; `kernel::model::AuthorityEffect` (`None < EvidenceOnly < FactOnly < StateTransition`, `model.rs:59-89`). | `SkillOperandV1.ddc_motif: String` (`operand.rs:37`); `pfp_operads::ledger` validates `ddc_trace` via `DdcOp::from_letter` (`ledger.rs:285`); `COPP-v2-COMPACT` `Op_lambda` grafting cue. | **`[OPEN_RESIDUAL]`:** `types.rs:533` records `operand_ddc_motif` `"CP"` on `op_lean4_constructive_kernel_axiom_audit`, though `P` is not in `DdcOp::LETTERS` (`"CM"` proposed). |
| **Operation & Signature Representation** | `operation_kind` (`Identity`, `Generator`, `Composite`), `operad_variant` (`Planar`, `Symmetric`), `op_binding_kind` (`host`, `pfp_turn`), `inventory_op` (15), `inventory_anti_op` (8), `prompt_anti_op` (7). | Tier 1: `Operation { op_id, signature: OperadSignature, kind: OperationKind, is_equivariant }` (`operation.rs:96`); `PlanarColoredOperad`, `SymmetricColoredOperad`, `MonoidalOperad`. Tier 5: `OEASWorkflowOperad::register_skill`. `kernel::model::OperationSpec` (`input_ports`, `output_port`, `executor_ref`, `executor_digest`, `invocation_grade`, `authority_effect`, `authority_ceiling`). | `PromptOperator { id, source_colours, target_colour, arity }` (`operad.rs:246`) lowers to `OperationSpec` via `to_operation_spec()` (`operad.rs:285`); `prompt_operads.v1.json` pairs 9 `AP_PROMPT_001..009` (`O^-`) with 9 `HP_PROMPT_001..009` (`O^+`); `pfp_operads::term::Operation` adds closed `Body` (`Identity`, `Sum`, `Product`, `Difference`, `Pack`, `SumList`, `Opaque`) + `Variant` + `cost: u64`. | **`[OPEN_RESIDUAL]` (OR-OP-02):** `foundation::OperationId::is_identity` (`operation.rs:79`) uses `starts_with("id_")` instead of structural `OperationKind::Identity` (`Operation::is_identity`, L131). **`[PROPOSED_DESIGN]`:** unify on structural `is_identity` flag matching `PfpOperads.lean`. |
| **Composition Tree & Term Normalization** | `operation_term` (`Identity`, `Primitive`, `Substitute`, `Admitted`), `operad_tree` (`Leaf`, `Node`, `NullTree`). | Tier 1: `PlanarTree { root, children: Vec<TreeChild> }` (`planar_tree.rs:67`, `term_hash` = `tree_<sha256[:16]>`). `kernel::terms`: `OperationTerm` -> `NormalizedTerm { tree: TreeNode }` (`normalize_term`, `substitute`, `canonical_id` under `"omega.oewas.operation-term.normal.v1"`). `kernel::reindex::ReindexedTerm` (`REINDEXED_TERM_PROFILE`). | `OperadTree` (`Leaf { span }`, `Node { operator, children }`, `NullTree { ideal_id, reason, target_colour }`, `operad.rs:342`); `to_operation_term()` and `graft_node()` call `kernel::terms::substitute` (`operad.rs:462,536`). `COPP-v1` `composition_tree.grafts`; `COPP-v2-COMPACT` `layer_1_tree_skeleton.grafting_sequence`. `pfp_operads::term::Term` (`Leaf`, `Node`, `normalise()`). | `[EXISTING_OBSERVED]`: `operad.rs` already bridges Stratum 3 `OperadTree` directly into Stratum 2 `kernel::terms::NormalizedTerm`. |
| **Realization, Laws & Higher Tiers** | `evidence_type` (`compilation`, `budget_audit`, `associativity`, `slice_verification`, `cochain_obstruction`), `residual_effect` (`Status::Proposed`), `cohomology_degree` (`H0`..`HN`). | Tier 2: `OperadAlgebra`, `OperadicModule`, `StructuralAssociativityWitness` (signature-only!). Tier 3: `QuadraticOperad` (`QuadraticRelation::certify`), `ColouredCooperad`, `BarCobarResolution` (hardcoded names), `KoszulDualBuilder` (`is_pairing_computed: false`). Tier 4: `LittleDisksConfiguration` (`f64` `1e-9`), `ExactIntervalOperad` (`i64`), `E_1`/`E_2`/`E_infinity`. Tier 5: `OEASWorkflowOperad` (`_capability_slice` ignored), vs `kernel::capability::authorize_term` (strict subset + `ENTRY_OVER_ENTRY` check). | `pfp_operads::laws::run_battery` checks value, exact `u64` cost, and normalized `Term` equality on finite `Panel` (`MAX_CHECKS = 100_000`). `COPP-v1` / `COPP-v2-COMPACT` `terminal_schema` requires exact rational witnesses over $\mathbb{Q}$ (`AuthorityEffect: "None"`). | **`[OPEN_RESIDUAL]` (OR-OP-03, OR-OP-04):** Tier 2–4 prototypes (`StructuralAssociativityWitness`, `KoszulDualBuilder`, `BarCobarResolution`, `f64` `LittleDisksConfiguration`) do not verify behavioral semantics; exact law checks live in `pfp_operads::laws` and `kernel::capability`. |
| **Ideals, Guards & Immune Coupling** | `ImmuneAndNegative` family (14 types: `constraint_type`, `anti_skill_status`, `pharmacy_failure_class` [12], `anti_skill_failure_class` [12], `guard_disposition`, `danger_decision`, etc.). | `kernel::model::AntibodyScreen`; `kernel::cells::{CertifiedPair, Homotopy2Cell, Path2, EquivalenceGrade}`. | `CongruenceIdeal` (`evaluate_rational_domain`, `evaluate_span_immutability`, `evaluate_witness_precedence` -> `NullTree`), `AnnihilatorDecoy` (`DecoyTrapUnrefuted`), `prompt_operads.v1.json` (`AP_PROMPT_001..009` <-> `HP_PROMPT_001..009`). Sibling: `omega_operads::immune_guards` (`ImmuneScreenPort`). | **`[OPEN_RESIDUAL]`:** `prompt_operads.v1.json:5` notes $\mathcal{A} \circ \mathcal{H} = \texttt{EMPTY}$ is a design claim requiring re-running the deterministic checker on the edited prompt; `pfp_operads/src/families/immune.rs` duplicates EIS. |

---

## 4. `capture_storage_realtime_injection_and_reuse`

### 4.1 Capture, Anti-Contamination & Content-Addressed Storage Pipeline (Task 2) `[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`

```text
[1. Span Slicing]   Source Document ---> LeafTextSpan [start, end] (UTF-8 boundary + BOM guard)
                         |
[2. Tree Grafting]       +--> PromptOperator + OperadTree::graft / node (colour + arity check)
                         |         |
[3. Ideal / Decoy]       |         +--> CongruenceIdeal (float / span mutation / unwitnessed) -> NullTree
                         |         +--> AnnihilatorDecoy (missing/invalid "!=" witness) -> DecoyTrapUnrefuted
                         |
[4. Pre-Mining]          +--> pfp_operads::mining::mining (AST walk: \d outside source/quote
                         |         -> NUMERICAL_GUIDANCE_FORBIDDEN; SUM_SLOTS; Body::eval vs judge)
                         |    OR omega_woland_bench::learn::mine (misread_words -> cue_pattern + reproduce_twice)
                         |
[5. Storage & Tier]      v
                    kernel::canonical::canonical_id (no-float ASCII SHA-256)
                         +--> NormalizedTerm / ReindexedTerm (REINDEXED_TERM_PROFILE)
                         +--> SkillOperandV1 (status: Candidate ONLY; AuthorityEffect: None)
                         +--> Ledger::append(Candidate) / PromptShapeShelf / BenchLedger
```

1. **Byte-Exact Span Capture (`LeafTextSpan` & `SpanOperand`):**
   - `omega_symbol_game_runtime/src/operad.rs:165-242` partitions incoming prompt text into `LeafTextSpan { id, colour: PromptColour, content, source_offsets: [usize; 2], document_id, digest_sha256 }`. `verify_against_document(doc_text)` fails closed (`IMMUTABLE_SPAN_VIOLATION`) if `start > end`, `end > doc_text.len()`, offsets split a UTF-8 codepoint (`doc_text.get(start..end)` is `None`), or `slice != self.content`.
   - At the file-span layer, `omega_operad_theory::foundation::SpanOperand` (`span_operand.rs:22-116`) pins `file_path`, `start_line >= 1`, `end_line >= start_line`, `byte_offset`, `byte_length`, rejects UTF-8 BOM (`[0xef, 0xbb, 0xbf]`), and checks `content_sha256`.
2. **Planar Tree Grafting ($\circ_i$) & Kernel Delegation (`OperadTree`):**
   - `OperadTree::node` (`operad.rs:362`) and `OperadTree::graft` (`operad.rs:552`) enforce arity matching (`ARITY_MISMATCH`), slot bounds (`SLOT_OUT_OF_RANGE`), and boundary colour equality (`BOUNDARY_COLOUR_MISMATCH`), then delegate term validation to `omega_operad_theory::kernel::terms::substitute` (`operad.rs:462,536`).
3. **Congruence Ideals & Annihilator Decoys (Anti-Contamination Gate 1):**
   - `CongruenceIdeal` (`operad.rs:580-683`) projects contaminated subtrees to `OperadTree::NullTree`:
     - `evaluate_rational_domain`: rejects `.`, `e`, `E`, zero denominators, and unparseable scalars on `PromptColour::RationalValue`.
     - `evaluate_span_immutability`: calls `LeafTextSpan::verify_against_document`.
     - `evaluate_witness_precedence`: projects `TargetResult` / `InvariantWitness` to `NullTree` whenever `!witness_is_valid`.
   - Any `NullTree` parent or child absorbs the entire composite `OperadTree` to `NullTree`, and `to_operation_term()` refuses `NullTree` with `OperadRefusal::CongruenceIdealViolation`.
   - `AnnihilatorDecoy::evaluate` (`operad.rs:727-771`) catches `DecoyCandidate` variable bindings and refuses with `OperadRefusal::DecoyTrapUnrefuted` unless a `RefutationWitness` provides a non-empty `evaluation` containing `"!="` (e.g., `"3 + 2*(0) = 3 != 5"`).
4. **Pre-Mining & Failure-Trace Anti-Smuggling Screen (Anti-Contamination Gate 2):**
   - **`pfp_operads::mining::mining` (`mining.rs:102-248`):** Walks the entire JSON `answer` AST (`Node::{Text, List, Map, Other}`) in document order before any solver runs. Any `\d` digit outside JSON pointer `.../source/quote` emits `NUMERICAL_GUIDANCE_FORBIDDEN:<json_pointer>`. Also checks `DUPLICATE_MINED_OPERAD_ID`, `MINED_ARITY_MISMATCH`, `MINED_SOURCE_QUOTE_MISSING` (`Quote.found_in`), `MINED_WITNESS_REF_UNKNOWN`, `DUPLICATE_L2_GUIDANCE_SLOT`, `MISSING_TASK_L2_GUIDANCE` (`SUM_SLOTS`), and `L2_SOURCE_QUOTE_MISSING`.
   - **`pfp_operads::grounding` & `running`:** For `integer_sum_v1`, `grounding.rs` checks exact `BigInt` equality against public `values` (rejecting `17.0` etc.); `running.rs` executes closed `Body` variants on public + probe cases against `judge::reference` (`CANDIDATE_VERIFIED` vs `CANDIDATE_REFUSED`).
   - **`omega_woland_bench::learn::mine` (`mine.rs:68-140`):** Extracts operands solely from settled `WCold`/`WWarm` failures (`grade != Grade::CorrectWitnessed`, `extraction.exact == false`), computes `misread_words` against `key.instance.carrier`, sets `AntiSkillSpecV2::propose(..., FailureClass::StructuralNonFit, "omega_woland_bench:z2", ...)`, and requires `reproduce_twice` (agreement of `host_solve` and `host_solve_independent`).
   - **`omega_engine_woland/use_cases/self_digestion.py`:** Replays `Candidate` detectors across the entire retained `RunFacts` corpus, enforcing strict temporal succession (`outcome.holds_after`), zero counterexamples (`COUNTEREXAMPLE`), non-vacuity (`VACUOUS`), and `len(support) >= 2`, emitting `oewas.typed-capability.v1` with `authority_effect: "None"` and `admission: "Unadmitted"`.
5. **Content-Addressed Storage & `Candidate` Quarantine (`kernel::canonical`, `ReindexedTerm`, `SkillOperandV1`):**
   - **`kernel::canonical::{canonical_bytes, canonical_id}` (`canonical.rs:195-211`):** Produces `sha256:<64-hex>` over compact sorted-key ASCII `{"domain": <id>, "payload": <canonicalized>}`, refusing floats (`UnsupportedValue { kind: "float" }`) and non-ASCII (`NonAscii`) for byte-parity with Python `canonical.py`.
   - **Alignment Note with `P0` Task 1 (`[OPEN_RESIDUAL]`):** `P0` retires `omega-sorted-json-no-float-v1` for *new general runtime envelopes* in favor of Profile A (`omega-canonical-v1`) and Profile B (`rfc8785-jcs`), while retaining a read-only Legacy Replay Decoder in `omega_context_verify`. Because `omega_operad_theory::kernel::canonical` pins domain-framed `sha256:` IDs for existing `omega.oewas.*` estate objects (`ColourSpec`, `OperationSpec`, `NormalizedTerm`, `ReindexedTerm`, `AgentLicense`, `LicensedTerm`, `ExecutionEvent`), any migration onto Profile A must preserve versioned replay decoding in `omega_context_verify` so stored `canonical_id` digests remain verifiable.
   - **`ReindexedTerm` (`reindex.rs:97-226`):** Wraps an immutable `NormalizedTerm` + checked `InputPermutation` (`external_to_planar` bijection on `0..arity`, refusing duplicates/out-of-range with `INVALID_INPUT_PERMUTATION`) under `REINDEXED_TERM_PROFILE = "omega.oewas.operation-term.reindexed.v1"`. `route_inputs` maps external leaf values into planar execution order via `permutation.inverse()` without sorting or deduplication.
   - **`SkillOperandV1` (`operand.rs:31-45`):** Every newly captured operand enters with `status: OperandStatus::Candidate`, `replay_evidence_hash`, and `authority_effect: "None"`. It is stored in `pfp_operads::ledger::Ledger` (`GENESIS = 64*'0'`, `DOMAIN = "pfp.operads.ledger.v1\n"`, enforcing `SPLIT_OVERLAP` on `case_of` `CASE@RUN` and `NOT_EARNED` on `Admission`) or `PromptShapeShelf` (`omega_engine_pfp/shelf.py`, `ShapeSignature` -> `shape_digest`).
6. **Non-Semantic Lexical Compression Fence (`LEXICAL_COMPRESSION_NOT_VERIFICATION`):**
   - `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml` (`COPP-v2-COMPACT`) reduces prompt surface area via three layers (`layer_0_environment`, `layer_1_tree_skeleton`, `layer_2_span_table`).
   - Its `benchmark_metrics` block (`L23-65`) records `18162/1270 = 14.3007874016x` input-token ratio and `7/7` stored lexical flags across `pilot_004`–`pilot_010`, explicitly declaring `evidence_status: historical_stored_records_not_provider_attestation`, `fresh_provider_replay: false`, `general_efficacy_established: false`, and noting that `pilot_008` records a zero-output seed arm with `passed=true`.
   - Compression is strictly an encoding optimization; semantic checking remains exclusively governed by host exact checkers (`CongruenceIdeal`, `pfp_operads::running`, `omega_wdp`, `judge`). Any attempt to cite compression ratios as semantic verification refuses with `LEXICAL_COMPRESSION_NOT_VERIFICATION` (`[PROPOSED_DESIGN]`).

### 4.2 Real-Time Injection vs. Longitudinal Reuse & Structural Transfer Boundary (Task 3)

| Dimension | Real-Time Turn Injection (`[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`) | Longitudinal Incorporation & Reuse (`[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`) |
|---|---|---|
| **Temporal Scope** | Single live turn assembly (read-only over already-promoted artifacts). | Off-turn across settled runs, trials, and workflow populations. |
| **Eligibility Gate** | `OperandStatus::Promoted` ONLY (`select_operands_for_injection`, `operand.rs:122`); `pfp_operads::loading::load` reads `ledger.admitted()` (+ explicit `on_trial` in treated trial arm). | `Ledger::append(Record::Admission)` (`treated_correct > baseline_correct && clean_panel_hits == 0`, `SPLIT_OVERLAP` fenced); `BenchFormulary::admit_rule_a` (`ADMISSION_RULE_A_SHA256`, `issuer != producer`, `ThymusVerdict::Survived`, `reproduced == true`); Human Promotion Firewall for canalized core (`CustodyTier::Admitted`). |
| **Hard Budgets** | `MAX_INJECTED_OPERANDS = 3`, `MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_TOTAL_INJECTED_TOKENS = 1200` (`operand.rs:16-19`); `warm.rs` `MAX_OPERANDS = 3`, `MAX_OPERAND_TOKENS = 1200` (`bytes.div_ceil(4)`). | `laws::MAX_CHECKS = 100_000`; `skill_garden` `minimum_ledger_days`, `max_candidate_fraction`, `new_skill_grace_days`; `self_digestion.py` `MAX_PASSES = 5`, `max_bytes = 40_000`. |
| **Cryptographic Seed / Guard Binding** | `loading::load` stamps `Rules loaded from failure ledger <16-hex-head>:` (`HEAD_DIGITS = 16`) and computes `base_seed_sha256` + `seed_sha256` (returning `base_seed` byte-for-byte if 0 rules); `loading::loaded` and `turns::trial_turns` verify `BASELINE_SEED_MISMATCH` / `TREATED_SEED_MISMATCH`. `omega_operads::immune_guards` gates substitution via `ImmuneScreenPort` (`DANGER_GATE_SUPPRESSION` / `ALLOSTERIC_QUORUM_NOT_MET`). | `OperationalWorkflowQuotient` hashes canonical reduced stages (`sha256:<hex>`); `wf49` embeds SHA-256 `seal_chain` head into each stage prompt and verifies continuity + `BigRational` decoded query equality; `skill_garden` requires non-empty `approved_by` and `parity_green != Some(false)`. |

#### A. Real-Time Injection Hardening (`[PROPOSED_DESIGN]`)
In `omega_symbol_game_runtime/src/operand.rs:113-151`, `select_operands_for_injection` currently iterates `operands` and silently executes `continue` when `op.status != OperandStatus::Promoted`. While this prevents `Candidate` / `Suppressed` leakage (and is mutation-tested against `status != Suppressed`), `OperandFilterRefusal::UnpromotedOperandRefused` (`operand.rs:94-98`) is defined right above it without a caller!
- **`[PROPOSED_DESIGN]`:** Expose `select_operands_for_injection_checked(operands, target_colour) -> Result<Vec<&SkillOperandV1>, OperandFilterRefusal>` (or return an explicit `InjectionSelectionReport { selected, refused }`) so any explicit attempt to inject a `Candidate` or `Suppressed` operand emits `UNPROMOTED_OPERAND_REFUSED` (`OperandFilterRefusal::UnpromotedOperandRefused`) in the `RuntimeOutcomeV2.refusal` / audit trace rather than failing silently.

#### B. Longitudinal Quotienting & Multi-Dialect Invariance (`[EXISTING_OBSERVED]`)
1. **`OperationalWorkflowQuotient` (`omega_operads/src/workflow_quotient.rs:159-315`):**
   - `validate_and_reduce_stages(stages)` enforces pairwise boundary typing (`window[0].output_colour == window[1].input_colour`, refusing `PORT_MISMATCH`) and collapses **only adjacent identical idempotent stages** (`stage.idempotent && prev.idempotent && prev == stage`, i.e., $A \circ A = A$).
   - Non-idempotent repeats (`idempotent == false`) are preserved, and **noncommuting order ($A \circ B \neq B \circ A$) is strictly preserved** because `compute_canonical_trace` serializes the ordered `reduced` vector directly into `sha256:<hex>` without sorting or commuting operations.
   - `quotient(workflows)` groups classes by `canonical_trace_sha256`, prefers `is_baseline` as class representative, records `collapsed_duplicates`, and emits `TreeCompositionWitness::verify_sequential` (`(h o_0 g) o_0 f == h o_0 (g o_0 f)`) for representatives with $\ge 3$ stages.
2. **`pfp_operads::families::wf49` (`families/wf49.rs:14-153`):**
   - Evaluates query-preservation across three syntactic dialects (`"json"` -> `["A", "b"]`, `"augmented"` -> `["rows"]`, `"columns"` -> `["cols", "rhs"]`) and declared `stages`.
   - Each stage prompt embeds the prior `seal_chain(&seed, &packets)` head (`Previous seal head: {head}`), and the host verifies: (1) `keys == expected_keys` (`SAFETY_REGRESSION`), (2) `content.get("prev") == Some(head)` (`SEAL_CHAIN_BROKEN`), and (3) exact `BigRational` `decode_query(lane, packet_d) == query` (`QUERY_CHANGED`), returning `QUERY_PRESERVED` only when all lanes pass.

#### C. Explicit Boundary: Host-Supplied `relation_roles` Transfer vs. Unlearned Structural Transfer (`[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`)
Three reuse mechanisms exist on disk, and **none** performs autonomous structural abstraction across unrelated domains:
1. **T9a Byte-Exact Reuse Index (`omega_woland_bench/src/learn/reuse.rs:20-75`):** `ReuseIndex::from_ledger` maps `sha256_hex(instance.text.as_bytes()) -> ReuseEntry` strictly for inputs where *every* graded `WCold` / `WWarm` sample was `CORRECT_WITNESSED` (spoiling on any failure or missing answer, never reading `HostOnly` keys). Lookup requires byte-identical `part_text`.
2. **T6 Host-Supplied `relation_roles` Disguise Transport (`omega_woland_bench/src/learn/transport.rs:16-55`):** `transport(op, from, to)` translates an operand's quoted relation words (`"ferromagnetically"` / `"antiferromagnetically"` -> target `Disguise::relation_words()`) using the **host-declared** `RELATION_ROLES = "relation_roles"` mapping (`same`, `flipped`), rebuilds `cue_pattern`, refuses Condorcet controls (`relation_words() == None`), and refuses if any source word survives replacement (`leftover.is_match(&text)`). As `transport.rs:7-9` explicitly records: *"It is extra structure the bench supplies, not something the model learned."*
3. **Signature-Only Reuse (`pfp_operads::mining::reuse`, `mining.rs:259-292`):** Filters `emitted` candidates matching `(source_colours, target_colour, arity)` of `mined` candidates; does not check behavioral or algebraic equivalence.
4. **Unlearned Structural Transfer (`[OPEN_RESIDUAL]`):** Automatic induction of cross-domain morphisms without a host-supplied role dictionary is **not implemented** on disk.
   - **`[PROPOSED_DESIGN]` (`CarrierMorphism` Bridge):** To generalize beyond ad-hoc string replacement in `transport.rs` without overclaiming autonomy, introduce a typed `CarrierMorphism { source_family, target_family, role_bijection, invariant_checks, seal_chain_ref }` validated by host exact predicates (like `wf49::decode_query`) and emitting `kernel::cells::CertifiedPair` (`EquivalenceGrade`) with `AuthorityEffect: None`. Even under `CarrierMorphism`, cross-domain transport remains host-declared structure checked by replay, not unguided model generalization.

---

## 5. `four_crate_consolidation_plan`

### 5.1 Current 4-Crate Split & Observed Dependency Graph `[EXISTING_OBSERVED]`

```text
  omega_types (owns DdcOp)
       |
       +---> omega_operad_canon (re-exports DdcOp; owns C_10, 6 Family tables, 8 subcolour schemas)
       |          ^
       |          | (sole operad dep)
       |     pfp_operads (42 hosted families, term/laws/ledger/mining/loading/wf49 + DUPLICATE families/immune.rs)
       |          [standalone CLI binary: pfp_operad]
       |
       +---> omega_operads (workflow_quotient, operad_runtime, skill_garden, immune_guards -> immune_ports)
                  |
                  v
             omega_operad_theory (5 tiers + kernel/ + operad_colours.v1.json; NO dep on omega_operad_canon!)
                  ^
                  |
             omega_symbol_game_runtime::{operad, operand}
```

Key structural defects verified on disk:
1. `omega_operad_theory` does **not** depend on `omega_operad_canon`, allowing `foundation::OperadColour::new` (`colour.rs:16`) to accept arbitrary strings outside $\mathcal{C}_{10}$ and `operad_colours.v1.json` (`OR-OP-01`).
2. `pfp_operads` depends only on `omega_operad_canon`, duplicating planar substitution/normalization/law checks separately from `omega_operad_theory::kernel` and `omega_operads`, and shipping a standalone `pfp_operad` binary outside `omega_symbol_game` Option 1.
3. `pfp_operads/src/families/immune.rs` (`348` lines) implements a duplicate immune engine (`screen`, `decide`, `custody`, `HOST_OBSERVERS`, `FORBIDDEN_OBSERVERS`, `DANGER_KINDS`) decoupled from `omega_epistemic_immune_system` and `omega_operads::immune_ports`.
4. `experiments/pfp/docs/governance/rust_ownership_ruling_2026-11-16.md` (`D-wo_005-1`, `Status: PROPOSED`, Jeremy has not ruled) recommends `(c) toward (a)` for `omega_operad_canon`, `omega_operads`, and `pfp_operads` (and `(c)` for `pfp_immune`): keep both `anomalon` and `proposal_fidelity_protocol_pfp` copies joined by versioned adapters and negative controls until an explicit human ruling moves authoritative ownership.

### 5.2 Target 4-Crate Consolidation Architecture (`[PROPOSED_DESIGN]`)

Aligned with `P0_SHARED_SPINE_LOCK.md`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md` Option 1, and `D-wo_005-1`:

```text
  [1] omega_types (DdcOp, routing) ---> [2] omega_operad_canon (SSOT C_10, 6 Families, 8 subcolours)
                                                 ^             ^
                                                 |             |
  [3] omega_operad_theory (Consolidated Core + Kernel)         |
        - foundation/ (OperadColour::new gated via admit_colour / C_10; structural OperationId::is_identity)
        - kernel/ (canonical_id, OperationTerm, NormalizedTerm, ReindexedTerm, AgentLicense)
        - applications/ (OEASWorkflowOperad wired to kernel::capability::authorize_term)
        - #[cfg(feature = "research_algebra")] -> deformation/ & f64 LittleDisksConfiguration isolated
        - pfp_operads::{term, laws, ledger, mining, grounding, loading, turns, running} aligned on canon
                                                 ^             ^
                                                 |             |
  [4] omega_operads (Workflow Quotient, operad_runtime, skill_garden, immune_guards -> unified EIS port)
                                                 ^
                                                 | (versioned adapter trait / D-wo_005-1 boundary)
                                                 |
  [5] omega_symbol_game_runtime::{operad, operand} + omega_symbol_game (Unified Option 1 Daemon)
        - Hosts pfp_operads workflow families as typed RUNTIME_ACTIONS in RuntimeRequestV2 / RuntimeOutcomeV2
        - Wires ImmuneScreenPort directly to omega_epistemic_immune_system (zero pfp_operads/families/immune.rs)
        - Keeps omega_contracts/build.rs 100% untouched & omega_context_verify 0-reqwest isolated
```

#### Concrete Consolidation Cuts

1. **Cut A — Close `omega_operad_canon` $\leftrightarrow$ `omega_operad_theory` Boundary:**
   - Add `omega_operad_canon` as an explicit dependency of `omega_operad_theory` (keeping `omega_contracts` unaffected — zero rebuild blast radius).
   - Gate `omega_operad_theory::foundation::OperadColour::new` through `colour_catalog::admit_colour` (or `omega_operad_canon::OperadColour::from_name` for $\mathcal{C}_{10}$ contexts) so `"UndeclaredSort"` fails with `UNDECLARED_COLOUR` (`OR-OP-01`).
   - Settle the 5 `Status::Proposed` entries in `omega_operad_canon/src/types.rs` (`operand_colour` $\to \mathcal{C}_{10}$, `obstruction_class` separated from `failure_class`, `operand_ddc_motif` `CP` $\to$ `CM`, `residual_effect` 4-value enum, `runtime_action` adding `refuse`).
   - Replace `OperationId::is_identity` prefix check (`starts_with("id_")`) with structural `OperationKind::Identity` (`OR-OP-02`), wire `OEASWorkflowOperad::create_agent_interpreter` through `kernel::capability::authorize_term` (`OR-OP-03`), and move Tier 3/4 uncertified prototypes (`KoszulDualBuilder`, `BarCobarResolution`, `f64` `LittleDisksConfiguration`) behind `#[cfg(feature = "research_algebra")]` (`OR-OP-04`).
2. **Cut B — Remove `pfp_operads/src/families/immune.rs` Duplicate (`[PROPOSED_DESIGN]`):**
   - **Why:** `pfp_operads/src/families/immune.rs` duplicates `omega_epistemic_immune_system` (`thymus.rs`, `danger_gate.rs`, `normalization.rs`) and `omega_operads::immune_ports.rs`.
   - **Migration Steps:**
     1. Map `pfp_operads::families::immune::{HOST_OBSERVERS, FORBIDDEN_OBSERVERS, DANGER_KINDS, screen, decide, custody}` onto `omega_epistemic_immune_system` (`ThymusGate`, `TwoSignalDangerGate`, independent-support check) or `omega_operads::immune_ports::ImmuneScreenPort` via a thin adapter inside the host layer (`omega_symbol_game` / `pfp_operads` adapter feature), keeping `pfp_operads` pure of immune domain logic.
     2. Preserve all existing `pfp_operads/tests/immune.rs` and negative-control test vectors (`TWO_SIGNAL_COLLAPSE`, `UNWITNESSED_DANGER_SIGNAL`, `UNREGISTERED_DANGER_KIND`, `SUPPORT_BUDGET = 32`, `SUPPORT_NEEDED = 3`, Unicode normalization parity) as regression fixtures against the unified `omega_epistemic_immune_system` implementation.
     3. Delete `pfp_operads/src/families/immune.rs` and its module export in `families.rs` once the parity test suite passes on the unified adapter.
3. **Cut C — Respecting `D-wo_005-1` Versioned Adapter Boundaries (`rust_ownership_ruling_2026-11-16.md`):**
   - Because `D-wo_005-1` is `Status: PROPOSED` (Jeremy has not ruled on moving `omega_operad_canon`, `omega_operads`, and `pfp_operads` to `proposal_fidelity_protocol_pfp`), `omega_symbol_game` MUST NOT couple directly to internal private structs of `pfp_operads` or `omega_operads`.
   - Instead, cross-crate calls cross **explicit versioned wire/trait contracts** (`RuntimeRequestV2` / `RuntimeOutcomeV2` from `P0` §3.2, `core.operad-canon.v1`, `omega.operad.colour-catalog.v1`, `omega.pfp.prompt-operads.v1`, `omega.oewas.op_inventory.v2`/`.v3`, `pfp.operads.ledger.v1`, and `ImmuneScreenPort`).
   - Negative controls from Codex review `e973e3db` (`D-wo_005-1` lines 11, 75, 89 — `audit_note` undeclared-field `BAD_PAYLOAD` control and `FAMILY_REPAIRED_UNEVIDENCED` control) remain mandatory before any `anomalon` copy is retired in favor of a `proposal_fidelity_protocol_pfp` crate.
4. **Cut D — Embed `pfp_operads` Execution into `omega_symbol_game` Option 1 Daemon:**
   - Expose `pfp_operads` host routines (`mining`, `grounding`, `running`, `ledger`, `loading`, `turns`, `families`) as typed `RUNTIME_ACTIONS` under `RuntimeRequestV2` / `RuntimeOutcomeV2` with build-generated `--mcp` JSON Schemas (`omega_symbol_game/build.rs`), retiring standalone `pfp_operad` CLI drift (`NATIVE_BINARY_CHANGED` in `WF52`) while keeping `omega_context_verify` isolated (`0 reqwest`) and `omega_contracts/build.rs` unmodified.

### 5.3 Falsifiable Consolidation & Parity Gates (`[PROPOSED_DESIGN]`)

| Gate ID | Target Invariant | Executable Command / Assertion (`anomalon`) | Falsifier (What Turns It Red) |
|---|---|---|---|
| **G-P2-01** | Core Operad Crate Test & Canonical Parity | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_types -p omega_operad_canon -p omega_operad_theory -p omega_operads -p pfp_operads -p omega_symbol_game_runtime -p omega_woland_bench` | Any failure in `canonical_parity`, `colour_catalog_pins`, `immune_guards_parity`, `workflow_quotient`, `pfp_operads` `laws`/`ledger`/`loading`/`wf49`, or `omega_woland_bench` T6/T9a tests. |
| **G-P2-02** | Closed Colour & Structural Identity Enforcement | Unit/integration test calling `OperadColour::new("UndeclaredSort")` and `Operation` named `"id_Fake"` with `OperationKind::Generator` | `OperadColour::new("UndeclaredSort")` returns `Ok(...)` instead of `UNDECLARED_COLOUR`, or `is_identity()` returns `true` for a `Generator` named `"id_Fake"`. |
| **G-P2-03** | Explicit Unpromoted Operand Refusal | `select_operands_for_injection_checked(&[candidate_op], None)` | `Candidate` or `Suppressed` operand enters `selected`, or fails to emit `UNPROMOTED_OPERAND_REFUSED` (`OperandFilterRefusal::UnpromotedOperandRefused`). |
| **G-P2-04** | `pfp_operads/src/families/immune.rs` Removal & `D-wo_005-1` Adapter Parity | `Test-Path omega_engine/crates_rs/pfp_operads/src/families/immune.rs` == `False` AND `cargo test -p pfp_operads --test immune` passing via `omega_epistemic_immune_system` / `ImmuneScreenPort` | `immune.rs` duplicate remains, or any `TWO_SIGNAL_COLLAPSE` / `UNWITNESSED_DANGER_SIGNAL` / `SUPPORT_NEEDED` control diverges from `pfp_operads/tests/immune.rs`. |
| **G-P2-05** | Non-Semantic Compression & `relation_roles` Fence | Automated check on `COPP-v2-COMPACT` receipts and `transport::transport` Condorcet control | Any receipt claiming semantic PASS from compression ratio (`LEXICAL_COMPRESSION_NOT_VERIFICATION`), or `transport()` returning `Some` for a Condorcet control / unreplaced source word. |
