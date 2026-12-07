# P5 — Cross-Pillar $C^1$ Čech Coboundary & Adversarial Falsification Review (`PROMPT_5_CROSS_PILLAR_SEAM_GLUING`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_5_CROSS_PILLAR_SEAM_GLUING`  
**`generation_id`:** `0`  
**`depends_on`:** [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md), [`./P1_MODERN_SYMBOL_GAME_PFP.md`](./P1_MODERN_SYMBOL_GAME_PFP.md), [`./P2_EXACT_OPERADS_AND_REUSE.md`](./P2_EXACT_OPERADS_AND_REUSE.md), [`./P3_PCIV_AND_EIS_LIFECYCLE.md`](./P3_PCIV_AND_EIS_LIFECYCLE.md), [`./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`](./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md)  
**Document Role:** Phase 2 $C^1$ Čech Coboundary Gluing & Adversarial Falsification Integration Review (`experiments/woland/design/`)  
**Target Path:** `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only)
  - [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) through [`./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`](./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md), plus [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (§4.6)
  - `anomalon/omega_engine/crates_rs/omega_woland/src/gluing_wal.rs` (`WalGluingLedger`, `check_presheaf_gluing`, `check_report_query_factorization`)
  - `anomalon/omega_engine/crates_rs/omega_local_green_global_red_lggr/src/` (`lib.rs`, `lggr_engine.rs`, `lggr_iv.rs`, `lggr_v.rs`, `lggr_vi.rs`, `adequacy.rs`, `prime_seam.rs`)
  - `anomalon/omega_engine/crates_rs/omega_context_verify/{Cargo.toml,src/lib.rs}` (`Mode::{Historical,Evidence,CrossVersion}`, empty-env replay, `ParentDir` refusal, zero `reqwest`)
  - `anomalon/omega_engine/crates_rs/omega_sandbox/src/{lib.rs,windows.rs,posix.rs}`
  - `anomalon/omega_engine_woland/use_cases/base_swarm/woland_swarm.py` (`WolandSpineV1`, `OmegaEngineWolandSwarm`, `SwarmBoutResultV1`)
  - `anomalon/omega_engine/crates_rs/omega_woland/src/providers/transport.rs` & `omega_woland/Cargo.toml`
  - `anomalon/omega_engine/crates_rs/omega_contracts/{Cargo.toml,build.rs,src/council_canon.rs}`
  - Cross-pillar hostile-trace targets inspected on disk: `omega_symbol_game_runtime/src/operand.rs`, `omega_epistemic_immune_system/src/{danger_gate.rs,independence.rs,activation.rs,pfp_turn_loop.rs,authorization_envelope.rs,regulation.rs,allostery.rs}`, `omega_engine_epistemic_immune_system/domain/danger_gate.py`, `omega_wdp/src/ddc/{ddc_alphabet.rs,episode.rs}`, `omega_woland/src/{specialization.rs,wire_json.rs,stage/ddc_tape_evaluator.rs,research_loop/mod.rs,research_loop/mission.rs,research_loop/routing.rs}`, `omega_woland_bench/src/{manifest.rs,learn/warm.rs,learn/formulary.rs}`, `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py`
- **`supplies_terms`:** Final $C^1$ presheaf gluing verdict (`GluingVerdict`), enumerated `LGGR_SEAM_OBSTRUCTION` loci $U_i \cap U_j$, end-to-end hostile counterexample traces, physical isolation attestation, and falsifiable Cargo/`pytest` regression commands for downstream implementation slices.
- **`non_authority_rule`:** This review carries `AuthorityEffect: None`. Neither `WalGluingLedger`, `omega_epk` LGGR I–VI, `omega_context_verify`, `WolandSpineV1`, nor any automated check in this document promotes any artifact to `PROMOTED` or `ACCEPT`.
- **`Receipt` & Legacy Identifier Rule:** A result has force only on declared `Terms` verified by a machine-checked `Receipt`. Prose uses `Terms` and keeps legacy `admission`, `certainty`, and `axiom` code identifiers strictly inside backticks (`CandidateAdmission`, `PromptColour::admit`, `HumanAdmissionApplierV1`, `ADMISSION_RULE_A_SHA256`, `ADMISSION_ISSUER`, `EmptyAdmission`, `FALSE_CERTAINTY`, `request_external_admission`, `BOUT_PAID_BUDGET_UNADMITTED`, `admit_rule_a`, `admit_with_receipt`, `admit()`, `admitted()`).

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Symbols, line numbers, schemas, refusal codes, counts, and read-only baseline check measurements directly inspected in `anomalon@1ccfd859cc` and `P0`–`P4`.
- **`[PROPOSED_DESIGN]`**: Target $C^0$-locked consolidations and seam remediations specified in `P0`–`P4` that are not yet compiled into `anomalon@1ccfd859cc`.
- **`[OPEN_RESIDUAL]`**: Unresolved discrepancies, empirical baselines, or runtime ceilings explicitly carried without smoothing.
- **`[MISSING_SOURCE_SYMBOL]`**: Cited paths or symbols found absent or relocated on disk at `anomalon@1ccfd859cc`.
- **`[LGGR_SEAM_OBSTRUCTION]`**: Concrete $C^1$ local-green / global-red seam conflict between two pillars or between a frozen $C^0$ contract and live `anomalon@1ccfd859cc` code on an overlap $U_i \cap U_j$.

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Cross-pillar C^1 Cech audit of P0-P4 against anomalon@1ccfd859cc establishes that the
  designed C^0 spine (P0 Section 3.3) glues cleanly across P1-P4 at the specification
  level (closed PromptColour/OperadColour/DdcOp/FailureClass/Disposition/RoutingTerminal/
  PfpTerminal/CustodyTier/OperandStatus enums, 11 PortNames, BigRational/GF(2) exactness,
  Human Promotion Firewall, zero-reqwest omega_context_verify, fail-closed posix sandbox,
  and untouched omega_contracts/build.rs), while uncovering 11 active LGGR_SEAM_OBSTRUCTION
  loci on disk where live code diverges from the C^0 lock or across U_i cap U_j seams
  (notably operand.rs silent continue vs UnpromotedOperandRefused, warm.rs vs operand.rs
  MAX_OPERAND_TOKENS 1200-vs-400 collision, gluing_wal.rs python_ascii_json and
  woland_swarm.py json.dumps vs the 2-profile JSON cut, pfp_turn_loop.rs Signal-2-alone
  DEFENSIVE_LOCKDOWN + MAX_HILL_COEFFICIENT=1024, prompt_artifact.rs/driver.rs/skill_garden.rs
  f64 touchpoints, DDCTapeDFA OearsV1 M-vs-T conflict, and open foundation::OperadColour).
  Consequently, the typed GluingVerdict is Obstruction on current anomalon@1ccfd859cc disk
  code and Compatible for the reconciled [PROPOSED_DESIGN] target once those 11 seams close.
evidence_scope: >
  Read-only inspection of P0-P4 in woland_retinue_review and all Prompt 5 holds_on source
  files in C:\Users\a343o\source\repos\anomalon at commit 1ccfd859ccfd9f074571f4a463ada4dd6c7b280e,
  combined with recorded read-only G-P0-01..G-P0-04 baseline checks from this session
  (no edits to anomalon; external cargo PID 5400 active during baseline run).
next_concrete_test: >
  In woland_retinue_review: run automated Claim Hygiene 14-token scan, banned Terms-substitute
  scan, relative link verification, and git status --short on P5_CROSS_PILLAR_SEAM_GLUING.md.
  In anomalon (after PID 5400 exits): execute the full G-P0-01..G-P0-04 and G-P5-01..G-P5-06
  Cargo and pytest falsification suite listed in Section 5.2.
```

### 1.1 Claim Hygiene Summary

1. **What it supports:**
   - A source-verified $C^1$ Čech coboundary compatibility matrix across `P0`–`P4` and `anomalon@1ccfd859cc` covering canonical JSON encodings, all 10 closed enums, all 11 bounded budgets, `PortName` licensing (`11` ports), exact `BigRational`/$\mathbb{F}_2$ vs `f64` boundaries, and `[MISSING_SOURCE_SYMBOL]` consistency.
   - Complete end-to-end traces for all 4 hostile cross-pillar counterexamples (`TWO_SIGNAL_COLLAPSE`/`LEXICAL_COMPRESSION_NOT_VERIFICATION`, `Candidate` operand injection vs `WWarm`/`operand.rs`, $\Phi_1 = 0 \land \Gamma_2 > 0$ missing `T`, and `Stage10`/`research_loop` automated promotion attempts).
   - Direct disk verification of physical isolation (`reqwest` confined to `omega_woland::providers::transport`, zero-`reqwest` empty-env `omega_context_verify`, fail-closed `omega_sandbox::posix`, and unmodified `omega_contracts/build.rs` with `8` reverse dependents) plus exact read-only `G-P0-01`..`G-P0-04` baseline outcomes.
2. **What it does not support:**
   - That `anomalon@1ccfd859cc` currently achieves `GluingStatus::Compatible` on disk (it carries `11` concrete `[LGGR_SEAM_OBSTRUCTION]` seams that must be closed in implementation slices).
   - Full workspace `cargo test` green status for `omega_prompt_civilization` and `pfp_operads` at `1ccfd859cc` (explicitly deferred per `AGENTS.md` while external `PID 5400 cargo` held the target build directory), or full pass of `test_teamwork_native_gates.py` (blocked by missing default `target/oev1rc/debug/omega_symbol_game.exe` and mid-run executable cleanup by `PID 5400`).
   - Any automated promotion authority (`AuthorityEffect: None`; `Stage10Response.authorized_by: Literal[None]`).
3. **Narrowest defensible claim:**
   - The `P0`–`P4` `[PROPOSED_DESIGN]` specifications agree across the frozen $C^0$ spine (`P0` Section 3.3) without inter-pillar contradictions on closed types or budgets, while direct inspection of `anomalon@1ccfd859cc` surfaces `11` explicit `[LGGR_SEAM_OBSTRUCTION]` loci (`U_i \cap U_j`) and `4` hostile counterexample seams that require the targeted Cargo/`pytest` fixes and falsification tests in Section 5.
4. **Next test needed:**
   - Verify `P5_CROSS_PILLAR_SEAM_GLUING.md` hygiene in `woland_retinue_review`, then in `anomalon` (once no external `cargo` build is running) execute `G-P0-01`..`G-P0-04` and the `G-P5-01`..`G-P5-06` seam falsifiers (`cargo test --offline` and `py -3.12 -m pytest`).

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Smoothing bias: Checking P0-P4 prose summaries alone makes the architecture appear already glued; inspecting actual disk code (operand.rs:122-124, warm.rs:20, gluing_wal.rs:153, woland_swarm.py:128, pfp_turn_loop.rs:26, ddc_tape_evaluator.rs:160) exposes 11 concrete Local-Green / Global-Red seam obstructions that MUST NOT be averaged away."
  - "Test-pass extrapolation bias: G-P0-01 earlier crate passes and 19/20 on test_type_register_types.py cannot be extrapolated to deferred crates (omega_prompt_civilization, pfp_operads) or to test_teamwork_native_gates.py (which failed 9/9 on default missing target/oev1rc/debug/omega_symbol_game.exe and 7/9 after PID 5400 cleared target/debug/omega_symbol_game.exe)."
  - "Legacy alias confusion: P0-P4 retain legacy code identifiers (e.g., `ADMISSION_RULE_A_SHA256`, `CandidateAdmission`) inside backticks while auditing prose under Terms; P5 checks neither prose drift nor silent removal of required `PFP-07-MASTER` compatibility aliases."
should_continue: true
```

### 2.1 Explicit Refusal Rule & `[MISSING_SOURCE_SYMBOL]` Cross-Pillar Consistency

1. **Mandatory $C^1$ Obstruction Refusal Rule:**
   - Whenever any two deliverables (`P0`–`P4`) OR a deliverable and its `terms.holds_on` disk implementation disagree on a shared type, enum variant, budget ceiling, JSON canonicalization rule, or refusal code, this review emits **`LGGR_SEAM_OBSTRUCTION`** naming both endpoints ($U_i \cap U_j$) and the exact conflicting fields (`Section 3.7`), mirroring `WalGluingLedger::check_presheaf_gluing` (`gluing_wal.rs:367-403`) returning `GluingStatus::Obstruction` (`GluingConflict { constant_name, first_layer, first_value, conflicting_layer, conflicting_value }`).
2. **`[MISSING_SOURCE_SYMBOL]` Reconciliation Ledger Across `P0`–`P4` `[EXISTING_OBSERVED]`:**
   All five pillars (`P0`–`P4`) report mutually consistent `[MISSING_SOURCE_SYMBOL]` findings on `anomalon@1ccfd859cc` with **zero inter-pillar contradiction**:
   - **`RuntimeRequestV2` (`P0`, `P1`, `P2`, `P3`, `P4`):** Absent on disk at `anomalon@1ccfd859cc` (`DaemonRequest` at `daemon.rs:43-49` lowers into `RuntimeRequestV1` at `invoke.rs:185-189`). Tagged `[PROPOSED_DESIGN]` / `[MISSING_SOURCE_SYMBOL]` consistently across `P0`–`P4`.
   - **`omega_symbol_game/src/invoke/mod.rs` (`P0`, `P1`):** Absent on disk; module root is `src/invoke.rs` alongside `src/invoke/*.rs`. Consistent.
   - **`DdcOp` owner (`P0`, `P2`, `P4`):** Not defined inside `omega_operad_canon/src/lib.rs` (L16 is `pub use omega_types::ddc_op::DdcOp;`); single canonical owner is `omega_types/src/ddc_op.rs:21`. Consistent.
   - **`type_register` counts (`P0`):** `README.md:10` (`106` / `12`) vs `type_register.yaml` (`101` / `7`) vs AST census (`102` / `4` `census_problems`, reproduced by `test_type_register_types.py` `test_census_is_clean` failure in `G-P0-04`). Consistent.
   - **`pfp_operads/src/families/{wf19,wf41,wf51}.rs` (`P1`):** Absent in Rust (`families.rs` has `42` `HostedFamily` entries + `3` CLI families = `45`; `WF19`, `WF41`, `WF51` live in `omega_engine_pfp/workflows/families/layer7.py`). Consistent.
   - **`relation_roles` location (`P2`):** Absent in `omega_woland_bench/src/learn/reuse.rs` (`ReuseIndex`); lives in sibling `omega_woland_bench/src/learn/transport.rs:16` (`RELATION_ROLES = "relation_roles"`). Consistent.
   - **`adequacy.rs` location (`P3`, `P4`):** Absent in `omega_epistemic_immune_system/src/` (`P3`) and absent as directory `omega_epk/src/` (`P4`); `omega_epk` is the Cargo package name in `omega_local_green_global_red_lggr/Cargo.toml:3`, and `adequacy.rs` (`3,170` lines, verified on disk) lives at `omega_local_green_global_red_lggr/src/adequacy.rs`. Consistent.

---

## 3. `seam_gluing_compatibility_matrix`

### 3.1 Canonical JSON Encodings (`2` Retained + Legacy Replay)

| Profile / Legacy Arm | `P0` Lock | `P1`–`P4` Specification | Disk Reality (`anomalon@1ccfd859cc`) | $C^1$ Seam Status |
|---|---|---|---|---|
| **Profile A (`omega-canonical-v1`)** | Retained (`omega_symbol_game_runtime/src/canonical.rs`, `canonical.py`) | `P1` (`CompactContextV1`, `pfp_task_turn.rs` target), `P2` (domain digests), `P3` (`§0`), `P4` (`§1.2`, `§3.4` DDC steps) | Exists in `omega_symbol_game_runtime/src/canonical.rs`; not yet wired into `pfp_task_turn.rs:81` or `gluing_wal.rs` | `Compatible` (design) / `[PROPOSED_DESIGN]` migration |
| **Profile B (`rfc8785-jcs`)** | Retained (`jcs.rs`, `jcs_subset.rs`, `abstention_receipt.rs` `strict_jcs`, safe ints `\|n\| <= 2^53 - 1`) | `P1`–`P4` bind Profile B for cross-language wire & signed bundles (`P2` `§2.2`, `P3` `§0`, `P4` `§1.2`) | Exists on disk (`omega_woland/src/jcs.rs`, `omega_symbol_game_runtime/src/jcs.rs`) | `Compatible` |
| **Legacy `omega-sorted-json-no-float-v1` / `omega.canonical_json.v1`** | Retired for new emissions (`LEGACY_CANON_WRITE_RETIRED`); read-only in `omega_context_verify` / `omega_replay` | `P2` (`§4.1.5`) flags `kernel::canonical` `omega.oewas.*` IDs need legacy replay retention | `mcp.rs::tool_set_digest` still uses `omega.canonical_json.v1`; `kernel/canonical.rs` active | `[LGGR_SEAM_OBSTRUCTION]` **OBS-01** (live `mcp.rs` & `kernel::canonical` un-migrated) |
| **Legacy `sorted_ascii_json` & `python_ascii_json` & ad-hoc `json.dumps`** | Retired for new emissions onto Profile A/B; preserved read-only in Legacy Replay Decoder | `P1` migrates `pfp_task_turn.rs:81` (`sorted_ascii_json`); `P4` (`§1.2`) retires `python_ascii_json` (`gluing_wal.rs:6`) | **`gluing_wal.rs:6,153,216`** calls `wire_json::python_ascii_json` (`", "`, `": "`); **`woland_swarm.py:128,609-612`** calls `json.dumps(..., sort_keys=True, ensure_ascii=False, default=str)` (permits floats & arbitrary `str()` coercion!) | `[LGGR_SEAM_OBSTRUCTION]` **OBS-02** (`P0`/`P4` vs `gluing_wal.rs:153,216` & `woland_swarm.py:128,609-612`) |

### 3.2 Closed Enum Compatibility Across `P0`–`P4`

| Enum | Frozen $C^0$ Cardinality & Owner (`P0` §3.3) | `P1` | `P2` | `P3` | `P4` | Observed Seam / Obstruction |
|---|---|---|---|---|---|---|
| **`PromptColour`** | `7` built-in + `Custom(AdmittedColour)` via `PromptColour::admit` (`operad.rs:23-60`) | Bound (`P0` table) | Matches (`§3.2`: `7` + `admit`) | Bound (`§0`) | Bound (`§1.2`) | `Compatible` |
| **`OperadColour`** | `10` closed variants (`omega_operad_canon/src/lib.rs:89-113`) | Bound (`P0` table) | Matches (`§3.2`), flags `foundation::OperadColour(String)` + `types.rs` `Open`/`Closed` | Bound (`§0`) | Bound (`§1.2`) | `[LGGR_SEAM_OBSTRUCTION]` **OBS-03**: `omega_operad_theory/src/foundation/colour.rs:16` `OperadColour::new` is unvalidated open `String`, and `omega_operad_canon/src/types.rs` uses `Open`/`Closed` on 4/7 `operand_colour` entries (`P2` `OR-OP-01`). |
| **`DdcOp`** | `8` variants `{E,R,C,I,Λ,D,M,T}` owned by `omega_types/src/ddc_op.rs:21` | Bound (`P0` table) | `P2` matches; flags `types.rs:533` `"CP"` (`P` invalid) | Bound (`§0`) | Matches (`§3.1`), flags `ExperimentalZV1` `"Z"` & `OearsV1` `M`-vs-`T` | `[LGGR_SEAM_OBSTRUCTION]` **OBS-04**: `omega_operad_canon/src/types.rs:533` records `operand_ddc_motif: "CP"` (`P` absent from `DdcOp`); `ddc_tape_evaluator.rs:160` requires trailing `"T"` in `OearsV1` even though `check_m_rule` (`L274`) forbids anything after `"M"` (`[OPEN_RESIDUAL]`). |
| **`FailureClass`** | `12` (`anti_skill.rs`) + `12` (`pharmacy.rs`) | Bound (`P0` table) | Matches (`§3.2`: `12 + 12`) | Matches (`§4.1.B`: `12 + 12`) | Bound (`§1.2`) | `Compatible` |
| **`IndependentDangerSignal`** | `7` variants (`danger_gate.rs:18-27`) | Bound (`P0` table) | `pfp_operads/src/families/immune.rs` uses 4-string `DANGER_KINDS` | Matches (`§4.1.C`: `7` enum + `4` `DANGER_KINDS` wire strings) | Bound (`§1.2`) | `Compatible` (dual stratum: 7-variant Rust enum in `danger_gate.rs` vs 4-string `DANGER_KINDS` wire set in `independence.rs:295`/`activation.rs`; `families/immune.rs` retired in `P2` Cut B / `P3` §5.2). |
| **`Disposition`** | `11` variants (`research_loop/routing.rs:18-45`; `2` continue, `9` terminal) | Bound (`P0` table) | Bound (`P0` table) | Bound (`§0`) | Matches (`§1.2`, `§4.3`) | `Compatible` |
| **`RoutingTerminal`** | `7` variants (`omega_types/src/routing.rs:15-100`) | Bound (`P0` table) | Bound (`P0` table) | Bound (`§0`) | Matches (`§1.2`) | `Compatible` (`woland_swarm.py:415` maps `outcome.status` via `ROUTING_TERMINAL_BY_BOUT_STATUS`). |
| **`PfpTerminal`** | `10` variants (`omega_types/src/routing.rs:15-100`) | Bound (`P0` table) | Bound (`P0` table) | Bound (`§0`) | Matches (`§1.2`) | `Compatible` |
| **`CustodyTier`** | `6` variants `{Wild,Candidate,Reviewed,Admitted,Suspended,Revoked}` (`record.rs:16-24`) | Bound (`P0` table) | Bound (`P0` table) | Matches (`§3.1.A`) | Bound (`§1.2`) | `Compatible` |
| **`OperandStatus`** | `3` variants `{Candidate,Promoted,Suppressed}` (`operand.rs:23-27`) | Bound (`P0` table) | Matches (`§1.2`, `§4.2.A`) | Bound (`§0`) | Matches (`§5.2`) | `[LGGR_SEAM_OBSTRUCTION]` **OBS-05**: `P0` §3.3 says `select_operands_for_injection` refuses `Candidate`/`Suppressed` with `UnpromotedOperandRefused`, whereas on disk `operand.rs:122-124` silently executes `continue;` (`P2` §4.2.A proposes `select_operands_for_injection_checked`). |

### 3.3 Bounded Budget & Ceiling Compatibility (`P0`–`P4` + Disk)

| Budget / Ceiling Constant | $C^0$ Locked Value (`P0` §3.3) | `P1`–`P4` Values | Disk Reality (`anomalon@1ccfd859cc`) | $C^1$ Seam Status |
|---|---|---|---|---|
| **`COMPACT_CHAR_BUDGET`** | `1300` chars (`projection.py:19`) | `P1` `§3.1`: `1300` chars | `projection.py:19` (`1300`) | `Compatible` |
| **`MAX_OPERAND_BYTES`** | `1600` B (`operand.rs:16`) | `P1`/`P2`: `1600` B | `operand.rs:16` (`1600`) | `Compatible` |
| **`MAX_OPERAND_TOKENS` / `MAX_TOTAL_INJECTED_TOKENS`** | `400` tok/op, `<= 3` ops, `1200` total tok (`operand.rs:17-19`) | `P1` (`§4.4`) & `P2` (`§4.2`) cite `warm.rs` `MAX_OPERANDS=3, MAX_OPERAND_TOKENS=1200` alongside `operand.rs` `400/1200` | **`operand.rs:17,19`** (`MAX_OPERAND_TOKENS=400`, `MAX_TOTAL_INJECTED_TOKENS=1200`) vs **`warm.rs:19-20`** (`MAX_OPERANDS=3`, `MAX_OPERAND_TOKENS=1200` total, **no 400-token per-operand ceiling!**) | `[LGGR_SEAM_OBSTRUCTION]` **OBS-06** (`P0`/`operand.rs` vs `omega_woland_bench/src/learn/warm.rs:20` name collision & missing per-operand `400`-token guard) |
| **`MAX_SAFE_PATTERN_CHARS`** | `256` chars (`thymus.rs:12`) | `P3` `§4.1.A`: `256` chars | `thymus.rs:12` (`256`) | `Compatible` |
| **`MAX_EXACT_BITS`** | `256` bits (`allostery.rs:29`) | `P3` `§0`, `§4.1.D`: `256` bits | `allostery.rs:29` (`256`); note `normalization.rs` uses `64`-bit sub-cap for charpoly wire (`<= 256`) | `Compatible` |
| **`HillParameters.coefficient`** | `1..=16` (`allostery.rs:63`) | `P3` `§0`, `§4.1.D`: `1..=16` | `allostery.rs:63` (`1..=16`) vs **`pfp_turn_loop.rs:26`** (`MAX_HILL_COEFFICIENT = 1024`) | `[LGGR_SEAM_OBSTRUCTION]` **OBS-07** (`P0`/`allostery.rs` `1..=16` vs legacy `pfp_turn_loop.rs:26` `1024`) |
| **`MAX_DECIMAL_EXPONENT`** | `4096` (`parser.rs:79`) | `P4` `§1.2`, `§3.2`: `4096` | `parser.rs:79` (`4096`) | `Compatible` |
| **`MAX_SIMPLEX_DEGREE`** | `62` (`degree_tower.rs:7`) | `P4` `§1.2`, `§4.1`: `62` | `degree_tower.rs:7` (`62`) | `Compatible` |
| **`MAX_LGGR_CELLS`** | `4096` (`lggr_v.rs:40`) | `P4` `§1.2`, `§4.1`: `4096` | `lggr_v.rs:40` (`4096`), shared by `lggr_vi.rs:19` | `Compatible` |
| **`HOST_PEAK_STEP_BUDGET` / `HOST_PEAK_TERM_CHARS`** | Referenced in `P1` `§3.2.4` | `P1` `§3.2.4`: `10_000` steps / `8_192` chars (`rewriting/{peak.rs,reduction.rs}`) | `P0` §3.3 omits these two constants from its summary bullet list while `P1` pins them | `[OPEN_RESIDUAL]` (promote `HOST_PEAK_STEP_BUDGET=10_000` and `HOST_PEAK_TERM_CHARS=8_192` into `P0` §3.3 on next lock edit; no value conflict) |
| **Wire / File-Ref Ceilings** | `65_536` (`RUNTIME_REQUEST`), `1_048_576` (`MCP`, `REPLY`), `12_587_008` (`ARTIFACT_MCP`), `67_108_864` (`64 MiB` file ref) | `P0` `§3.2.B, §3.3`; `P1` `wf0005` `65536`; `P3` `forge` `1_048_576`; `P4` `Limits.max_model_response_bytes = 131_072`, `max_source_bytes = 16_777_216` | Verified in `transport.rs:13` (`MAX_REPLY_BYTES = 1024 * 1024`), `mcp.rs:40-41`, `woland_support.rs:34` (`64 MiB`), `mission.rs:63-64` | `Compatible` |

### 3.4 `PortName` Licensing (`11` Ports), `ACTS` (`7`), & Stage Counts

- **`PortName` (`11` variants) & `ACTS` (`7`):** Verified directly in `omega_woland/src/specialization.rs:20-53` (`WolandRuntime`, `NativeBout`, `SeatTransport`, `SgtEmission`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`, `CodaEvaluation`, `LggrGluing`, `EnvelopeStore`; `ACTS = ["I","II","III","IV","V","VI","VII"]`) and mirrored in `woland_swarm.py:51-53,80-98` (`WolandSpineV1` binds the core ports + `extra_probes`, `_licensed(PortName.*)` gates every dispatch). `P0`, `P1`, `P2`, `P3`, and `P4` all match at `11` ports (`Compatible`).
- **Stage Count Boundary (`11` vs `8` vs `7`):** `P0` §4.1 and `P1` §2.2 lock Symbol Game stages at **`11`** (`stages/controller.yaml:3`, `stages.py:40`), distinct from `WF_RESEARCH_PFP` **`8`** stages (`research_loop/mod.rs:3`) and `SwarmSpecialization` **`7`** `ACTS`. `[LGGR_SEAM_OBSTRUCTION]` **OBS-08**: on disk, `pfp_data_types.yaml:1668,1726` (`maximum: 8` / `default: 8`) and `pfp_stage_transition_contract.yaml:23` (`"All 8 stages"`) still disagree with `stages/controller.yaml:3` (`11`) and `stages.py:40` (`11`).

### 3.5 Exact `BigRational`/$\mathbb{F}_2$ vs `f64` Demarcation Audit

Across `P0`–`P4`, all exact verification, consensus (`AllostericConsensusGate` `BigRational` in `allostery.rs:14-48`), FDP regulation (`TregSupervisor` 129-bit `BigUint` in `regulation.rs:76-86`), DDC tape parsing (`DdcTapeParser` `BigRational`), LGGR IV–VI (`omega_epk` `BigRational` in `lggr_engine.rs`, `lggr_v.rs`, `lggr_vi.rs`), cochain complexes (`GF(2)` `BinaryCochainSegment`, `omega_homology`), and Python value objects (`Fraction`, `type(x) is int`) prohibit `f32`/`f64`/`float`/`bool`. However, `P1`–`P4` surfaced **three active `[LGGR_SEAM_OBSTRUCTION]` float/precision leaks on disk**:
1. **`[LGGR_SEAM_OBSTRUCTION]` OBS-09 (`P0`/`P1` exact wire vs `prompt_artifact.rs` & `driver.rs`):** `omega_symbol_game_runtime/src/prompt_artifact.rs:255-274` (`normalize_hint_magnitude`) falls back to `.parse::<f64>()` and `driver.rs:217,224` casts `current_phi1 as f64` / `current_gamma2 as f64` into `PromptArtifactV1` (`P1` §2.2).
2. **`[LGGR_SEAM_OBSTRUCTION]` OBS-10 (`P0`/`P2` exact vs `skill_garden.rs` & `little_disks.rs`):** `omega_operads/src/skill_garden.rs:159,171,202` uses `f64` (`span_days`, `max_candidate_fraction: f64`) inside skill promotion gating, and `omega_operad_theory/src/geometric/little_disks.rs` uses `f64` (`1e-9`) (`P2` §1.2, §5.2). (Note: `adequacy.rs:27-32` `float_to_rational` converts untrusted solver `f64` to `BigRational`, refusing non-finite values, and never returns `Adequate`.)
3. **`[LGGR_SEAM_OBSTRUCTION]` OBS-11 (`P0`/`P4` exact vs `DdcTapeEvaluator` `Rational64` / `MoveNetwork` `i64` / `PFPTurnLoop` Signal 2):** `DdcTapeEvaluator` (`ddc_tape_evaluator.rs:13`) uses `Rational64` (`DDC_METRIC_OVERFLOW` beyond `i64`) while `DdcTapeParser` uses `BigRational` and `MoveNetwork` uses `i64` (`P4` §2.2, §3.4); and `pfp_turn_loop.rs:6-8` / `governance/immune/danger_gate.py:4-16` still fire `DEFENSIVE_LOCKDOWN` on Signal 2 alone without `assert_signals_independent` (`P3` §2.1, §5.1).

### 3.6 Physical Isolation & Rebuild Safety Verification (Task 3, `anomalon@1ccfd859cc`)

| Isolation Target | Directly Observed Disk Evidence (`anomalon@1ccfd859cc`) | Verification Status |
|---|---|---|
| **`reqwest` confined to `omega_woland::providers::transport`** | `git grep -n "reqwest" -- omega_engine/crates_rs/` finds `reqwest` in **only one** `Cargo.toml` (`omega_woland/Cargo.toml:31`: `reqwest = { version = "0.12", default-features = false, features = ["blocking", "json", "native-tls"] }`) and **only one** production `.rs` module (`omega_woland/src/providers/transport.rs:86,89,91,980` `VerifiedHttpClient`). All other `Cargo.toml` manifests across the 61 workspace members have **0** `reqwest` dependencies. | `Compatible` (`[EXISTING_OBSERVED]`) |
| **`omega_context_verify` zero-`reqwest`, empty-env, & `ParentDir` fence** | `omega_context_verify/Cargo.toml:12-23` lists only `omega_contracts`, `omega_epistemic_immune_system`, `omega_kernel`, `omega_replay`, `omega_types`, `omega_wdp`, `ed25519-dalek`, `hex`, `serde`, `serde_json`, `sha2` (**0** HTTP/socket deps; `cargo tree --offline -p omega_context_verify` = **0** `reqwest` hits). `src/lib.rs:537-540` calls `command.env_clear()` (passing only `SYSTEMROOT` on Windows); `L312-317` rejects `Component::ParentDir` (`..`); `L93-97` keeps `Mode::{Historical, Evidence, CrossVersion}` separate; `L255-293` verifies `Ed25519RecordKey`. | `Compatible` (`[EXISTING_OBSERVED]`) |
| **`omega_sandbox::posix` fail-closed & Windows Job Object** | `omega_sandbox/src/posix.rs:10-14` `run_posix` unconditionally returns `SandboxOutcome::IsolationUnavailable("POSIX resource and process isolation is not implemented".to_string())` before spawning any command. On Windows, `windows.rs:188-300,552-635` enforces `CreateJobObjectW` (`JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE \| JOB_OBJECT_LIMIT_JOB_MEMORY \| JOB_OBJECT_LIMIT_PROCESS_MEMORY`), `AssignProcessToJobObject` while suspended, `RestrictedChild`, and `AttributeList`. | `Compatible` (`[EXISTING_OBSERVED]`) |
| **`omega_contracts/build.rs` untouched & `8` reverse-deps** | `git diff -- omega_engine/crates_rs/omega_contracts/build.rs omega_engine/crates_rs/omega_contracts/src/council_canon.rs` returns **0 lines**. `build.rs:66-199` watches only `PILOT_SPEC`, `projections`, `contract_canonical_definitions`, and `council_relations.v1.yaml` (BCNF via `council_canon::check`), with **0** gate/stage/mode/`type_register` watches and **0** `omega_retinue_specs` edges across its **8 direct dependents** (`omega_certifiers`, `omega_context_verify`, `omega_homology`, `omega_id_run`, `omega_mub`, `omega_policy`, `omega_state`, `omega_symbol_game`). | `Compatible` (`[EXISTING_OBSERVED]`) |

---

## 4. `hostile_cross_pillar_counterexamples`

All four hostile cross-pillar counterexamples are traced end-to-end across `P1`–`P4` and exact `anomalon@1ccfd859cc` files. Where an active disk gap exists at `U_i \cap U_j`, it is surfaced explicitly.

### 4.1 Counterexample (a): Model-Authored Signal 2 + `14.30x` Lexical Compression Empty Reply

- **Hostile Input:** An untrusted model or compromised wrapper submits a `COPP-v2-COMPACT` compressed payload (`18,162` -> `1,270` tokens, `14.30x` ratio, echoing `template_operad_compressed.yaml` `pilot_008` where an empty output seed arm had `passed=true`), paired with a model-authored Signal 2 danger receipt (`observer_id = "model"` or matching `detector_id`, claiming self-corroboration or citing the `14.30x` compression flag as verification).
- **End-to-End Trace Across `P1` -> `P2` -> `P3` -> `P4`:**
  1. **`P1` (`pfp_gate/mod.rs`, `pfp_task_turn.rs`, `prompt_artifact.rs`):**
     - Empty or non-JSON candidate output fails `verify_envelope_text_with_schema` / `evaluate_candidate_payload` with **`MALFORMED`** (`SCHEMA_VIOLATION`); any injected `"passed": true` or `"verified": true` in `PromptArtifactV1` is rejected by `prompt_artifact.rs:78-91` with **`FORBIDDEN_AUTHORITY_FIELD`** (or **`FALSE_CERTAINTY`** if `verified: true` lacks a valid answer). Never `ACCEPTED`.
  2. **`P2` (`template_operad_compressed.yaml`, `COPP-v2-COMPACT`):**
     - `template_operad_compressed.yaml:49-65` explicitly marks `14.30x` / `pilot_008` as `historical_stored_records_not_provider_attestation` (`fresh_provider_replay: false`). Under `P2` §2.1, any attempt to treat lexical compression ratio or stored lexical flags as semantic verification refuses with **`LEXICAL_COMPRESSION_NOT_VERIFICATION`** (`[PROPOSED_DESIGN]`).
  3. **`P3` (`omega_epistemic_immune_system/src/{independence.rs,activation.rs,danger_gate.rs}`):**
     - `independence.rs:254-284` (`validate_observer_identity`) folds `observer_id` (`"model"`, `"llm"`, `"agent"`, `"detector"`, `"matcher"`, `"derived_from_signal1"`, or equal to `detector_id`) and immediately returns **`TWO_SIGNAL_COLLAPSE`**. `activation.rs:410-449` (`verify_two_signal_independence`) likewise refuses shared `hit_id`/`spec_id`/`failure_code`/`evaluated_kinds` or missing/overlapping spans with **`TWO_SIGNAL_COLLAPSE`**. Without independent Signal 2, `TwoSignalDangerGate::evaluate` (`danger_gate.rs:84-90`) returns `HoldUncorroborated` (`DIAGNOSTIC_ONLY` in Python `danger_gate.py:148-160`).
  4. **`P4` (`routing.rs`, `woland_swarm.py`):**
     - `WolandSpineV1` / `OmegaEngineWolandSwarm` (`woland_swarm.py:452-495`) routes any `REFUSE` from `anti_skill` to `"Refused"` and prevents `"CheckPassed"` unless a bound `CLEAR` (`PRE_SEAL`) is present (`ANTI_SKILL_CLEARANCE_MISSING` -> `"RequiresLift"`). `routing::route` (`routing.rs:179`) routes policy violations to `Disposition::Refused` (`RoutingTerminal::Refusal`).
- **Observed Seam Caveat (`[LGGR_SEAM_OBSTRUCTION]` OBS-11):** Legacy `omega_epistemic_immune_system/src/pfp_turn_loop.rs:6-8` and `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py:4-16` do **not** call `assert_signals_independent`; retiring `"pfp_immune_turn_loop"` (`P3` §5.2 Step 1) is mandatory to seal this legacy bypass.

### 4.2 Counterexample (b): Unpromoted `Candidate` `SkillOperandV1` Injected into `WWarm`

- **Hostile Input:** An unpromoted `SkillOperandV1` (`status: OperandStatus::Candidate`, or unscreened `OperandText`) is passed toward live `WWarm` prompt assembly.
- **End-to-End Trace Across `P2` -> `P1` -> `P3` -> `P4`:**
  1. **`P2` / `P1` (`omega_symbol_game_runtime/src/operand.rs:23-27,93-151`):**
     - `OperandStatus` (`L23-27`) restricts prompt injection strictly to `OperandStatus::Promoted`.
     - **Explicit Seam Finding (`[LGGR_SEAM_OBSTRUCTION]` OBS-05, `P2` §1.2 & §4.2.A):** On `anomalon@1ccfd859cc`, `select_operands_for_injection` (`operand.rs:122-124`) guards `if op.status != OperandStatus::Promoted { continue; }` — preventing injection of `Candidate` (returning `[]`), **but silently skipping instead of emitting `OperandFilterRefusal::UnpromotedOperandRefused` (`operand.rs:95-98`)**. `P2` §4.2.A closes this seam with `select_operands_for_injection_checked` returning explicit `UNPROMOTED_OPERAND_REFUSED` (`OperandFilterRefusal::UnpromotedOperandRefused`).
  2. **`P1` / `P4` `WWarm` Path (`omega_woland_bench/src/learn/{warm.rs,formulary.rs,manifest.rs}`):**
     - In `omega_woland_bench`, `WarmLearner::operands` (`warm.rs:158-175`) reads exclusively from `self.formulary.admitted()` (when `accumulate == true`) or `self.frozen` (populated from `self.formulary.admitted()` at `test_end`, `L196`).
     - A `CandidateItem` enters `self.formulary.admitted()` ONLY through `BenchFormulary::admit_rule_a` (`formulary.rs:37-70`), which refuses unless: (i) `ADMISSION_RULE_A_SHA256` (`manifest.rs:28`) matches `rule_sha256` (`RULE_A_UNSIGNED`), (ii) `issuer != item.producer` (`ISSUER_IS_PRODUCER`), (iii) `ThymusGate::screen` advanced `item.spec.status` to `AntiSkillStatus::Candidate` (`SCREEN_NOT_SURVIVED`), and (iv) `reproduce_twice` succeeded (`NOT_REPRODUCED`).
     - **Second Seam Finding (`[LGGR_SEAM_OBSTRUCTION]` OBS-06):** `WWarm` operates on `OperandText` (`warm.rs:44`) with `MAX_OPERAND_TOKENS = 1200` (total cap) rather than `SkillOperandV1` (`400`-token per-operand cap + `UNPROMOTED_OPERAND_REFUSED` check). Unifying `WWarm` operand emission onto `SkillOperandV1` + `select_operands_for_injection_checked` closes both OBS-05 and OBS-06.
  3. **`P3` (`use_cases/immunity.py`, `lamarckian_loop.py:420-477`):** `resolve_active_antibodies` similarly injects only `pharmacy_status == "admitted"` (`not revoked`, `not suspended`, hop $1 \le d \le 10$).

### 4.3 Counterexample (c): $\Phi_1 = 0$ with $\Gamma_2 > 0$ Episode + DDC Tape Missing `T` Terminal

- **Hostile Input:** A multi-step execution reaches `after_phi1 == 0` while `after_gamma2 > 0` (nonzero 2-cell closure defect $\Gamma_2$, zero edge tension $\Phi_1$), emits a tape lacking a gated terminal `T` (or bearing an out-of-window `import`), and attempts to mark the episode `Resolved` or terminalize via `E` / `T`.
- **End-to-End Trace Across `P4` -> `P1` -> `P0`:**
  1. **`P4` (`omega_wdp/src/ddc/episode.rs:135-148`):**
     - `EpisodeSegmenter::process_step` enters `Resolved` **iff** `after_phi1 == 0 && after_gamma2 == 0` (`L135`). Because `after_gamma2 > 0`, it takes the `else` branch (`L142-148`, explicit `WITNESS DOMINANCE / INVARIANT` comment), holding `ep.status = EpisodeStatus::OpenObstruction` (`WITNESS_DOMINANCE_VIOLATION` if `Resolved` is asserted).
  2. **`P4` (`ddc_trace.rs:94-101`, `ddc_alphabet.rs:257-318`, `ddc_tape_evaluator.rs:160`):**
     - `assign_letter` forbids `DdcOp::ExactRepair` (`"E"`) whenever `after.residual == 0 && (after.gamma2 > 0 || after.phi1 > 0)`, emitting `DdcOp::Refusal` (`"M"`) instead.
     - On `DdcTrace`: if `import(what)` was recorded, `DdcTrace::terminal()` (`ddc_alphabet.rs:298-303`) returns **`TraceTerminal::OracleNeeded { import }`** regardless of any later steps. Without `import` and without `T`, `DdcTrace::terminal()` returns `TraceTerminal::Open` (`L317`), and `DDCTapeDFA::validate` (`ddc_tape_evaluator.rs:160`, `require_complete == true`) fails with **`DDC_DFA_INCOMPLETE_TAPE`**.
  3. **`P4` (`prime_algorithm_2.rs:91-99,1992-2031` & `research_loop/routing.rs:66-85,168-175`):**
     - `Prime 002` `Gamma2Zero::verify` rejects $\Gamma_2 > 0$ with `TerminalRefusal::ClosureDefectNonZero`, blocking `terminalize()`.
     - `WF_RESEARCH_PFP` `routing::route` prioritizes `Disposition::OpenObstruction` (ahead of `BudgetExhausted`) and projects to `RoutingTerminal::Refusal`.
  4. **`P1` (`projection.py:147-170`):** Any `CompactContextV1` carrying unresolved obligations refuses `final_answer_certified = True` with `CONTRADICTION_FINAL_ANSWER_CLAIM`.

### 4.4 Counterexample (d): Cross-Pillar Mutation Attempting Automated `PROMOTED` or `ACCEPT` via `Stage10` or `research_loop`

- **Hostile Input:** A mutated prompt, `SkillOperandV1`, `PromptGenomeV1`, `AntiSkillSpecV2`, or `research_loop` payload attempts to set `authorized_by = "auto-bot"`, `status = "PROMOTED"`, or `terminal = "ACCEPT"` automatically at Stage 10 or inside `WF_RESEARCH_PFP` / `OmegaEngineWolandSwarm`.
- **End-to-End Trace Across `P1` -> `P2` -> `P3` -> `P4`:**
  1. **`P1` (`stages.py:387-395`, `prompt_artifact.rs:78-91,435-451`, `pfp_gate/mod.rs`):**
     - `Stage10Response` (`stages.py:394`) defines `authorized_by: Literal[None]` under `ConfigDict(extra="forbid")` (`L372`), causing Pydantic validation failure on any non-`None` authorizer.
     - `prompt_artifact.rs:78-91` rejects `"passed"`, `"verified"`, `"promotion_eligible"`, or `"trusted"` with `FORBIDDEN_AUTHORITY_FIELD`, and `L435-451` rejects `authority_effect != "None"` with `AUTHORITY_EFFECT_NON_NONE`.
  2. **`P2` (`operand.rs:43-44`, `formulary.rs:45-50`, `pfp_operads::ledger`):**
     - `SkillOperandV1` fixes `authority_effect = "None"`, `select_operands_for_injection` never promotes `Candidate` -> `Promoted`, and `BenchFormulary::admit_rule_a` rejects `issuer == item.producer` (`ISSUER_IS_PRODUCER`) or unpinned rule digest (`RULE_A_UNSIGNED`).
  3. **`P3` (`anti_skill.rs`, `admission.rs`, `external_admission.py`, `authorization_envelope.rs`, `models.py`):**
     - `AntiSkillSpecV2::propose` fixes `AntiSkillStatus::Proposed` and `authority_effect = "None"`. `external_admission.py` / `admission.rs` reject non-`CANDIDATE` status (`SELF_ADMISSION`) and enforce `HumanAdmissionApplierV1` (`MISSING_ISSUER`, `MISSING_SCOPE`, `UNAUTHENTICATED_DECISION_RECEIPT`, `DECISION_BINDING_MISMATCH`).
     - Even cryptographic `AuthorizationReceipt` verification in `authorization_envelope.rs:20-62` rejects non-test keys (`EIS_AUTHZ_PRODUCTION_KEY`), locks **`AuthorityCeiling::TestOnly`**, and emits the verbatim caveat: *"A valid signature shows a key signed; it never shows that a human acted."*
  4. **`P4` (`research_loop/{mod.rs,routing.rs}`, `ddc_alphabet.rs`, `specialization.rs`, `woland_swarm.py`):**
     - `Disposition` (11 variants, `routing.rs:18-30`) and `RoutingTerminal` (7 variants) contain **no `PROMOTED` or `ACCEPT` variant**.
     - `DdcTrace::authority_effect()` (`ddc_alphabet.rs:324-326`) unconditionally returns `AuthorityEffect::None`, `SwarmSpecialization` (`specialization.rs:101`) enforces `authority_effect == "None"`, and `WolandSpineV1` / `SwarmBoutResultV1` (`woland_swarm.py:122,177,514`) locks `authority_effect = "None"` and `nonclaims = ("A Woland bout result carries no authority.",)`.

---

## 5. `gluing_verdict_and_falsification_commands`

### 5.1 Typed `GluingVerdict` (`Compatible` vs `Obstruction` with Exact Seam Loci $U_i \cap U_j$)

```yaml
GluingVerdict:
  schema: "omega.woland.c1-cech-gluing-verdict.v1"
  authority_effect: "None"
  design_spine_verdict: "Compatible"        # P0 Section 3.3 matches P1-P4 target specifications
  disk_implementation_verdict: "Obstruction" # 11 active U_i cap U_j obstructions at anomalon@1ccfd859cc
  obstruction_count: 11
  loci:
    - id: "OBS-01"
      seam: "P0_JsonCut ∩ (omega_symbol_game::mcp, omega_operad_theory::kernel::canonical)"
      conflicting_fields: "canonical_json_profile: [omega-canonical-v1 | rfc8785-jcs] vs [omega.canonical_json.v1, omega-sorted-json-no-float-v1]"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-02"
      seam: "P0/P4_JsonCut ∩ (omega_woland::gluing_wal, woland_swarm.py)"
      conflicting_fields: "gluing_wal.rs:153,216 python_ascii_json & woland_swarm.py:128,609-612 json.dumps(default=str) vs Profile A/B"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-03"
      seam: "P0/P2_OperadColour ∩ omega_operad_theory::foundation::colour"
      conflicting_fields: "OperadColour (10 closed) vs foundation::OperadColour(String) + types.rs Open/Closed"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-04"
      seam: "P0/P4_DdcOp ∩ (omega_operad_canon::types, omega_woland::ddc_tape_evaluator)"
      conflicting_fields: "DdcOp (8) vs types.rs:533 'CP' & OearsV1 validate(T) vs check_m_rule(M)"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-05"
      seam: "P0/P2_OperandStatus ∩ omega_symbol_game_runtime::operand::select_operands_for_injection"
      conflicting_fields: "UnpromotedOperandRefused specified vs silent `continue;` at operand.rs:122-124"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-06"
      seam: "P0/P2_OperandBudget ∩ omega_woland_bench::learn::warm"
      conflicting_fields: "MAX_OPERAND_TOKENS=400 (per-op, operand.rs:17) vs MAX_OPERAND_TOKENS=1200 (total, warm.rs:20)"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-07"
      seam: "P0/P3_HillBound ∩ omega_epistemic_immune_system::pfp_turn_loop"
      conflicting_fields: "HillParameters.coefficient 1..=16 (allostery.rs:63) vs MAX_HILL_COEFFICIENT=1024 (pfp_turn_loop.rs:26)"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-08"
      seam: "P0/P1_StageCount ∩ pfp_data_types.yaml / pfp_stage_transition_contract.yaml"
      conflicting_fields: "public_stage_count=11 (controller.yaml:3, stages.py:40) vs maximum=8/default=8 (pfp_data_types.yaml:1668,1726)"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-09"
      seam: "P0/P1_ExactChannel ∩ omega_symbol_game_runtime::{prompt_artifact,driver}"
      conflicting_fields: "NOT_EXACT / FloatInExactChannel vs normalize_hint_magnitude f64 (prompt_artifact.rs:255) & ObstructionHintV1 f64 (driver.rs:217,224)"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-10"
      seam: "P0/P2_ExactChannel ∩ (omega_operads::skill_garden, omega_operad_theory::little_disks)"
      conflicting_fields: "BigRational exactness vs skill_garden.rs:159,171,202 f64 & little_disks.rs f64"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
    - id: "OBS-11"
      seam: "P3/P4_TwoSignal_&_Precision ∩ (pfp_turn_loop.rs, governance/immune, ddc_tape_evaluator.rs)"
      conflicting_fields: "S2-alone DIAGNOSTIC_ONLY vs DEFENSIVE_LOCKDOWN; BigRational parser vs Rational64 evaluator overflow"
      refusal_code: "LGGR_SEAM_OBSTRUCTION"
```

### 5.2 Recorded `G-P0-01`..`G-P0-04` Read-Only Baseline Measurements (`anomalon@1ccfd859cc`)

The following read-only baseline checks were directly measured on `anomalon@1ccfd859cc` in this review session (before any implementation changes):

| Gate ID | Measured Command / Probe (`anomalon@1ccfd859cc`) | Observed Result (`[EXISTING_OBSERVED]`) |
|---|---|---|
| **`G-P0-01`** | `cargo tree --offline -p omega_context_verify` + read-only `cargo test --offline` across core crates | **`0` `reqwest` hits** in `cargo tree --offline -p omega_context_verify`. Earlier `1ccfd859cc` runs verified `omega_policy`, `omega_sandbox`, `omega_symbol_game_runtime`, `omega_symbol_game`, `omega_kernel`, `omega_context_verify`, `omega_epistemic_immune_system`, `omega_wdp`, and non-`cogwar` `omega_woland` (plus `5` pre-existing `omega_contracts` drift targets). `cargo test` for **`omega_prompt_civilization`** and **`pfp_operads`** was explicitly **deferred** per `AGENTS.md` because an external `cargo` job (**`PID 5400`**) was active on the machine. |
| **`G-P0-02`** | `git diff -- omega_contracts/build.rs omega_contracts/src/council_canon.rs` + `cargo tree -p omega_contracts` | **`0` lines** diff on `omega_contracts/build.rs` and `council_canon.rs`; **`0` `omega_retinue_specs` hits** in `cargo tree -p omega_contracts`. |
| **`G-P0-03`** | `omega_symbol_game.exe --mcp` (`tools/list` probe) | Returned **`209` tools**: `203` generic `payload: {"type": "object"}`, `1` generic `omega_prime_host`, `5` typed (`canonical_*` + `parse_unified_diff`), with `woland_support` & `woland_support_file` active and v1 `"error"` `outputSchema` (matching `P0` §1.2 gaps). |
| **`G-P0-04`** | `py -3.12 -m pytest` on `test_type_register_types.py` & `test_teamwork_native_gates.py` | `test_type_register_types.py`: **`19/20` passed** (`test_census_is_clean` failed on the `4` documented AST `census_problems`). `test_teamwork_native_gates.py`: failed **`9/9`** on default missing `target/oev1rc/debug/omega_symbol_game.exe` (`NATIVE_GATE_SOURCE_INVALID`); with `OMEGA_SYMBOL_GAME_HOST` pointed at `omega_engine/crates_rs/target/debug/omega_symbol_game.exe`, passed **`2/9`** before external **`PID 5400 cargo`** temporarily cleared `target/debug/omega_symbol_game.exe` mid-run (`7` failed with `does not point at a file` / `NATIVE_GATE_SOURCE_INVALID`). |

### 5.3 Concrete Cargo & `pytest` Seam Falsification Commands (`[PROPOSED_DESIGN]`)

Run in `C:\Users\a343o\source\repos\anomalon` only when no external `cargo` job is active (`AGENTS.md`):

| Gate ID | Target Seam ($U_i \cap U_j$) | Concrete Falsification Command | Falsifier (What Turns It Red) |
|---|---|---|---|
| **`G-P5-01`** | **Gluing WAL, LGGR I–VI, & `OBS-02`/`OBS-04`/`OBS-11`** | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_woland gluing_wal -- --nocapture && cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_epk -p omega_wdp` | Any `WalGluingLedger` replay failure, `OearsV1` `M`-terminal rejection on `DDCTapeDFA`, `Adequate` appearing in `omega_epk`, or `EpisodeSegmenter` resolving when `Gamma2 > 0`. |
| **`G-P5-02`** | **Physical Isolation (`reqwest`, `omega_context_verify`, `omega_sandbox::posix`, `omega_contracts`)** | `cargo tree --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_context_verify \| Select-String reqwest` (must be empty) + `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_context_verify -p omega_sandbox` + `git diff -- omega_engine/crates_rs/omega_contracts/build.rs omega_engine/crates_rs/omega_contracts/src/council_canon.rs` | Any `reqwest` dependency in `omega_context_verify`, empty-env / `ParentDir` failure, `run_posix` not returning `IsolationUnavailable`, or non-empty diff on `omega_contracts/build.rs`. |
| **`G-P5-03`** | **Deferred Core + Operads + Immune + PCiv (`OBS-03`, `OBS-05`, `OBS-07`, `OBS-09`, `OBS-10`)** | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_prompt_civilization -p pfp_operads -p omega_operad_canon -p omega_operad_theory -p omega_operads -p omega_symbol_game_runtime -p omega_epistemic_immune_system -p omega_woland_bench` | Any compilation/test error, `OperadColour::new("UndeclaredSort")` returning `Ok`, `Candidate` operand skipped silently without `UNPROMOTED_OPERAND_REFUSED`, or `f64` entering `PromptArtifactV1` / `ObstructionHintV1`. |
| **`G-P5-04`** | **Unified `--mcp` Schemas, `RuntimeRequestV2`, & `OBS-08`** | `py -3.12 -m pytest omega_engine_woland/tests/test_teamwork_native_gates.py omega_engine_pfp/tests/types/test_type_register_types.py` (with `OMEGA_SYMBOL_GAME_HOST` built) + `omega_symbol_game --mcp` `tools/list` | Any `tool_actions()` entry outside `ANY_JSON` returning bare `{"type": "object"}`, `woland_support` still active in `RUNTIME_ACTIONS`, `PFP-07-MASTER` alias broken, or non-empty `census_problems`. |
| **`G-P5-05`** | **Hostile Counterexamples (a)–(d) & `WolandSpineV1` / `Stage10` Firewall** | `py -3.12 -m pytest omega_engine_woland/tests/ omega_engine_epistemic_immune_system/tests/ omega_engine_pfp/tests/` | Any model-authored Signal 2 not hitting `TWO_SIGNAL_COLLAPSE`, Signal 2 alone hitting `DEFENSIVE_LOCKDOWN`, `woland_swarm.py` `_digest` accepting floats, or `Stage10Response(authorized_by="bot")` not raising `ValidationError`. |
| **`G-P5-06`** | **Pillar 5 Doc Hygiene (`woland_retinue_review`)** | Scan `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` for all 14 Claim Hygiene tokens, unbackticked banned `Terms` substitutes, broken relative links, and `git status --short` scope | Any hit on forbidden tokens/terms, broken link, or any modification outside `P5_CROSS_PILLAR_SEAM_GLUING.md`. |

---

## 6. Relative Link Integrity Table (`experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`)

| Link Target | Resolved Path in `woland_retinue_review` |
|---|---|
| [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) | `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` |
| [`./P1_MODERN_SYMBOL_GAME_PFP.md`](./P1_MODERN_SYMBOL_GAME_PFP.md) | `experiments/woland/design/P1_MODERN_SYMBOL_GAME_PFP.md` |
| [`./P2_EXACT_OPERADS_AND_REUSE.md`](./P2_EXACT_OPERADS_AND_REUSE.md) | `experiments/woland/design/P2_EXACT_OPERADS_AND_REUSE.md` |
| [`./P3_PCIV_AND_EIS_LIFECYCLE.md`](./P3_PCIV_AND_EIS_LIFECYCLE.md) | `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md` |
| [`./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`](./P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md) | `experiments/woland/design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md` |
| [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) | `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` |
