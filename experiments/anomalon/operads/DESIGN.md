# Moscow Component Design: Coloured Operads (`operads` / `omega_engine_operads`)

> **Canonical Consolidation Pointer:** The single canonical documentation hub for Moscow and Woland swarm operads is [`../moscow/operads/README.md`](../moscow/operads/README.md) (see also the canonical operads paper at [`../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md)). This Phase 1/2 component design document and `contracts.py` remain preserved in place.

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This design specification has force only on its declared inspection **terms**:

- **`holds_on`:** Direct read-only inspection of:
  - `experiments/pfp/operads/`, `experiments/pfp/docs/05_EXPANSION_PLAN_OPERADS.md`, `experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md`, `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/pfp/pfp_core/workflow_families/`, `experiments/pfp/plans/01_operads_v0_to_v1rc_7day_plan.md`, `experiments/pfp/plans/rust_ownership_ruling_2026-11-16.md`, `experiments/pfp/plans/funnel_survivor_replay.md`, and `experiments/pfp/pfp_data/` in `c:\Users\a343o\source\repos\omega_codex_1`;
  - `experiments/woland/design/02_EXACT_OPERADS_AND_REUSE.md`, `experiments/woland/design/P2_EXACT_OPERADS_AND_REUSE.md`, `experiments/woland/design/P0_SHARED_SPINE_LOCK.md`, `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`, and `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md`;
  - Live `code/rust/Cargo.toml`, `code/rust/protocol/operad_canon/`, `code/rust/protocol/operads/`, `code/rust/protocol/pfp_operads/`, `code/rust/protocol/obstruction_transfer/`, `code/rust/math/operad_theory/`, and `code/rust/runtime/symbol_host_runtime/` (`operad.rs`, `operand.rs`) in `omega_codex_1`;
  - `education/anomalon/002_oeop/` (renamed from `education/0_anomalon_repo/008_oeop/` `[HISTORICAL_PATH_MOVED]` and earlier `education/9_omega_engine_documentation/` `[HISTORICAL_PATH_MOVED]`);
  - External Anomalon repository `C:\Users\a343o\source\repos\anomalon\` (`1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`): `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\rust_host\ffi.py`, and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\`.
- **`supplies_terms`:** Component boundary definition, Three-World reconciliation (`experiments/pfp/` World A vs live `code/rust/` World B vs `C:\Users\a343o\source\repos\anomalon\` World C), three-stratum colour/operation typing, `RustOperadHost` and `pfp_operad` hosting contracts, bounded `SkillOperandV1` injection, `OperationalWorkflowQuotient`, `AntiSkillSpecV2` four-stage gates, compiler surfaces, retained negative controls, and open human decisions `OP-DEC-01` through `OP-DEC-06`.
- **`Receipt`:** Every operational verdict, parity check, or replay claim requires a machine-checked `Receipt` emitted by compiled Rust or verified test runners over finite inputs. Prose carries zero enforcement or promotion authority (`AuthorityEffect: None`).

---

## 1. Component Role in "Moscow"

Within the Moscow architecture, **`operads`** (`C:\Users\a343o\source\repos\anomalon\omega_engine_operads\`, `experiments/pfp/operads/`, and `code/rust/protocol/operad_canon/`, `code/rust/protocol/operads/`, `code/rust/protocol/pfp_operads/`, `code/rust/protocol/obstruction_transfer/`, `code/rust/math/operad_theory/`) provides the **typed planar multi-sorted algebraic backbone** for composing skills, prompt spans, workflow stages, anti-skill predicates, and DDC repair traces without granting execution or promotion authority.

Key architectural boundaries:

1. **Typed Composition vs. Authority:** Operadic grafting ($\circ_i$), tree normalization, and workflow quotienting emit deterministic structures and SHA-256 digests (`AuthorityEffect: None`); human promotion authority stays external behind `Stage10Response.authorized_by: Literal[None]` and human sign-off (`HumanAntiSkillAdmissionDecisionV1`).
2. **Real-Time Read-Only Injection vs. Longitudinal Learning:** Live turns may read only pre-promoted `SkillOperandV1` (`OperandStatus::Promoted`, bounded at `<= 3` operands / `1200` tokens / `1600` bytes) and ledger-pinned rules (`pfp_operads::loading::load`), while failure mining, workflow quotienting (`OperationalWorkflowQuotient`), and skill-garden nomination (`skill_garden`) occur strictly off-turn.
3. **Educational Provenance:** Canonical OEOP curriculum and atlas materials reside at `education/anomalon/002_oeop/` (`README.md`, `00_index.md`, `00_current_source_map.md`, `lean4/WasOperads.lean`, `atlas/`, `levels/`), relocated from the historical `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]` tree cited in earlier `experiments/pfp/docs/` drafts.

---

## 2. Three-World Reconciliation (`experiments/pfp/` vs `code/rust/` vs `anomalon`)

| Dimension | World A — `experiments/pfp/` (`omega_codex_1`) | World B — Live `code/rust/` (`omega_codex_1`) | World C — Sibling `C:\Users\a343o\source\repos\anomalon\` |
| --- | --- | --- | --- |
| **Core Directory / Package** | `experiments/pfp/operads/` (`2,190` files, dual-origin overlay) + `experiments/pfp/pfp_core/workflow_families/` (`31` files, `48` families) | `code/rust/protocol/operad_canon/` (`6` `.rs`), `code/rust/protocol/operads/` (`26` `.rs`), `code/rust/protocol/pfp_operads/` (`149` `.rs`, `42` `wf*` modules), `code/rust/protocol/obstruction_transfer/` (`3` `.rs`), `code/rust/math/operad_theory/` | `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\` + Rust crates `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_operad_canon\`, `omega_operad_theory\`, `omega_operads\`, `pfp_operads\`, `omega_symbol_game_runtime\`, `omega_woland_bench\` |
| **Dual-Origin Structure (`experiments/pfp/operads/`)** | **Overlay (a) `omega_codex` `v0.0` `C_10` kernel:** `experiments/pfp/operads/lean4/PfpOperads.lean` (`52` public theorems, Lean `4.33.0`, `import Init` only, `0` `sorry`), `experiments/pfp/operads/code/pfp_operads/` (`11` pure-stdlib Python modules, `0` floats), `experiments/pfp/operads/code/tests/parity_vectors.json`, and isolated `experiments/pfp/operads/code/rust/Cargo.toml` (`#![forbid(unsafe_code)]`, `0` external deps).<br>**Overlay (b) deposited `proposal_fidelity_protocol_pfp` tree:** `experiments/pfp/operads/skills/` (`573`), `experiments/pfp/operads/patterns/` (`198`), `experiments/pfp/operads/receipts/` (`622`), `experiments/pfp/operads/skill_operad/` (`119`), `experiments/pfp/operads/domain/` (`75`), `experiments/pfp/operads/catalog/` (`53`), `experiments/pfp/operads/operads_redesign.md`, `experiments/pfp/operads/PFP_HOST_AGENTS.md`. | Isolated from `experiments/pfp/operads/code/rust/Cargo.toml` and `experiments/pfp/code/rust/Cargo.toml`. Live `code/rust/Cargo.toml` hosts evolved `omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads`, `omega_obstruction_transfer`, and `engine_symbol_host_runtime` (`code/rust/runtime/symbol_host_runtime/`). | `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\` connects via `ffi.py` (`RustOperadHost`) -> OEOS seam (`omega_engine_operating_system/adapters/rust_host/ffi.py`) -> `omega_symbol_game` host binary; `omega_engine_operads/domain/anti_skills/anti_skill_v2.py` & `application/` hold Python compilers and contracts. |
| **Workflow Family Hosting (`CHAL-07`, `CHAL-11`)** | `experiments/pfp/pfp_core/workflow_families/registry.py` loads **`48`** families: **`36` `HostedFamily` + `3` CLI (`wf55`–`wf57`) + `9` Python `WorkflowFamily`** (`5` in `experiments/pfp/pfp_core/workflow_families/layer7.py` [`WF15`, `WF19`, `WF22`, `WF41`, `WF51`]; `4` in `experiments/pfp/pfp_core/workflow_families/layer8.py` [`WF28`, `WF34`, `WF37`, `WF49`]). Deposited `experiments/pfp/code/rust/pfp_operads/src/families.rs` has only **`36`** `wf*` modules. | Live `code/rust/protocol/pfp_operads/families.rs` hosts **`42`** `wf*` modules (`wf06`–`wf18`, `wf20`–`wf40`, `wf42`–`wf49`, already including `wf15.rs`, `wf22.rs`, `wf28.rs`, `wf34.rs`, `wf37.rs`, `wf49.rs`), leaving only `wf19`, `wf41`, and `wf51` absent in Rust (plus `3` CLI = `45/48`). | `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_operads\src\families.rs` likewise hosts `42` `wf*` modules (`wf19`, `wf41`, `wf51` live in Python `layer7.py`), and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\pfp_operads\tests\wire_reader.rs` is absent from World B (targeted by Phase 1 copy). |
| **Native `omega_obstruction_transfer`** | Referenced as DDC trace target across `experiments/pfp/plans/01_operads_v0_to_v1rc_7day_plan.md` and `experiments/pfp/operads/domain/ddc_execution/`. | Present natively at `code/rust/protocol/obstruction_transfer/` (`lib.rs`, `obstruction_transfer_table`, L1..L5 `DdcOp` trace replay up to `MAX_VERIFIED_N = 5`). | Absent from `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md` inventory; present in `anomalon` workspace alongside `omega_wdp`. |

**Critical `CHAL-11` Reconciliation (`D-wo_005-1`):** Applying Option `(a)` from `experiments/pfp/plans/rust_ownership_ruling_2026-11-16.md` literally against `experiments/pfp/code/rust/pfp_operads/` (`36` `wf*` modules) would regress `pfp_operads` from the **`42`** `wf*` modules already present in live `code/rust/protocol/pfp_operads/families.rs`. Under `omega_codex_1`, live `code/rust/protocol/` supersedes `experiments/pfp/code/rust/`, while `experiments/pfp/operads/` `v0.0` remains the isolated formal/parity reference oracle.

---

## 3. Core Technical Architecture & Grounded Interfaces

### 3.1 Three-Stratum Colour & Operation Typing ($\mathcal{C}_{10}$ + `DdcOp`, 5-Tier Kernel, `PromptColour` / `OperadTree`)

Across World B (`code/rust/`) and World C (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\`), operadic typing is partitioned into **three distinct strata** rather than one untyped string pool (`experiments/woland/design/P2_EXACT_OPERADS_AND_REUSE.md` §3.2; `experiments/pfp/docs/05_EXPANSION_PLAN_OPERADS.md` §2.1):

1. **Stratum 1 — Meta-Operad Skill Ports ($\mathcal{C}_{10}$ + `DdcOp`):**
   - **Owner:** `code/rust/protocol/operad_canon/lib.rs`, `code/rust/protocol/operad_canon/types.rs`, `code/rust/protocol/operad_canon/subcolour.rs` (mirrored in `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_operad_canon\src\lib.rs`, `types.rs`, `subcolour.rs`), with `DdcOp` owned in `engine_types::ddc_op::DdcOp` (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_types\src\ddc_op.rs`) and re-exported at `code/rust/protocol/operad_canon/lib.rs` (line 16).
   - **Closed $\mathcal{C}_{10}$ Sorts (`OperadColour`):** `Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`.
   - **`SUBCOLOUR_SCHEMAS` (8):** `Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`.
   - **`DdcOp` (8 letters):** `ExactRepair` (`"E"`), `ResidualProjection` (`"R"`), `ContextExposure` (`"C"`), `Integration` (`"I"`), `Lift` (`"Λ"`), `Descent` (`"D"`), `Refusal` (`"M"`), `Terminalize` (`"T"`).
   - **6 `Family` namespaces (`OPERAD_TYPES`):** `CapabilitiesAndLifecycle`, `ColoursAndWires`, `Operations`, `SignatureFamilies`, `Operands`, `ImmuneAndNegative`.
   - **Observed `OBS-04` / `Status::Proposed` Drift:** `code/rust/protocol/operad_canon/types.rs` (line 533) still carries `operand_ddc_motif: "CP"` (`P` is absent from `DdcOp::LETTERS`, `"CM"` proposed), 4 of 7 `operand_colour` records use `Open`/`Closed` instead of $\mathcal{C}_{10}$, and 3 `obstruction_class` records mix GTLA failure classes.

2. **Stratum 2 — 5-Tier Theory, Estate Kernel & Workflow Quotient (`engine_operad_theory` + `omega_operads`):**
   - **5-Tier Theory (`code/rust/math/operad_theory/`):**
     - Tier 1 (`foundation/`): `PlanarColoredOperad` (partial composition $\circ_i$), `SymmetricColoredOperad` ($\Sigma_n$ `permute_operation`), `MonoidalOperad` (parallel tensor $\otimes$ with `TensorArityWitness`), `PlanarTree`, `SpanOperand` (UTF-8 byte offsets, no BOM), and `colour_catalog.rs` (`admit_colour` against `code/rust/math/operad_theory/catalog/operad_colours.v1.json`: `5` families `span_sort` [10], `oeas_port` [11], `prompt` [7], `clause` [7], `pattern` [5] + `15` `declared_extensions`).
     - Tier 2 (`realization/`): `OperadAlgebra`, `OperadicModule`, `StructuralAssociativityWitness` (signature-only check; behavioral checks live in `pfp_operads::laws` and `experiments/pfp/operads/lean4/PfpOperads.lean`).
     - Tier 3 (`deformation/`): `QuadraticOperad`, `ColouredCooperad`, `BarCobarResolution`, `KoszulDualBuilder` (`is_pairing_computed: false`).
     - Tier 4 (`geometric/`): `LittleDisksConfiguration` (`f64` `1e-9` tolerance — `[OPEN_RESIDUAL]`), `ExactIntervalOperad` (`i64`), $E_1 / E_2 / E_\infty$ homology operads.
     - Tier 5 (`applications/`): `OEASWorkflowOperad` over 11 `OEAS_ADMITTED_PORT_COLOURS` (presently ignoring `_capability_slice`).
   - **Estate Kernel (`code/rust/math/operad_theory/kernel/`):** `canonical.rs` (`"omega.oewas.*"` SHA-256 `canonical_id` refusing floats and non-ASCII), `terms.rs` (`OperationTerm` -> `NormalizedTerm` via `normalize_term`, `substitute`), `reindex.rs` (`ReindexedTerm::route_inputs`), `capability.rs` (`AgentLicense`, `ActionLicense`, `LicensedTerm`, `authorize_term` enforcing `ENTRY_OVER_ENTRY` and `OPERATION_CAPABILITY_ESCAPE`), and `cells.rs` (`Path2`, `Homotopy2Cell`, `CertifiedPair`).
   - **Observed `OBS-03` Defect:** `code/rust/math/operad_theory/foundation/colour.rs` (line 16) (`OperadColour::new`) accepts any non-empty trimmed string instead of gating through `admit_colour` / $\mathcal{C}_{10}$, and `code/rust/math/operad_theory/foundation/operation.rs` (line 79) (`OperationId::is_identity`) checks `starts_with("id_")` rather than structural `OperationKind::Identity`.
   - **Workflow Composition & Quotient (`code/rust/protocol/operads/`):** `OperationalWorkflowQuotient` (`workflow_quotient.rs`), `operad_runtime` (`execute`), `skill_garden` (`execute`), `immune_guards` (`immune_guarded_substitute`, `allosteric_consensus_substitute`), and `immune_ports` (`ImmuneScreenPort`, zero direct import of `omega_epistemic_immune_system`). Note `OBS-10`: `code/rust/protocol/operads/skill_garden.rs` (lines 159, 171, 202) leaks `f64` (`span_days`, `max_candidate_fraction`) inside nomination gating.

3. **Stratum 3 — Prompt-Span & Workflow-Family Operads (`symbol_host_runtime::operad` + `pfp_operads`):**
   - **Prompt Operads (`code/rust/runtime/symbol_host_runtime/operad.rs`, mirrored in `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\operad.rs`):**
     - `PromptColour` (7 built-in variants: `RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult` + `Custom(AdmittedColour)` gated strictly by `PromptColour::admit` -> `admit_colour`, refusing `UNDECLARED_COLOUR`).
     - `OperadTree` (`Leaf`, `Node`, `NullTree`), lowering via `to_operation_spec()` / `to_operation_term()` into Stratum 2 `kernel::terms`.
     - `CongruenceIdeal` (`evaluate_rational_domain`, `evaluate_span_immutability`, `evaluate_witness_precedence`): projects invalid rationals, mutated byte spans, or unwitnessed targets to absorbing `OperadTree::NullTree` (`CongruenceIdealViolation` on lowering).
     - `AnnihilatorDecoy` ($\mathcal{O}^-$): requires explicit `RefutationWitness` containing `"!="` (`DecoyTrapUnrefuted` otherwise).
     - `code/rust/runtime/symbol_host_runtime/catalog/prompt_operads.v1.json`: pairs `9` anti-patterns `AP_PROMPT_001`..`009` with `9` unary healthy operators `HP_PROMPT_001`..`009` ($\mathcal{A} \circ \mathcal{H} = \texttt{EMPTY}$ as a deterministic re-check design target).
   - **Hosted Workflow Operads (`code/rust/protocol/pfp_operads/`):** Binary `pfp_operad` (`laws`, `ledger`, `load`, `loaded`, `mining`, `grounding`, `run`, `judge`, `turn`, `repair`, `family`) over exact `BigInt`/`BigRational`, with `mining` (`NUMERICAL_GUIDANCE_FORBIDDEN` on `\d` outside `Quote.found_in`), `ledger` (`SPLIT_OVERLAP`, `NOT_EARNED`), `loading` (`HEAD_DIGITS = 16`, `BASELINE_SEED_MISMATCH`), `families/wf49.rs` (3-dialect `seal_chain` invariance), and a duplicated 348-line `code/rust/protocol/pfp_operads/families/immune.rs` (`CHAL-06`, `OP-DEC-03`).

### 3.2 `RustOperadHost` & `HostedFamily` -> `pfp_operad` Execution Seams

1. **`RustOperadHost` (`C:\Users\a343o\source\repos\anomalon\omega_engine_operads\ffi.py`):**
   - Instantiates `RustSymbolGameHost` from `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\rust_host\ffi.py` (`locate_host_binary`, `timeout_seconds=30`), keeping Python free of ambient native logic under `RULE_FFI_SEAM_ISOLATION_001`.
   - Dispatches typed `omega_operads` actions (`workflow_substitute`, `workflow_validate`, `workflow_graph`, `workflow_operation_v3`, `workflow_composition_v3`, `skill_garden_cull`, `skill_garden_cull_file`, `immune_screen`, `anti_skill_detect`) and `omega_operad_theory` actions (`operad_validate_prompt`, `operad_graft_slot`, `operad_evaluate_ideals`, `operad_check_annihilator`, `coupled_relational_operad_verify`) over the OEOS binary seam, returning full `Result[Mapping[str, Any], Refusal]` railway outcomes (`AuthorityEffect: None`).
2. **`HostedFamily` -> `pfp_operad` (`experiments/pfp/pfp_core/workflow_families/` vs `code/rust/protocol/pfp_operads/`):**
   - `experiments/pfp/pfp_core/workflow_families/registry.py` registers **`48`** workflow families (`36` `HostedFamily` including `WF26` at `layer7.py:414` and `WF20` at `layer8.py:44` + `3` CLI `wf55`–`wf57` in `candidates.py`/`learning.py`/`repair.py` + `9` Python `WorkflowFamily` classes: `WF15`, `WF19`, `WF22`, `WF41`, `WF51` in `layer7.py`, and `WF28`, `WF34`, `WF37`, `WF49` in `layer8.py`).
   - Live `code/rust/protocol/pfp_operads/families.rs` already defines **`42`** `wf*` modules (including `wf15.rs`, `wf22.rs`, `wf28.rs`, `wf34.rs`, `wf37.rs`, `wf49.rs`), leaving only `WF19`, `WF41`, and `WF51` absent in Rust (`42 + 3 CLI = 45/48`, whereas `experiments/pfp/code/rust/pfp_operads/src/families.rs` lags at `36` `wf*` modules per `CHAL-07` and `CHAL-11`).

### 3.3 `SkillOperandV1` Bounded Injection & `OBS-05`

In `code/rust/runtime/symbol_host_runtime/operand.rs` (and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game_runtime\src\operand.rs`):

- `SkillOperandV1` (`12` fields, `authority_effect: "None"`) permits prompt injection **if and only if** `op.status == OperandStatus::Promoted` (`Candidate` and `Suppressed` excluded), with hard caps `MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_INJECTED_OPERANDS = 3`, and `MAX_TOTAL_INJECTED_TOKENS = 1200`.
- **Live Defect `OBS-05` (`operand.rs:122-135`):** `select_operands_for_injection` executes silent `continue;` when `op.status != OperandStatus::Promoted`, on `validate_size().is_err()`, and on `target_colour` mismatch, leaving `OperandFilterRefusal::{UnpromotedOperandRefused, ColourMismatch}` (`operand.rs:94-103`) unreturned. Target fix (`OP-1` / `P2` §4.2.A) adds `select_operands_for_injection_checked` returning explicit `OperandFilterRefusal` diagnostics.
- **Cross-Crate Budget Collision `OBS-06`:** In World C, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland_bench\src\learn\warm.rs` (line 20) defines `MAX_OPERAND_TOKENS = 1200` as a *total* cap without a `400`-token per-operand guard, colliding by name with `operand.rs:17` (`MAX_OPERAND_TOKENS = 400`).

### 3.4 `OperationalWorkflowQuotient`, `AntiSkillSpecV2` 4-Stage Gates & Application Compilers

1. **`OperationalWorkflowQuotient` (`code/rust/protocol/operads/workflow_quotient.rs`, mirrored in `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_operads\src\workflow_quotient.rs`):**
   - `validate_and_reduce_stages` checks contiguous colour matching (`PORT_MISMATCH`), collapses **only adjacent identical idempotent stages** ($A \circ A \equiv A$), preserves non-idempotent repeats and noncommuting order ($A \circ B \neq B \circ A$), hashes the reduced sequence without sorting (`compute_canonical_trace`), and emits `TreeCompositionWitness::verify_sequential` for representatives with $\ge 3$ stages.
2. **`AntiSkillSpecV2` 4-Stage Gates (`C:\Users\a343o\source\repos\anomalon\omega_engine_operads\domain\anti_skills\anti_skill_v2.py` & `application/anti_skill/anti_skill_v2.py`, mirrored in `experiments/pfp/operads/domain/anti_skills/anti_skill_v2.py`):**
   - Enforces a four-step contract pipeline (`AuthorityEffect: None`):
     1. **Canonical Spec Parse & Digest Binding:** `parse_antiskill_spec_v2` validates strict UTF-8 canonical JSON (`omega.antiskill.spec.v2`) and `implementation_digest` (`anti_skill_v2_implementation_digest`).
     2. **Controlled Fixture-Bank Evaluation:** `evaluate_antiskill_fixture_bank` replays positive and negative controls across `>= 2` independent `context_key`s, emitting `AntiSkillEvaluationReceiptV2` (`COMPUTED_PASS` / `COMPUTED_FAIL`).
     3. **Verified Registry & External Human Gate:** `VerifiedAntiSkillRegistryV1` + `HumanAntiSkillAdmissionDecisionV1` (`omega.antiskill.human-admission-decision.v1`) hold human-signed acceptance externally (note legacy Python compatibility wrappers in `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\application\anti_skill_admission\verifier.py` and `load_truth_boundary_activation.py` return `PROMPT_CIVILIZATION_RUNTIME_RETIRED` via `retirement.py`, routing active enforcement to compiled Rust).
     4. **Scoped Activation Profile Runtime:** `load_antiskill_activation_profile` -> `ActiveAntiSkillRuntimeV1` filters subjects by `subject_scopes` and `active_spec_ids`, emitting diagnostic `AntiSkillHitV1` (`FINDING` | `HOLD` | `REFUSE`).
   - At the swarm orchestration boundary (`experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py`), `AntiSkillGatePort` executes at four pipeline checkpoints: `PRE_DISPATCH`, `POST_PRODUCTION`, `PRE_SELECTION`, and `PRE_SEAL`.
3. **Application Compilers (`C:\Users\a343o\source\repos\anomalon\omega_engine_operads\application\`):**
   - `typed_workflow_compiler.py` (with `candidate_instruction_plan_v01.py`, `plan_node_v01.py`, `typed_workflow_compiler_support.py`, and `woland_candidate_plan.py`): lowers finite, pinned occurrence graphs (`TypedWorkflowV1`) through topology checks, port contracts, and capability ceilings while keeping every result `Unadmitted` (`AuthorityEffect: None`).
   - `token_diet_compiler.py` (`TokenDietCompiler`): performs Python-side `quotient_pipeline` ($A \circ A = A$ adjacent idempotent reduction, `PORT_MISMATCH` enforcement, noncommuting order preservation), `compute_trace_digest`, and `compile_with_witness` emitting `CompilationResult` and `CompilationWitness` (`TreeCompositionWitness::verify_sequential_associativity`).

### 3.5 Mandatory Negative Controls & Cross-Domain Reuse Limits

1. **`14.30x` `COPP-v2-COMPACT` Non-Semantic Negative Control:** `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\infrastructure\yaml\prompts\templates\template_operad_compressed.yaml` (`COPP-v2-COMPACT`) records `18,162 -> 1,270` input tokens (`14.30x` ratio) and `7/7` stored lexical flags across historical `pilot_004`–`pilot_010` artifacts, explicitly scoping `fresh_provider_replay: false`, `general_efficacy_established: false`, and noting `pilot_008` marked a zero-output seed arm `passed=true`. Lexical compression never certifies semantic correctness (`LEXICAL_COMPRESSION_NOT_VERIFICATION`).
2. **`R2`–`R4` In-Prompt vs. Host Enforcement (`-0.001` vs `+0.268`):** Swarm experiments recorded in `experiments/woland/design/02_EXACT_OPERADS_AND_REUSE.md` and `experiments/pfp/docs/03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md` measured `-0.001` delta for in-prompt guidance versus `+0.268` for deterministic host enforcement.
3. **Host-Supplied Transfer Boundary:** Cross-disguise transport in `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_woland_bench\src\learn\transport.rs` uses host-declared `relation_roles` (`"extra structure the bench supplies, not something the model learned"`), `pfp_operads::mining::reuse` matches signature tuples only, and `experiments/pfp/pfp_data/` holds only `7` `KEPT` artifacts (`5` `.yaml` operad seeds + `2` host-verified `.md` witnesses) out of `35` files.

---

## 4. Open Human Decisions (`OP-DEC-01`..`06`) & Phase 2 Targets

| Decision ID | Question Requiring Human Ruling | Default Recommendation & Falsifier (`experiments/pfp/docs/05_EXPANSION_PLAN_OPERADS.md`) |
| --- | --- | --- |
| **OP-DEC-01** | Converge 4 live Rust operad crates (`omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads`) with `experiments/pfp/operads/` `v0.0`? | **(A)** Keep `experiments/pfp/operads/` `v0.0` (`Lean 4.33.0` + `parity_vectors.json` + standalone Rust) as isolated reference oracle and align live workspace crates via Cargo edges & versioned adapters. |
| **OP-DEC-02** | Ratify `D-wo_005-1` Rows 6–8 in `experiments/pfp/plans/rust_ownership_ruling_2026-11-16.md` (`CHAL-11`)? | **(c)** Retain live `code/rust/protocol/` (`42` `wf*` modules) as canonical over `experiments/pfp/code/rust/` (`36` modules) with versioned adapters, updating `experiments/pfp/tests/test_rust_ownership_ruling.py`. |
| **OP-DEC-03** | Retire `code/rust/protocol/pfp_operads/families/immune.rs` (`348` lines) onto `omega_epistemic_immune_system` / `pfp_immune`? | **(A)** Route `WF14`/`WF19`/`WF41` through `ImmuneScreenPort` IPC to `pfp_immune`, keeping `pfp_operads` free of `ed25519-dalek`/`unicode-normalization` deps. |
| **OP-DEC-04** | Host remaining `WF19`, `WF41`, `WF51` (`experiments/pfp/pfp_core/workflow_families/layer7.py`) in Rust? | **(A)** Host `wf19.rs`, `wf41.rs`, `wf51.rs` in `code/rust/protocol/pfp_operads/families/` (`45 + 3 = 48/48` parity) while delegating immune checks to `pfp_immune`. |
| **OP-DEC-05** | Gate `code/rust/math/operad_theory/foundation/colour.rs` (`OperadColour::new`) through `admit_colour` / $\mathcal{C}_{10}$? | **(B) then (A):** Introduce `OperadColour::try_admit` (`UNDECLARED_COLOUR` on `"UndeclaredSort"`) and migrate callers before deprecating open `new`. |
| **OP-DEC-06** | Replace `f64` in `code/rust/protocol/operads/skill_garden.rs` (`span_days`, `max_candidate_fraction`)? | **(A)** Replace `f64` gating arithmetic with integer microseconds and `BigRational` cross-multiplication (`OBS-10`). |

### Post-Opposition Contract Addendum: `ImmuneScreenPort` v0.1 (`OPP-11`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md), to break the `pfp_operads/families/immune.rs` circular dependency (`OP-DEC-03` / `EIS-DEC-02`) cleanly under Clean Architecture without importing EIS internals into `pfp_operads`, `pfp_operads` owns this narrow inbound port trait (`AuthorityEffect: None` diagnostic screen; host decides downstream disposition):

```rust
pub trait ImmuneScreenPort {
    fn screen_candidate(
        &self,
        req: &ImmuneScreenRequestV1,
    ) -> Result<ImmuneScreenVerdictV1, ImmuneScreenRefusalV1>;
}

pub struct ImmuneScreenRequestV1 {
    pub candidate_sha256: [u8; 32],
    pub canonical_bytes: Vec<u8>,
    pub lineage_depth: u32,
    pub terms_id: String,
}

pub enum ImmuneScreenDisposition {
    AllowDiagnostic,
    Quarantine { rule_id: String, reason_code: String },
}
```

---

## 5. Claim Hygiene Summary

1. **What this supports:** A disk-verified Three-World component design reconciling `experiments/pfp/operads/` (`v0.0` `C_10` Lean 4.33.0 / Python / Rust kernel + deposited tree), live `code/rust/` (`omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads` with `42` `wf*` modules, `omega_obstruction_transfer`, `engine_symbol_host_runtime`), `education/anomalon/002_oeop/` (relocated from `education/0_anomalon_repo/` `[HISTORICAL_PATH_MOVED]`), `experiments/woland/design/02_EXACT_OPERADS_AND_REUSE.md` / `P2_EXACT_OPERADS_AND_REUSE.md`, and `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\` (`RustOperadHost`, `typed_workflow_compiler.py`, `token_diet_compiler.py`, `AntiSkillSpecV2` 4-step contracts).
2. **What it does not support:** Live execution or compile status of proposed consolidations, semantic efficacy of `COPP-v2-COMPACT` (`14.30x` lexical ratio; `pilot_008` empty output `passed=true`), positive LLM delivery gains from in-prompt guidance (`R2`–`R4` `-0.001`), autonomous cross-domain transfer without host-supplied `relation_roles`, or promotion authority (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, the operad stack across Worlds A–C already provides deterministic planar composition, closed $\mathcal{C}_{10}$ / `PromptColour` vocabularies, `NullTree` congruence ideals, bounded `Promoted`-only operand caps, `OperationalWorkflowQuotient`, and `42` hosted `pfp_operads` families under `AuthorityEffect: None`, while `OBS-03`–`OBS-06`/`OBS-10`, `families/immune.rs` retirement, `WF19`/`WF41`/`WF51` hosting, and `OP-DEC-01`..`06` remain open engineering and governance slices.
4. **Next test needed:** Execute `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_operad_canon -p engine_operad_theory -p omega_operads -p pfp_operads -p omega_obstruction_transfer -p engine_symbol_host_runtime` (under single-active-build serialization) and `py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v`, followed by adding a failing-closed unit test for `select_operands_for_injection_checked` (`UnpromotedOperandRefused`) in `code/rust/runtime/symbol_host_runtime/operand.rs`.
