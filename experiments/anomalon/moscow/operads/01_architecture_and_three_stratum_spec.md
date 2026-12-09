# Moscow Operads: Three-Stratum Architecture & Wire Specification

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Closed finite vocabularies ($\mathcal{C}_{10}$, 8 `SUBCOLOUR_SCHEMAS`, 8-letter `DdcOp`, 7+`Custom` `PromptColour`), strictly planar non-symmetric tree composition (with explicit finite input reindexing where declared), exact integer/rational arithmetic (`int`, `Fraction`, `i64`/`u64`, `BigInt`/`BigRational`), and `AuthorityEffect: "None"`.
- **`supplies_terms`:** Unified specification of Stratum 1 (`omega_operad_canon`), Stratum 2 (`engine_operad_theory` / `omega_operads`), and Stratum 3 (`symbol_host_runtime::operad`, `operand`, `pfp_operads`).
- **`Receipt`:** Structural properties hold only where checked by Lean elaboration, Rust `cargo test --offline`, or Python parity suites.

---

## 1. Stratum 1 — Meta-Operad Skill Ports ($\mathcal{C}_{10}$, `OP-18` Subcolours, `DdcOp`, `TermsFacet`)

Stratum 1 types artifact-level skill ports and workflow transitions across the closed ten-colour universe reconciled in `omega_operad_canon`:

### 1.1 Closed Ten-Colour Universe ($\mathcal{C}_{10}$) & Four `SwarmWing`s

$$\mathcal{C}_{10} = \{\texttt{Audit}, \texttt{Code}, \texttt{Contract}, \texttt{Diagram}, \texttt{Ledger}, \texttt{Paper}, \texttt{Post}, \texttt{Proof}, \texttt{Receipt}, \texttt{State}\}$$

- Tentatives `Spec`, `Claim`, and open `custom` strings are excluded from $\mathcal{C}_{10}$ (`INVALID_COLOUR` on unknown strings). Legacy `"Witness"` maps to `Audit` only at compatibility boundaries.
- Four orthogonal `SwarmWing`s partition capability slices (`AgentSlice`): `Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`.

### 1.2 Settled Subcolours (`OP-18`) & Base Erasure

Eight settled `Base.sub` subcolours refine base sorts in $\mathcal{C}_{10}$ (`SUBCOLOUR_SCHEMAS`):

| Subcolour | Owning Base Colour | Role |
|---|---|---|
| `Audit.hype_hits` | `Audit` | Bounded claim-hygiene scan output |
| `Audit.lint_diff` | `Audit` | Linter diff diagnostic payload |
| `Audit.sfh_findings` | `Audit` | Silent-failure hunter findings |
| `Audit.shadow_violations` | `Audit` | Shadow/duplicate module findings |
| `Audit.layout_findings` | `Audit` | Documentation/estate layout findings |
| `Audit.verdict` | `Audit` | Terminal diagnostic verdict summary |
| `Code.purged` | `Code` | Comment-purged or normalized source module |
| `Ledger.source_hashes` | `Ledger` | Source-bound SHA-256 custody hashes |

- **Subcolour Erasure Functor (`erasePort : PortColour -> Colour`):** Maps `.base c -> c` and `.sub s -> eraseSub s`.
- **Swap Falsifier (`OI5_REFINES`):** `eraseSub` collapses `Audit.hype_hits` and `Audit.verdict` onto `Audit`, while `PortColour` distinguishes them (`swap_is_distinct`). Refinement checks MUST compare exact `PortColour` rather than erased base colours (`COLOUR_MISMATCH` / `OI5_REFINES`), and `parse_subcolour` rejects base-only or undeclared names (`OI2_PORT`).
- **Constructive Lean Closure:** `OmegaEngine.Moscow.Operads.Subcolours` establishes `eraseTree_preserves_wellTyped`, `eraseTree_preserves_graftAt`, `subGraftAt_seq_assoc`, `eraseTree_preserves_seq_assoc`, `subGraftAt_par_assoc`, and `eraseTree_preserves_par_assoc` constructively without `Classical.choice`.

### 1.3 Eight-Letter `DdcOp` Alphabet & Five-Axis `LifecycleFacets`

- **`DdcOp` (owned by `engine_types::ddc_op` / `omega_types::ddc_op`, re-exported by `omega_operad_canon`):**
  - `E` (`ExactRepair`), `R` (`ResidualProjection`), `C` (`ContextExposure`), `I` (`Integration`), `Λ` (`Lift`), `D` (`Descent`), `M` (`Refusal`), `T` (`Terminalize`).
  - Legacy motif `"CP"` (`OBS-04`) is invalid because `"P"` is absent from `DdcOp::LETTERS`; settled `types.rs` uses `"CM"`.
- **Five-Axis `LifecycleFacets` with `TermsFacet` (`R5`):**
  1. `DeclarationFacet`: `Declared` | `Abstract` | `Synthesized`
  2. `SchemaBindingFacet`: `Unbound` | `Bound` | `AnySchema`
  3. `ExecutorBindingFacet`: `Unbound` | `Bound` | `ExternalService`
  4. `ValidationFacet`: `Unchecked` | `Validated` | `Failed`
  5. `TermsFacet`: `Unheld` | `Held` | `Retired` (supersedes legacy fifth-axis terminology in new APIs/schemas; read-only compatibility fields remain mapped until their dedicated rename PR).

---

## 2. Stratum 2 — 5-Tier Theory, Estate Kernel & Workflow Quotient

Stratum 2 is owned by `engine_operad_theory` (`code/rust/math/operad_theory/`) / `omega_operad_theory` (`anomalon`) and `omega_operads` (`code/rust/protocol/operads/`):

### 2.1 Five-Tier Algebraic Stack (`engine_operad_theory`)

| Tier | Module | Key Abstractions | Scope & Known Residuals |
|---|---|---|---|
| **Tier 1 (`foundation/`)** | `colored_operad.rs`, `monoidal_operad.rs`, `planar_tree.rs`, `colour_catalog.rs`, `span_operand.rs`, `colour.rs`, `operation.rs` | `PlanarColoredOperad` ($\circ_i$), `SymmetricColoredOperad` ($\Sigma_n$), `MonoidalOperad` ($\otimes$ with `TensorArityWitness`), `PlanarTree`, `SpanOperand` (UTF-8 byte offsets, no BOM), `admit_colour` over `operad_colours.v1.json` (`5` families + `15` extensions) | `OBS-03` repair adds `OperadColour::try_admit` (refusing `UNDECLARED_COLOUR`) and structural `OperationKind::Identity` check replacing `starts_with("id_")` while preserving compatibility callers |
| **Tier 2 (`realization/`)** | `algebra.rs`, `module.rs`, `associativity_witness.rs` | `OperadAlgebra`, `OperadicModule`, `StructuralAssociativityWitness` | Signature-level witness; behavioral & value laws are checked by `pfp_operads::laws` and Lean `Planar` |
| **Tier 3 (`deformation/`)** | `quadratic.rs`, `cooperad.rs`, `bar_cobar.rs`, `koszul_dual.rs` | `QuadraticOperad`, `ColouredCooperad`, `BarCobarResolution`, `KoszulDualBuilder` | `is_pairing_computed: false` until $R^\perp$ pairing computation is implemented |
| **Tier 4 (`geometric/`)** | `little_disks.rs`, `en_algebra.rs` | `LittleDisksConfiguration`, `ExactIntervalOperad` (`i64`, `1..=16`), $E_1 / E_2 / E_\infty$ | `LittleDisksConfiguration` retains `1e-9` `f64` tolerance strictly outside exact hashing/gating paths |
| **Tier 5 (`applications/`)** | `oeas_workflow_operad.rs` | `OEASWorkflowOperad` over 11 `OEAS_ADMITTED_PORT_COLOURS` | `_capability_slice` wired to `kernel::capability::authorize_term` |

### 2.2 Estate Kernel (`kernel/`)

- `canonical.rs`: `"omega.oewas.*"` SHA-256 `canonical_id` refusing floats and non-ASCII.
- `terms.rs`: `OperationTerm` -> `NormalizedTerm` via `normalize_term` and `substitute`.
- `reindex.rs`: `ReindexedTerm::route_inputs` applying an explicit checked bijection `InputPermutation` (`0..arity`) to map external argument order into planar left-to-right leaf order without permuting AST children or searching $\Sigma_n$.
- `capability.rs`: `AgentLicense`, `ActionLicense`, `LicensedTerm`, `authorize_term` enforcing `ENTRY_OVER_ENTRY` and `OPERATION_CAPABILITY_ESCAPE`.
- `cells.rs`: `Path2`, `Homotopy2Cell`, `CertifiedPair`.

### 2.3 Workflow Quotient, Immune Guards & Exact `skill_garden` (`omega_operads`)

- **`OperationalWorkflowQuotient` (`workflow_quotient.rs`):** Checks contiguous port colour matching (`PORT_MISMATCH`), collapses **only adjacent identical idempotent stages** ($A \circ A \equiv A$), preserves non-idempotent repeats and noncommuting order ($A \circ B \neq B \circ A$), hashes the reduced sequence without sorting (`compute_canonical_trace`), and emits `TreeCompositionWitness::verify_sequential` for $\ge 3$ stages.
- **`ImmuneScreenPort` (`immune_ports.rs` & `immune_guards.rs`):** Narrow inbound port trait owned by `operads` (`AllowDiagnostic` / `Quarantine` / `TWO_SIGNAL_COLLAPSE`) with zero direct dependency on `omega_epistemic_immune_system` (`OP-DEC-03`), guarding substitution via `immune_guarded_substitute` and `allosteric_consensus_substitute`.
- **`skill_garden` (`skill_garden.rs`):** Replaces `f64` `span_days` and `max_candidate_fraction` (`OBS-10` / `OP-DEC-06`) with integer microseconds (`i64`/`u64`) and `BigRational` cross-multiplication (`BigRationalThresholdGateV1`).

---

## 3. Stratum 3 — Prompt-Span Operads, `SkillOperandV1` & Hosted Workflow Families

Stratum 3 is owned by `symbol_host_runtime::{operad,operand}` (`code/rust/runtime/symbol_host_runtime/`) / `omega_symbol_game_runtime` (`anomalon`) and `pfp_operads` (`code/rust/protocol/pfp_operads/`):

### 3.1 Prompt-Span Operads (`symbol_host_runtime::operad`)

- **`PromptColour`:** 7 built-in variants (`RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult`) plus `Custom(AdmittedColour)` gated strictly by `PromptColour::admit` -> `admit_colour` (`UNDECLARED_COLOUR` on failure).
- **`OperadTree` & `CongruenceIdeal`:** `Leaf`, `Node`, `NullTree` lowering via `to_operation_spec()` / `to_operation_term()` into Stratum 2 `kernel::terms`. `evaluate_rational_domain`, `evaluate_span_immutability`, and `evaluate_witness_precedence` project invalid rationals, altered UTF-8 byte spans, or unwitnessed targets to absorbing `OperadTree::NullTree` (`CongruenceIdealViolation` on lowering).
- **`AnnihilatorDecoy` ($\mathcal{O}^-$):** Requires explicit `RefutationWitness` containing `"!="` (`DecoyTrapUnrefuted` otherwise).
- **`prompt_operads.v1.json`:** Pairs 9 prompt anti-patterns `AP_PROMPT_001`..`009` with 9 unary healthy endomorphisms `HP_PROMPT_001`..`009` ($\mathcal{A} \circ \mathcal{H} = \texttt{EMPTY}$ as a deterministic re-check target).

### 3.2 `SkillOperandV1` Bounded Injection (`symbol_host_runtime::operand`)

- **Hard Bounds:** `MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_INJECTED_OPERANDS = 3`, `MAX_TOTAL_INJECTED_TOKENS = 1200`.
- **Promotion & Checked Refusal (`OBS-05`):** Only `OperandStatus::Promoted` operands may enter prompts; `select_operands_for_injection_checked` returns explicit `OperandFilterRefusal` diagnostics (`UnpromotedOperandRefused`, `ColourMismatch`, size/budget refusals) instead of silent `continue;`.

### 3.3 `pfp_operads` & 48 Workflow Families

- **`pfp_operad` CLI & Host:** Subcommands `laws`, `ledger`, `load`, `loaded`, `mining`, `grounding`, `run`, `judge`, `turn`, `repair`, and `family` over exact `BigInt`/`BigRational`.
- **48-Family Parity (`OP-DEC-04`):** `experiments/pfp/pfp_core/workflow_families/registry.py` registers `48` families (`45` hosted/Rust `wf*` + `3` CLI `wf55`–`wf57`). Hosting `wf19.rs`, `wf41.rs`, `wf51.rs` in `pfp_operads/families/` alongside `ImmuneScreenPort` (`families/immune_port.rs`) achieves `45 + 3 = 48` parity without adding an EIS crate dependency.
- **Treg & Residual Contractivity:** `ResidualTracker` uses a 3-run audit window (`PROVISIONAL` -> `CONTRACTIVE_OBSERVED` on $\ge 3$ consecutive $\Delta\Phi \le 0$ runs; `NON_CONTRACTIVE` on $\Delta\Phi > 0$); `TregSupervisor` enforces $\tau = 2/5$, $N \ge 3$, strict $5U > 2N$, `PROTECTED_GATE`, and `CheckedFalsePositive` intake validation (`OP-13a`, `OP-13b`).

---

## 4. Claim Hygiene Summary

1. **What this specification supports:** The exact three-stratum decomposition, colour/subcolour/facet vocabularies, congruence ideals, bounded operand caps, and exact rational invariants across `omega_codex_1` and `anomalon`.
2. **What it does not support:** Symmetric operad equivariance beyond explicit finite input reindexing (`OP-22` remains `NONCLAIM`), arbitrary external executor behavioral equivalence (`OP-23`), or runtime pass status without executing the target crate/module tests.
3. **Narrowest defensible claim:** Under the declared `Terms`, Stratum 1–3 separate port sorting, algebraic/kernel normalization, and prompt-span/workflow execution behind non-authoritative, float-free boundaries (`AuthorityEffect: None`).
4. **Next test needed:** Verify `OP-18` subcolour parity and `WolandSwarmOperad` contracts in `omega_moscow_operads` (`cargo test --offline -p omega_moscow_operads`) and `OmegaEngine.Moscow.Operads` (`lake build`).
