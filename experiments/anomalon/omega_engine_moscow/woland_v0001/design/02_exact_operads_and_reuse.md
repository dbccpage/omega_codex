# 02 — Exact Formal & Operational Operads + Cross-Domain Prompt Reuse

**AuthorityEffect:** None.  
**Document Role:** Pillar 2 Architecture & Design Specification (`experiments/woland/design/`)  
**Baselines Referenced:**
- **`[ANOMALON_1ccfd859cc]`**: `C:\Users\a343o\source\repos\anomalon` on `fix/reconcile-local-wip-security-ea049b0a` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (read-only inspection).
- **`[CODEX_PFP_d8260ceb]`**: `experiments/pfp/operads/` (`paper.md`, `operads_redesign.md`, `lean4/PfpOperads.lean`, `code/pfp_operads/`, `code/rust/`).
- **`[CODEX_WOLAND_REVIEW]`**: [`experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md`](../06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md) and [`experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) (committed on `docs/woland-retinue-review` @ `f51ae1603a`).
- **`[FROZEN_V0.0RC]`**: `experiments/woland/_archive/` (frozen reference; unmodified).

**Scope Fence:**
- **`[EXISTING_OBSERVED]`**: Code, schemas, constants, and behaviors directly inspected on disk in `[ANOMALON_1ccfd859cc]` and `[CODEX_PFP_d8260ceb]`.
- **`[PROPOSED_DESIGN]`**: Target recomposition interfaces, 4-crate consolidation, and cross-domain structural reuse mechanisms not yet implemented as a single unified runtime.
- **`[OPEN_RESIDUAL]`**: Unclosed mathematical gaps, float tolerances, ignored parameters, un-wired FFI paths, and unverified empirical generalizations preserved explicitly from inspected sources.

---

## Claim Hygiene Summary

1. **What this design supports:**
   - A source-grounded specification of the existing Rust and YAML coloured operad stack (`omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`, `omega_symbol_game_runtime::operad`, `omega_symbol_game_runtime::operand`, `omega_woland_bench::learn`, `template_operad_categorical.yaml`, `template_operad_compressed.yaml`) together with the `v0.0` Lean 4.33.0 / Python / Rust reconstruction in `experiments/pfp/operads/`.
   - Exact separation between typed planar grafting ($\circ_i$), content-addressed storage (`canonical_id`, `SkillOperandV1`, `Ledger`, `PromptShapeShelf`), bounded real-time prompt injection (`Promoted`-only, $\le 3$ operands, $\le 1200$ tokens, $\le 1600$ bytes), longitudinal quotient/admission gates (`OperationalWorkflowQuotient`, `skill_garden`, `ADMISSION_RULE_A_SHA256`), and non-authoritative LLM proposals (`AuthorityEffect: None`).
   - A concrete `[PROPOSED_DESIGN]` unification path for the 4-crate split and cross-domain structural reuse.

2. **What it does not support:**
   - General empirical efficacy of operadic prompt conditioning on live LLMs: `template_operad_compressed.yaml` explicitly scopes its `14.30x` input-token compression (`7/7` stored lexical flags across `pilot_004`–`pilot_010`) as non-semantic and non-authoritative (with `pilot_008` recording a zero-output seed arm with `passed=true`), `pfp_operads` slice 2e–4i has no live model run yet (`operads_redesign.md`), and `absorbed_swarm_experiments.md` R2–R4 measured near-zero delta (`-0.001`) from in-prompt mathematical guidance vs `+0.268` from host enforcement.
   - Behavioral equivalence across arbitrary external host executors (`StructuralAssociativityWitness` checks signature equality; `pfp_operads::laws` checks finite `Panel` samples; `KoszulDualBuilder` constructs generator skeletons with `is_pairing_computed: false`).
   - Automatic cross-domain structural transfer without host-declared maps (`omega_woland_bench::learn::transport` relies on host-supplied `relation_roles`, not learned structural abstraction).
   - Compilation or runtime execution of `[ANOMALON_1ccfd859cc]` in this task (inspection only; no `cargo test` was run against `anomalon`).

3. **Narrowest defensible claim:**
   - On the inspected `[ANOMALON_1ccfd859cc]` and `[CODEX_PFP_d8260ceb]` baselines, the estate already implements deterministic, zero-float (in `kernel/`, `pfp_operads`, `operad_runtime`, and `experiments/pfp/operads/`) planar coloured operad composition, content-addressed canonicalization, fail-closed `NullTree` congruence ideals, decoy annihilators, and trial-gated rule ledgers under `AuthorityEffect: None` and declared `Terms`; unifying the 4-crate split and extending cross-domain reuse beyond lexical `relation_roles` remain `[PROPOSED_DESIGN]` / `[OPEN_RESIDUAL]` items subject to concrete replay gates.

4. **Next verification/test needed:**
   - Execute scoped `cargo test --offline -p omega_operad_canon -p omega_operad_theory -p omega_operads -p pfp_operads -p omega_symbol_game_runtime -p omega_woland_bench` on reconciled `[ANOMALON_1ccfd859cc]`, run live controlled `WCold` vs `WWarm` vs `HostOnly` trials on `pfp_operad` (`WF55`–`WF57`) and `omega_woland_bench`, and add a compile-time gate rejecting undeclared strings in `omega_operad_theory::foundation::OperadColour::new`.

---

## 1. Exact Mathematical Definition of Coloured Operads in the Estate

Across `[ANOMALON_1ccfd859cc]`, an operad is a typed, multi-sorted algebraic structure whose objects (sorts) are **colours** $c \in \mathcal{C}$, whose $n$-ary operations $\theta \in \mathcal{O}(c_1, \dots, c_n; c)$ consume an ordered tuple of input colours and emit one target colour $c$, and whose outputs carry **`AuthorityEffect: None`** on declared **`Terms`** (`holds_on`, `supplies_terms`). A result holds only on the shared `Terms` agreed between host and caller, and every receipt records what was checked against those `Terms`.

### 1.1 Closed Vocabularies (`omega_operad_canon`) `[EXISTING_OBSERVED]`

`omega_engine/crates_rs/omega_operad_canon/src/lib.rs` and `types.rs` define the single source of truth (`SCHEMA_VERSION = "core.operad-canon.v1"`) for closed operad vocabularies across Rust (`OPERAD_TYPES`), JSON (`canon/operad_canon.json`), and generated Python (`PYTHON_ENUMS`: `OperadColour`, `DdcLetter`, `HitDisposition`):

- **Six `Family` namespaces (`Family::ALL`):**
  1. `CapabilitiesAndLifecycle`: `capability_kind` (`skill`, `anti_skill`, `rule`, `helpful_pattern`, `anti_pattern`, `antibody`), `invocation_mode` (`discipline`, `entry`, `on-demand`), five orthogonal lifecycle facets (`lifecycle_declaration`, `lifecycle_schema_binding`, `lifecycle_executor_binding`, `lifecycle_validation`, `lifecycle_admission`) superseding `lifecycle_stage_legacy`, and `meta_skill_status`.
  2. `ColoursAndWires`: `operad_colour`, `operad_subcolour`, `operand_colour`, `prompt_colour`, `task_value_colour`, `capability_wire_type`, `adversary_port`, `adversary_wire_type`.
  3. `Operations`: `operation_kind`, `operad_variant` (`Planar`, `Symmetric`), `operation_term`, `operad_tree` (`Leaf`, `Node`, `NullTree`), `op_binding_kind`, `inventory_op`, `inventory_anti_op`, `prompt_anti_op`, `ddc_letter` (`DdcOp` re-exported from `omega_types::ddc_op`), `ddc_repair_stage`, `dda_operation_kind`, `residual_effect`, `morphism_execution_status`, `cohomology_degree`, `evidence_type`, `open_obligation_kind`.
  4. `SignatureFamilies`: `contractive_meta_operad`, `contractive_meta_operad_residual`, `x_to_y_verifier`, `pfp_polarity` (`CONSTRUCTIVE`, `INTERROGATIVE`, `CORRECTIVE`, `GATE`), `polarity_pair_provenance`, `resolver_route`.
  5. `Operands`: `registered_operand` (7 registered operands), `obstruction_class` (`ExactRepair`, `ClosedResidual`, `OpenObstruction`), `operand_carrier_kind` (open set), `operand_ddc_motif`.
  6. `ImmuneAndNegative`: `constraint_type`, `operatorizability`, `runtime_action`, `severity`, `antibody_pharmacy_status`, `anti_skill_status`, `pharmacy_failure_class`, `anti_skill_failure_class`, `hit_disposition`, `guard_disposition`, `danger_decision`, `authority_level`, `anti_skill_claim_mode`, `anti_skill_predicate_mode`.

- **Ten Closed `OperadColour` Sorts ($\mathcal{C}_{10}$):**

  | `OperadColour` | Canonical Meaning (`OperadColour::meaning`) |
  |---|---|
  | `Audit` | Symmetry audit, red-team diagnostic, compliance report, or defect escalation (legacy `"Witness"` maps here) |
  | `Code` | Rust/Python implementation, AST, solver module, or Pydantic schema |
  | `Contract` | Nomos governance contract, prime rule YAML, or API boundary specification |
  | `Diagram` | DIME figure, quick-start card, AST graph, or visualization artifact |
  | `Ledger` | Claim queue row, refusal store, hypothesis tree, or issue register entry |
  | `Paper` | OEARS paper package, LaTeX source, Pandoc AST, or claim ledger |
  | `Post` | Public math post, Glossa dialect draft, or forum cadence item |
  | `Proof` | Lean 4 formal proof term, math derivation, or step-truth assertion |
  | `Receipt` | Evidence receipt, CI report, GTLA swarm review, or SHA256 manifest |
  | `State` | Repository, session worktree, git ref, or execution environment state |

- **Sub-colour Payload Schemas (`subcolour.rs`):** 8 closed JSON Schemas (`Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`), tested 1-to-1 against `operad_subcolour`.
- **`Status::Proposed` Drift Markers Recorded in `types.rs` `[OPEN_RESIDUAL]`:**
  1. `operad_colour`: `omega_operad_theory::foundation::OperadColour::new` still accepts any non-empty trimmed string rather than refusing names outside $\mathcal{C}_{10}$.
  2. `operand_colour`: 4 of 7 registered operands still use `Open`/`Closed` (obstruction state) instead of $\mathcal{C}_{10}$ input/output colours.
  3. `obstruction_class`: 3 operands place failure classes (`EvidenceLeakage`, `SchemaCoercion`, `SmuggledAxiom`) into the diagnostic class axis (mixing GTLA Axis 4).
  4. `operand_ddc_motif`: `op_lean4_constructive_kernel_axiom_audit` declares `CP`, though `P` is not in `DdcOp::LETTERS` (`CM` proposed).
  5. `residual_effect`, `contractive_meta_operad_residual`, and `runtime_action` (`refuse` missing from enum) await schema settlement.

### 1.2 Five-Tier Mathematical Architecture (`omega_operad_theory`) `[EXISTING_OBSERVED]`

`omega_engine/crates_rs/omega_operad_theory/src/` separates a 5-tier mathematical model (`foundation/`, `realization/`, `deformation/`, `geometric/`, `applications/`) from the estate's canonical-digest kernel (`kernel/`):

```text
Tier 5 (applications/)  OEASWorkflowOperad (11 closed port colours) + AgentCapabilitySlice
        |
Tier 4 (geometric/)     LittleDisksConfiguration D_n(k) + ExactIntervalOperad + H_*(D_n) (E_1, E_2, E_inf)
        |
Tier 3 (deformation/)   QuadraticOperad (E, R) + ColouredCooperad + BarCobarResolution + KoszulDualBuilder
        |
Tier 2 (realization/)   OperadAlgebra + OperadicModule (M o O -> M) + StructuralAssociativityWitness
        |
Tier 1 (foundation/)    PlanarColoredOperad + SymmetricColoredOperad + MonoidalOperad + PlanarTree + colour_catalog
====================================================================================================
Estate kernel/          canonical_id (no-float ASCII SHA-256) | OperationTerm -> NormalizedTerm |
                        ReindexedTerm::route_inputs | Path2/Homotopy2Cell | AgentLicense/LicensedTerm
```

#### Tier 1 (`foundation/`): Planar, Symmetric, and Monoidal Coloured Operads

Let $\mathcal{C}$ be a set of colours (`OperadColour`). An `OperadSignature` is a pair $(\vec{c}; c_{\mathrm{out}}) = (c_0, \dots, c_{n-1}) \to c_{\mathrm{out}}$ with arity $n = |\vec{c}|$ (`inputs.len()`, `is_nullary`, `is_unary`), occupying $n + 1$ colour slots (`SignatureSlotWitness`). An `Operation` binds an `OperationId`, `OperadSignature`, `OperationKind::{Identity { colour }, Generator, Composite { term_hash }}`, and `is_equivariant: bool`.

- **`PlanarColoredOperad` (`colored_operad.rs`):** A non-symmetric (planar) coloured operad $\mathcal{O}$ with optional closed-universe enforcement (`is_closed_universe`), identity morphisms $\mathrm{id}_c \in \mathcal{O}(c; c)$ (`ensure_identities`), and partial composition $\circ_i$:
  $$\circ_i : \mathcal{O}(c_0, \dots, c_{n-1}; c) \times \mathcal{O}(d_0, \dots, d_{m-1}; c_i) \longrightarrow \mathcal{O}(c_0, \dots, c_{i-1}, d_0, \dots, d_{m-1}, c_{i+1}, \dots, c_{n-1}; c)$$
  requiring $0 \le i < n$ and exact colour match $d_{\mathrm{out}} = c_i$ (`partial_compose`). Full composition `full_compose(f, [g_0, ..., g_{n-1}])` folds $\circ_i$ from $i = n - 1$ down to $0$.
- **`SymmetricColoredOperad` (`colored_operad.rs`):** Extends `PlanarColoredOperad` with an action of the symmetric group $\Sigma_n$: `permute_operation(&op, permutation)` applies $\sigma \in \Sigma_n$ (`Operation::permute_inputs`, validating bijection on `0..n`) to yield $f^\sigma(c_{\sigma(0)}, \dots, c_{\sigma(n-1)}; c_{\mathrm{out}})$.
- **`MonoidalOperad` (`monoidal_operad.rs`):** Supports concurrent parallel tensor $f \otimes g$ (`parallel_tensor_operations`), concatenating input tuples $\vec{c}_f \mathbin{\Vert} \vec{c}_g$ and forming product output colour `(out_f_x_out_g)` (`TensorArityWitness::try_check` enforces $\mathrm{arity}(f \otimes g) = \mathrm{arity}(f) + \mathrm{arity}(g)$ with non-empty factors and matching colour segments).
- **`PlanarTree` (`planar_tree.rs`):** Inductive rooted planar trees with `OpenLeaf { colour }` and `TreeChild::{Leaf(OpenLeaf), Subtree(PlanarTree)}`:
  - `corolla(op)` creates a depth-1 tree with open leaves matching `op.inputs()`.
  - `arity()` sums open leaves left-to-right; `graft(slot_index, subtree)` substitutes `subtree` at immediate root slot `slot_index` iff `subtree.output_colour() == root.inputs()[slot_index]`.
  - `term_hash()` computes `tree_<sha256[:16]>` over `;`-joined recursive strings (`leaf:<colour>` / `sub:<hash>`).
- **Colour Catalog (`colour_catalog.rs`, `catalog/operad_colours.v1.json`) & `SpanOperand` (`span_operand.rs`):**
  - `operad_colours.v1.json` (`schema: "omega.operad.colour-catalog.v1"`, `authority_effect: "None"`) registers 5 closed families (`span_sort` [10 `ADMITTED_FINITE_COLOURS`], `oeas_port` [11], `prompt` [7], `clause` [7], `pattern` [5]) plus 15 `declared_extensions` (e.g., `NullTree`, `TorusBox5D`, `KrawczykContraction`). `admit_colour(name)` refuses unlisted names with `UNDECLARED_COLOUR`; `colour_catalog_sha256()` pins the catalog digest.
  - `SpanOperand` pins exact UTF-8 byte offsets `[start_line, end_line, byte_offset, byte_length]`, rejects UTF-8 BOM `[0xEF, 0xBB, 0xBF]`, and checks `content_sha256`.

#### Operadic Axioms: Partial Composition, Associativity, Unit, and Equivariance

Across `omega_operad_theory::realization::associativity_witness`, `omega_operad_theory::kernel::terms`, `pfp_operads::laws`, and `experiments/pfp/operads/lean4/PfpOperads.lean`, the operad axioms take the exact partial-composition form:

1. **Sequential Associativity** (for $0 \le i < |\mathrm{in}(f)|$, $0 \le j < |\mathrm{in}(g)|$, $\mathrm{out}(g) = \mathrm{in}(f)_i$, $\mathrm{out}(h) = \mathrm{in}(g)_j$):
   $$(f \circ_i g) \circ_{i+j} h = f \circ_i (g \circ_j h)$$
2. **Parallel Associativity / Interchange** (for $0 \le i < k < |\mathrm{in}(f)|$, $\mathrm{out}(g) = \mathrm{in}(f)_i$, $\mathrm{out}(h) = \mathrm{in}(f)_k$):
   $$(f \circ_k h) \circ_i g = (f \circ_i g) \circ_{k + |\mathrm{in}(g)| - 1} h$$
3. **Left and Right Unit Laws** (under structural identity normalization):
   $$\mathrm{id}_{c_{\mathrm{out}}} \circ_0 f = f = f \circ_i \mathrm{id}_{c_i}$$
4. **Symmetric Equivariance** (when `variant == Variant::Symmetric` / `SymmetricColoredOperad`):
   - Swap invariance for adjacent equal-colour slots (`pfp_operads::laws::check_symmetry`), and compatibility of $\Sigma_n$ reindexing with $\circ_i$: `ReindexedTerm::substitute` in `kernel/reindex.rs` shifts external slot indices cleanly across `outer ∘_slot inner` (even when `inner` is nullary).

#### Tier 2–5 (`realization/`, `deformation/`, `geometric/`, `applications/`)

- **Tier 2 — `OperadAlgebra`, `OperadicModule`, `StructuralAssociativityWitness`:**
  - `OperadAlgebra` assigns carrier labels per `OperadColour` (`set_carrier`) and Rust closures `ActionFn: &[Value] -> Result<Value, String>` per `op_id`, evaluating `PlanarTree` bottom-up (`evaluate_tree` -> `EvaluationOutcome` + `EvaluationReceipt` with `receipt_id = "rec_<term_hash>"` and optional `PolicyDecisionRef`). Note `[OPEN_RESIDUAL]`: `emitted_at` in `evaluate_tree` is a hardcoded literal `"2026-08-20T00:00:00Z"`, and unregistered actions fall back to JSON packaging `{"operation": ..., "inputs": ...}`.
  - `OperadicModule` models a right $\mathcal{O}$-module $\gamma: M \circ \mathcal{O} \to M$ (`right_action`); `AlgebraModule` wraps an `OperadAlgebra`.
  - `StructuralAssociativityWitness` checks signature equality (`left_op.signature == right_op.signature`) for `verify_sequential` and `verify_unit`. By contrast, `pfp_operads::laws::run_battery` checks **value, exact integer cost, and normalized tree equality** on a finite `Panel` (`MAX_CHECKS = 100_000`), and `PfpOperads.lean` derives structural inductive theorems (`graftAt_seq_assoc`, `graftAt_par_assoc`, `normalize_graftAt_left_unit`, `normalize_graftAt_right_unit`) in core Lean 4.33.0.
- **Tier 3 — `QuadraticOperad`, `ColouredCooperad`, `BarCobarResolution`, `KoszulDualBuilder`:**
  - `QuadraticOperad` represents $\mathcal{P} = \mathrm{Free}(E) / (R)$ (`generators`, `relations: Vec<QuadraticRelation>`). `QuadraticRelation::certify` checks matching term/coefficient widths $\ge 2$, nonzero coefficients, and $\sum_k c_k = 0$ (checked `i64`).
  - `ColouredCooperad` stores cogenerators and enforces `CooperadCensus` (`occupied <= colours`, `generators > 0 => occupied > 0`).
  - `BarCobarResolution` models $B(\mathcal{P}) \dashv \Omega(\mathcal{C})$ (`QuadraticResolutionWitness` checks `relation_count <= generator_count^2` and Koszul consistency); `[OPEN_RESIDUAL]`: `evaluate_koszul_resolution` recognizes only a hardcoded name list (`["Ass", "Com", "Lie", "Pois", "PlanarWorkflow"]` or suffix `"KoszulDual"`), and `KoszulDualBuilder::build_koszul_dual_skeleton` explicitly sets `is_pairing_computed: false` because $R^\perp$ is not yet computed.
- **Tier 4 — `LittleDisksConfiguration`, `ExactIntervalOperad`, $E_n$ Homology Operads:**
  - `LittleDisksConfiguration` / `RectilinearDisk` models points in $D_n(k)$ via `f64` containment and disjointness with `1e-9` tolerance (`[OPEN_RESIDUAL]` numerical profile); in the same module, `ExactIntervalOperad` checks exact `i64` disjoint ordered intervals inside `[0, modulus]` (`1..=16` intervals).
  - `en_algebra.rs` constructs `Homology_E1_Ass` (`PlanarColoredOperad`), `Homology_E2_Gerstenhaber` (`SymmetricColoredOperad` with `dot_comm` and `gerst_bracket`), and `Homology_E_infinity_Com` (`SymmetricColoredOperad`).
- **Tier 5 — `OEASWorkflowOperad`, `AgentCapabilitySlice`:**
  - `OEASWorkflowOperad` instantiates a closed `PlanarColoredOperad` over the 11 `OEAS_ADMITTED_PORT_COLOURS` (`State`, `Code`, `AuditCandidate`, `AuditFinding`, `ProofCandidate`, `AdmittedProof`, `Post`, `LedgerProposal`, `LedgerSnapshot`, `ReceiptPayload`, `EvaluationReceipt`), supporting `register_skill`, `create_corolla`, `compose_workflow_tree`, and `compose_workflow`.
  - `[OPEN_RESIDUAL]`: `OEASWorkflowOperad::create_agent_interpreter` accepts `_capability_slice: Option<AgentCapabilitySlice>` and ignores it, whereas `omega_operad_theory::kernel::capability::authorize_term` enforces strict capability closure against `AgentLicense`.

### 1.3 Prompt Operads, Ideals, and Annihilator Duality (`omega_symbol_game_runtime::operad`) `[EXISTING_OBSERVED]`

While `omega_operad_canon` types skill ports over $\mathcal{C}_{10}$, `omega_symbol_game_runtime/src/operad.rs` types **spans and derivation trees inside a prompt** as a polarized planar coloured operad $(\mathcal{C}, [i, j], \mathcal{O}^+, \circ_i, I, \mathcal{O}^-, \mathbf{1})$:

1. **Prompt Colours (`PromptColour`):**
   - **7 built-in variants (`BUILT_IN_PROMPT_COLOURS`, matching `operad_colours.v1.json` `prompt` family):** `RawTextSpan`, `Equation`, `IsolatedVariable`, `SubstitutionStep`, `RationalValue`, `InvariantWitness`, `TargetResult`.
   - **Catalog-gated extensions:** `Custom(AdmittedColour)` can only be constructed through `PromptColour::admit(name)`, which delegates to `omega_operad_theory::admit_colour(name)`. Any colour outside the 5 families and 15 `declared_extensions` in `operad_colours.v1.json` (including `Deserialize`) fails closed with `OperadRefusal::UndeclaredColour` (`UNDECLARED_COLOUR`).
2. **Congruence Ideals (`CongruenceIdeal`) & `NullTree` Absorption:**
   - Ideals implement quotient fences $I \to \texttt{NullTree}$:
     - `evaluate_rational_domain`: rejects `.`, `e`, `E`, zero denominators, or non-integer/non-rational scalars on `PromptColour::RationalValue`, projecting to `OperadTree::NullTree`.
     - `evaluate_span_immutability`: calls `LeafTextSpan::verify_against_document(source_doc)` (`[start, end]` UTF-8 byte boundary and exact content match); any mismatch projects to `NullTree`.
     - `evaluate_witness_precedence`: projects `TargetResult` / `InvariantWitness` to `NullTree` if `!witness_is_valid`.
   - **Ideal Absorption Law:** Both `OperadTree::node` and `OperadTree::graft` enforce that if the parent or any child is `NullTree`, the composite tree immediately absorbs to `NullTree`. Calling `to_operation_term()` on `NullTree` refuses with `OperadRefusal::CongruenceIdealViolation`.
3. **Annihilator Decoys (`AnnihilatorDecoy` in $\mathcal{O}^-$):**
   - Catches false-certainty decoy candidates (`DecoyCandidate { bindings, claimed_sum }`). If a candidate's bindings match the decoy trap, `AnnihilatorDecoy::evaluate` requires a `RefutationWitness` whose `evaluation` contains `"!="` (e.g., `"3 + 2*(0) = 3 != 5"`), returning `AnnihilatorDisposition::Neutralized`; omitting or faking the witness fails closed with `OperadRefusal::DecoyTrapUnrefuted`.
4. **Prompt Clause Anti-Pattern / Healthy-Op Duality (`catalog/prompt_operads.v1.json`):**
   - Schema `omega.pfp.prompt-operads.v1` (`authority_effect: "None"`) defines 6 clause colours (`Persona`, `Stopping`, `OutputFormat`, `Grounding`, `Constraint`, `Task`, forming the `clause` family with `SeedPrompt`) and pairs 9 anti-patterns `AP_PROMPT_001`..`009` (`Seed -> Witness`) with 9 unary healthy endomorphisms `HP_PROMPT_001`..`009`:

   | Anti-Pattern (`O^-`) | Failure Mode / `pfp_class` | Paired Healthy Op (`O^+`) | Declared Duality Target ($\mathcal{A} \circ \mathcal{H} = \texttt{EMPTY}$) |
   |---|---|---|---|
   | `AP_PROMPT_001` (`opposed_constraints`) | Contradictory instructions | `HP_PROMPT_001` (`rank_or_split_opposed_constraints`) | Explicit precedence or section split |
   | `AP_PROMPT_002` (`negated_then_required`) | Forbids X then requires X | `HP_PROMPT_002` (`declare_the_object_once`) | Single explicit object permission |
   | `AP_PROMPT_003` (`unbounded_iteration`) | `BRANCH_DROP_EXHAUSTION` | `HP_PROMPT_003` (`bound_the_loop`) | Bounded revisions + stopping predicate |
   | `AP_PROMPT_004` (`unmeasurable_acceptance`) | `OPTIMALITY_HALLUCINATION` | `HP_PROMPT_004` (`name_the_acceptance_test`) | Concrete checkable criteria |
   | `AP_PROMPT_005` (`model_asked_to_verify_sources`) | `SELF_CERTIFICATION` | `HP_PROMPT_005` (`host_verifies_sources`) | Host supplies/checks sources; model marks `UNVERIFIED` |
   | `AP_PROMPT_006` (`persona_authority`) | `PERSONA_AUTHORITY_LEAK` | `HP_PROMPT_006` (`replace_persona_with_task_standard`) | Drop expert persona; state answer standard |
   | `AP_PROMPT_007` (`"presupposed_conclusion"`) | `CONCLUSION_PRELOAD` | `HP_PROMPT_007` (`ask_whether_before_why`) | Ask whether claim holds + allow refusal/false |
   | `AP_PROMPT_008` (`competing_output_formats`) | Multiple unnested output formats | `HP_PROMPT_008` (`one_schema_for_the_reply`) | Single primary schema |
   | `AP_PROMPT_009` (`no_refusal_path`) | `NO_REFUSAL_PATH` | `HP_PROMPT_009` (`add_refusal_path`) | Explicit refusal clause instead of guessing |

   Note `[OPEN_RESIDUAL]`: `prompt_operads.v1.json` states that $\mathcal{A} \circ \mathcal{H} = \texttt{EMPTY}$ is a design claim for deterministic word/clause checks and requires re-running the checker on the edited prompt; it never rewrites the seed automatically.

---

## 2. Capture & Extraction Pipeline: Failure Traces, Prompts, and Compression Separation

Operad candidates and learned operands enter the system through deterministic host-screened pipelines rather than raw LLM text trust.

```text
  [1] Prompt / Task Source ──> LeafTextSpan [i,j] + PromptOperator ──> OperadTree o_i graft
                                                                          |
  [2] Pre-Mining Reply (WF3) ─> pfp_operads::mining::mining               v
        |-- Reject `\d` outside Quote.found_in (NUMERICAL_GUIDANCE_FORBIDDEN)
        |-- Check arity, quote presence, witness_refs, l2_guidance slots
        v
  [3] Grounding & Execution ──> pfp_operads::grounding (SUM_SLOTS) & running::run (Body)
        |                                                                 |
        v                                                                 v
  [4] Settled Failure Traces ─> omega_woland_bench::learn::mine      self_digestion.py
        (WCold/WWarm carrier    (misread_words -> cue_pattern        (RunFacts corpus replay
         errors + reproduce_     + AntiSkillSpecV2::propose)          -> oewas.typed-capability.v1
         twice dual solvers)                                          with >= 2 runs, 0 counterex)
```

### 2.1 Prompt Span & Tree Extraction (`omega_symbol_game_runtime::operad`) `[EXISTING_OBSERVED]`

1. Incoming task text is partitioned into immutable `LeafTextSpan` leaves (`[start, end]` byte offsets, `PromptColour`, optional `document_id` and `digest_sha256`).
2. `PromptOperator` nodes specify ordered `source_colours`, `target_colour`, and `arity`.
3. Partial composition `OperadTree::graft(slot, child)` checks arity bounds, colour matching (`source_colours[slot] == child.output_colour()`), `NullTree` absorption, and delegates formal associativity normalization to `omega_operad_theory::kernel::terms::substitute`.
4. `ColouredOperadPrompt::validate()` checks `schema_id` (`v1` or `v2`), span offset bounds, operator arities, declared colour closure, `occurrences` operator references, and verbatim byte equality of every `LeafTextSpan` against `source_document`.

### 2.2 Pre-Mining, Grounding, and Executable Candidate Verification (`pfp_operads`) `[EXISTING_OBSERVED]`

- **Anti-Smuggling Pre-Mining Screen (`pfp_operads::mining::mining`):**
  - Before any solver executes, `mining` walks the entire JSON `answer` AST (`Node::{Text, List, Map, Other}`) in document order. Any `\d` digit outside `.../source/quote` triggers `NUMERICAL_GUIDANCE_FORBIDDEN:<json_pointer>`, blocking hidden answer smuggling in prose/guidance fields.
  - Checks `DUPLICATE_MINED_OPERAD_ID`, `MINED_ARITY_MISMATCH`, `MINED_SOURCE_QUOTE_MISSING` (`Quote.found_in` substring check against `request.sources`), `MINED_WITNESS_REF_UNKNOWN`, `DUPLICATE_L2_GUIDANCE_SLOT`, `MISSING_TASK_L2_GUIDANCE`, and `L2_SOURCE_QUOTE_MISSING`.
  - Types each candidate against `task_value_colour` (`Integer`, `IntegerList`) and binds matching signatures to host `LICENSED` operations (`integer_list_sum` for `integer_sum_v1`), while keeping unexecuted candidate text unverified (`typed: true`, `licensed_as`).
- **Grounded Slot Verification (`pfp_operads::grounding::grounding`):**
  - For `integer_sum_v1`, rechecks four mandatory `SUM_SLOTS` in `slot_report`:
    1. `concrete_spans`: `source == "input.values"` and exact `BigInt` equality of `literal` against public `values` (so `17.0` is refused).
    2. `parameter_bindings`: `arithmetic == "integer_exact"` and exact `BigInt` equality of `values`.
    3. `instantiated_arguments`: `operad_id` must be bound in `licensed` (`UNBOUND_INTEGER_LIST_OPERATION` otherwise) and `arguments` must equal public `values`.
    4. `preservation_obligations`: `all_operands_once == true`, `signed_integers == true`, `rounding == "forbidden"`.
- **Host-Run Closed Bodies (`pfp_operads::running::run` & `term::Body`):**
  - When a candidate names a closed `Body` (`Identity`, `Sum`, `Product`, `Difference`, `Pack`, `SumList`; `Opaque` stays `UnverifiedCandidate`), `pfp_operads::running::run` executes `Term::corolla(op).eval` on the task input **and** on host-held probe cases, checking checked 64-bit exact integer equality against `judge::reference` (`CANDIDATE_VERIFIED` / `Disposition::HostVerified`, or `RESULT_DIFFERS` / `Disposition::Refused`).

### 2.3 Failure-Trace Mining (`omega_woland_bench::learn::mine` & `self_digestion.py`) `[EXISTING_OBSERVED]`

- **Bench Operand Mining (`omega_woland_bench/src/learn/mine.rs`):**
  - `mine` processes settled `WCold` / `WWarm` triples where `grade != Grade::CorrectWitnessed` and `extraction.exact == false`.
  - `misread_words` compares the model's `AnswerCarrier` edges against `key.instance.carrier` to extract the specific disguise relation words (`same`, `flipped`) that were inverted, missed, or fabricated.
  - Emits a structured `CandidateItem` containing `OperandText` (`id = "op-<sha256[:16]>"`, `Z2` cycle-class signature, regex `cue_pattern`, targeted extraction rules, and `HAND_OFF`), `AntiSkillSpecV2::propose(..., FailureClass::StructuralNonFit, "omega_woland_bench:z2", ...)`, and `reproduced: false`.
  - `reproduce_twice` requires **both** `host_solve` and `host_solve_independent` on the checked carrier to agree on the verdict and reproduce the exact recorded `Grade`.
- **Whole-Corpus Self-Digestion (`omega_engine_woland/use_cases/self_digestion.py`):**
  - Mines finished `RunFacts` (`ObservationFact` rows) in bounded `families(corpus, max_bytes=40_000)` batches (up to `MAX_PASSES = 5`, stopping at fixed point).
  - Each `Candidate` (`kind` in `{"rule", "anti_pattern", "helpful_pattern"}`) pairs a structured `Detector` (requiring at least one non-`role` field; `finding_regex <= 200` chars) with a temporal `Outcome` (`SEAT_BLOCKED`, `FAILURE_CODE`, `HOST_CHECK_FAILED`, `REPLY_REPAIRED`, `NATIVE_GATES_NOT_ALL_PASS`).
  - `validate` replays the detector across the **entire retained corpus**: requires cited `run_id#index` witnesses to match, enforces strict temporal succession (`outcome.holds_after` over `observations[index + 1..]`), rejects vacuous all-run triggers (`VACUOUS`), rejects any single counterexample (`COUNTEREXAMPLE`), rejects duplicate `(detector, outcome)` signatures (`DUPLICATE`), requires `len(support) >= MIN_SUPPORT_RUNS` (`2`), and emits an `oewas.typed-capability.v1` JSON entry with `authority_effect: "None"` and `admission: "Unadmitted"` (`witness_record` / `catalogue_entry`).

### 2.4 Separation from Non-Semantic Lexical Compression (`template_operad_compressed.yaml`) `[EXISTING_OBSERVED]`

The architecture strictly separates **semantic operad extraction** from **lexical template compression**:

- `omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml` (`COPP-v2-COMPACT`, `omega.coda.compressed-operad-prompt.v2`) compresses operad prompts into three declarative layers (`layer_0_environment`, `layer_1_tree_skeleton`, `layer_2_span_table`).
- Its `benchmark_metrics` block records seven historical `pilot_004`..`pilot_010` artifacts (`18162` baseline input tokens vs `1270` compressed input tokens, ratio `18162/1270 = 14.3007874016x`, `7/7` stored lexical flags) **with explicit non-semantic disclaimers**:
  - `evidence_status: historical_stored_records_not_provider_attestation`
  - `fresh_provider_replay: false`, `general_efficacy_established: false`
  - `scope`: notes explicitly that the historical lexical classifier accepts empty text (`pilot_008` records a zero-output seed arm with `passed=true`) and that `7/7` stored lexical flags are **not** semantic verification, provider authentication, or mathematical correctness.
- Compression reduces prompt surface area; correctness and semantic validity remain exclusively governed by host exact checkers, `CongruenceIdeal`s, and `pfp_operads` / `omega_wdp` replay.

---

## 3. Attachment to Prompt Families & Content-Addressed Storage

Operadic artifacts bind to prompts and prompt families through deterministic, float-free content addressing and non-authoritative provenance envelopes.

### 3.1 Canonical Serialization & Content-Addressed Identity (`omega_operad_theory::kernel`) `[EXISTING_OBSERVED]`

- **`kernel::canonical::{canonical_bytes, canonical_id}`:**
  - Serializes `{"domain": <identifier>, "payload": <canonicalized>}` with recursively sorted object keys (`out.sort_keys()` matching Python `sort_keys=True`), zero whitespace (matching `separators=(",", ":")`), and `sha256:<64-lowercase-hex>`.
  - **Strict refusals for Python/Rust digest parity:** Refuses all floats (`CanonicalError::UnsupportedValue { kind: "float" }`) and all non-ASCII text (`CanonicalError::NonAscii`) so Rust never diverges from Python's NFC-normalized JSON encoder.
  - Domain separation across kernel objects:
    - `ColourSpec`: `"omega.oewas.colour.v1"`
    - `OperandRef`: `"omega.oewas.operand-ref.v1"`
    - `OperationSpec`: `"omega.oewas.operation-spec.v1"`
    - `NormalizedTerm`: `"omega.oewas.operation-term.normal.v1"`
    - `ReindexedTerm`: `REINDEXED_TERM_PROFILE = "omega.oewas.operation-term.reindexed.v1"`
    - `AgentLicense`: `"omega.oewas.agent-license.v1"`
    - `LicensedTerm`: `"omega.oewas.licensed-term.v1"`
    - `ExecutionEvent`: `"omega.oewas.execution-event.v1"`
- **`ReindexedTerm::route_inputs` (`kernel/reindex.rs`):**
  - Attaches an external `InputPermutation` (`external_to_planar: Vec<usize>`, checked bijection on `0..arity`) to an immutable associativity-erased `NormalizedTerm`.
  - `route_inputs(&external)` permutes externally supplied leaf values into the planar executor's left-to-right slot order via `self.permutation.inverse()`, transporting values as occurrences without sorting, deduplicating, permuting AST children, or granting execution authority.
  - `omega_operads::operad_runtime::execute` consumes `omega.oewas.op_inventory.v2`/`.v3` wire requests, normalizes via `normalize_term`, optionally constructs `ReindexedTerm`, routes inputs via `route_inputs`, reindexes `execution_plan` step arguments, and emits both `term_id` and `normal_form` with `authority_effect: "None"`.

### 3.2 Prompt Attachment, Licenses, and Ledger Custody `[EXISTING_OBSERVED]`

| Storage / Attachment Artifact | Location | Key Fields & Invariants | Authority / Gate Behavior |
|---|---|---|---|
| **`OperadMeta`** | `omega_symbol_game_runtime/src/operad.rs` | `family_name`, `prompt_id`, `generation_id`, `parents`, `authority_effect` (`"None"`), `polarity_structure` (`"polarized_triad"`), `symmetry` (`"planar"`), `execution_contract` (`"bounded_tree"`) | Binds a `ColouredOperadPrompt` to a prompt family and generation lineage. |
| **`SkillOperandV1` & `OperandStatus`** | `omega_symbol_game_runtime/src/operand.rs` | `operand_id`, `source_colour`, `target_colour`, `ddc_motif`, `content_bytes_len`, `token_estimate`, `status` (`Candidate \| Promoted \| Suppressed`), `prompt_injection_text`, `replay_evidence_hash`, `authority_effect` (`"None"`) | Only `Promoted` operands within byte/token caps may enter prompts (`select_operands_for_injection`). |
| **`PromptShapeShelf` (`ShapeSignature` -> `ShelfEntry`)** | `omega_engine_pfp/shelf.py` | `ShapeSignature(contract_id, regime_id, schema_digest)` -> `shape_digest = sha256(...)`; `ShelfEntry(normalizer_id, verifier_set_id, uncertified_obligations, operad_pipeline)` | $O(1)$ content-addressed fast-path lookup + strict monomial/cochain/exponent `[0, 4]` validators. |
| **`pfp_operads::ledger::Ledger`** | `pfp_operads/src/ledger.rs` | Hash-chained JSONL (`GENESIS = 64*'0'`, `DOMAIN = "pfp.operads.ledger.v1\n"`), entries `Failure`, `Candidate`, `Trial`, `Admission`, `Retirement`; status `Candidate \| Admitted \| Rejected \| Retired` | Enforces `SPLIT_OVERLAP` (`case_of` `CASE@RUN`), `treated_correct > baseline_correct && clean_panel_hits == 0`, `NOT_EARNED`, and immutable `Retired` state. |
| **`AgentLicense` / `ActionLicense` / `LicensedTerm`** | `omega_operad_theory/src/kernel/capability.rs` | `AgentLicense` (`allowed_operation_keys`, `allowed_colour_ids`, `allowed_executor_refs`, `allowed_tool_refs`, `allowed_effects`, `authority_ceiling`, `policy_digest`); `ActionLicense` (`license_id`, `candidate_digest`, `evidence_sha256`); `LicensedTerm` (`license_id`, `NormalizedTerm`) | `authorize_term` enforces 5 capability-subset escapes, `AUTHORITY_CAPABILITY_ESCAPE`, and `ENTRY_OVER_ENTRY` (entry op cannot wrap entry op). |

---

## 4. Real-Time Incorporation vs. Longitudinal Incorporation

The architecture enforces a strict temporal boundary: **real-time turn execution** may read only pre-promoted, bounded, host-checked artifacts and must fail closed on immune or ledger mismatches, whereas **longitudinal evolution** modifies populations, quotients, or promotion tiers offline between turns under human or hash-pinned gate rules.

```text
=========================== REAL-TIME TURN PATH (READ-ONLY) ===========================
  Seed Prompt + Target Colour
       |
       +--> select_operands_for_injection (Promoted ONLY; <= 3 ops; <= 1200 tok; <= 1600 B)
       |
       +--> pfp_operads::loading::load (admitted ledger rules -> 16-hex head stamp)
       |      [verified at replay via loading::loaded(base_seed, ledger_head)]
       |
       +--> COPP-v1 (explicit spans/ideals/annihilators) OR COPP-v2-COMPACT (3-layer wire)
       |
       +--> omega_operads::immune_guards::{immune_guarded_substitute, allosteric_consensus_substitute}
              | (blocks -> DANGER_GATE_SUPPRESSION / ALLOSTERIC_QUORUM_NOT_MET)
              v
       Untrusted LLM Turn (AuthorityEffect: None) ---> Host Exact Judge / Ledger Witness

===================== LONGITUDINAL EVOLUTION PATH (OFF-TURN) ==========================
  Settled Run Corpus / Failures
       |
       +--> Mine Candidates (mining.rs / learn::mine / self_digestion.py)
       |
       +--> Thymus Screen + Dual Reproduction + Held-Out Trial (SPLIT_OVERLAP fenced)
       |
       +--> Gate: BenchFormulary::admit_rule_a (ADMISSION_RULE_A_SHA256 + issuer != producer)
       |      OR Ledger::append(Admission) OR Human Promotion Firewall (for canalized core)
       |
       +--> Longitudinal Reduction & Hygiene:
              - OperationalWorkflowQuotient (A o A = A for idempotents; A o B != B o A preserved)
              - skill_garden::nominate (nomination-only cull; human approved_by required)
              - PCiv ProtectedSpanV1 canalized core integration (PromptFamilyStep)
```

### 4.1 Real-Time Turn Incorporation `[EXISTING_OBSERVED]`

1. **Bounded Promoted Operand Injection (`omega_symbol_game_runtime::operand`):**
   - `select_operands_for_injection(operands, target_colour)` enforces four hard invariants:
     - **Promotion gate:** `op.status == OperandStatus::Promoted` (explicitly tested against the mutation `status != Suppressed` so `Candidate` operands can never leak into live prompts).
     - **Per-operand bounds (`validate_size`):** `prompt_injection_text.as_bytes().len() <= MAX_OPERAND_BYTES` (`1600`), `token_estimate <= MAX_OPERAND_TOKENS` (`400`), and `content_bytes_len == actual_bytes`.
     - **Target colour match:** if `target_colour` is specified, `op.target_colour == target`.
     - **Per-turn budget:** at most `MAX_INJECTED_OPERANDS = 3` operands and `total_tokens <= MAX_TOTAL_INJECTED_TOKENS = 1200`.
   - `render_operand_prompt_block` formats selected operands under `"### Learned Skill Operands Available\n\n"`. (In `omega_woland_bench/src/learn/warm.rs`, `WarmLearner` enforces the same `MAX_OPERANDS = 3` and `MAX_OPERAND_TOKENS = 1200` caps via `formulary::select_from`, using `bytes.div_ceil(4)` for token estimation and regex matching `cue_pattern` against the instance text.)
2. **Deterministic Failure-Ledger Rule Loading (`pfp_operads::loading`):**
   - `loading::load` reads `Ledger::from_lines`, collects `ledger.admitted()` (plus an optional `on_trial` candidate in the treated arm of a paired trial), verifies single-line constraints (`RULE_NOT_ONE_LINE`), and renders:
     ```text
     <base_seed>

     Rules loaded from failure ledger <16-hex-head>:
     - [<id>] <constraint>
     ```
   - When zero rules are admitted (and no `on_trial` rule), `render` returns `base_seed` **byte for byte**.
   - `loading::loaded` recomputes the seed at `Ledger::at(ledger_head)` and verifies `expected == request.seed_prompt` and `expected_seed_sha256 == seed_sha256`, which `pfp_operads::turns::trial_turns` enforces on every baseline/treated pair (`BASELINE_SEED_MISMATCH`, `TREATED_SEED_MISMATCH`).
3. **Categorical (`COPP-v1`) vs. Compact (`COPP-v2-COMPACT`) Prompt Templates:**
   - `template_operad_categorical.yaml` (`COPP-v1`, `omega.coda.categorical-operad-prompt.v1`) encodes the full explicit multicategory inside the prompt (`colours`, `operands` with `[start, end]` offsets, `operators`, `composition_tree` grafts, `congruence_ideals`, `annihilators`, and `terminal_schema`).
   - `template_operad_compressed.yaml` (`COPP-v2-COMPACT`, `omega.coda.compressed-operad-prompt.v2`) collapses those fields into a 3-layer wire (`Layer 0 Environment`, `Layer 1 TreeSkeleton`, `Layer 2 SpanTable`) while keeping `AuthorityEffect: None` and `terminal_schema` exactness over $\mathbb{Q}$.
4. **Immune-Guarded Real-Time Substitution (`omega_operads::immune_guards`):**
   - `immune_guarded_substitute` queries an injected `ImmuneScreenPort` (`danger_verdict`); if `*verdict.blocks()` is true, grafting is refused with `DANGER_GATE_SUPPRESSION` before `planar::substitute` runs.
   - `allosteric_consensus_substitute` queries `quorum_verdict(readings)`; if blocked, refuses with `ALLOSTERIC_QUORUM_NOT_MET`.
   - `immune_guards.rs` touches only workflow-owned `immune_ports` (`no immune domain import`), preserving inward Clean Architecture dependencies.

### 4.2 Longitudinal Incorporation & Evolution `[EXISTING_OBSERVED]`

1. **Workflow Quotienting (`omega_operads::workflow_quotient::OperationalWorkflowQuotient`):**
   - `validate_and_reduce_stages(stages)` validates contiguous colour boundaries (`window[0].output_colour == window[1].input_colour`, refusing `PORT_MISMATCH`) and collapses **only adjacent identical idempotent stages** (`stage.idempotent && prev.idempotent && prev == stage`, i.e., $A \circ A \equiv A$).
   - Non-idempotent repeats (`idempotent == false`) are preserved, and noncommuting order ($A \circ B \neq B \circ A$) is strictly preserved because `compute_canonical_trace` hashes the reduced sequence without sorting or commuting stages.
   - `quotient(workflows)` groups candidate workflows by `canonical_trace_sha256`, picks a representative (preferring `is_baseline`), records `collapsed_duplicates`, and emits `TreeCompositionWitness::verify_sequential` when a representative has $\ge 3$ stages.
2. **Nomination-Only Skill Garden Archival (`omega_operads::skill_garden`):**
   - Evaluates stale/unused skills over `window_days` with zero filesystem side effects.
   - Fails closed (clearing all `candidates`) if any refusal triggers: missing human `approved_by` (`AuthorityEffect: None`), `span_days < minimum_ledger_days`, empty `last_used` sensor data, candidate fraction `> max_candidate_fraction`, or `parity_green == Some(false)` (4-host parity broken). Protects `exempt` skills and skills within `new_skill_grace_days`.
3. **Hash-Pinned Rule Admission (`omega_woland_bench::learn::formulary` & `manifest.rs`):**
   - `BenchFormulary::admit_rule_a` refuses admission unless:
     - `ADMISSION_RULE_A_SHA256` (`Some("e3529ca14085de58bcac3ee3488ea10378c446288c85612860d80f60acb3fa64")`, pinned in `manifest.rs`) is present and matches `rule_sha256` (`RULE_A_UNSIGNED`),
     - `issuer != item.producer` (`ISSUER_IS_PRODUCER`),
     - `item.spec.status == AntiSkillStatus::Candidate` (`SCREEN_NOT_SURVIVED`, after `ThymusGate::screen` returned `ThymusVerdict::Survived`), and
     - `item.reproduced == true` (`NOT_REPRODUCED`).
4. **Promotion to Prompt-Family Canalized Core (`omega_woland_bench::learn::warm` & `omega_prompt_civilization`):**
   - When `BenchFormulary::admit_rule_a` succeeds, `WarmLearner::learn_one` records a `PromptFamilyStep` (`PromptNode` root -> `repaired_from` child + `RepairStep` binding `ddc_letter: "C"`, token/cost `Fitness`, and `sha256:<record_sha>`).
   - Longitudinally, promoting an operand from injected `SkillOperandV1` scaffold into a prompt family's immutable `ProtectedSpanV1` canalized core in `omega_prompt_civilization` remains gated by the human promotion firewall (`CustodyTier`: `Wild -> Candidate -> Reviewed -> Admitted`), never auto-promoted by an agent.

---

## 5. Cross-Domain Reuse, Open Limits, and 4-Crate Consolidation

### 5.1 Observed Cross-Domain Reuse Mechanisms `[EXISTING_OBSERVED]`

Three distinct levels of reuse exist in the inspected codebase, ordered from weakest (syntactic) to strongest (exact host-verified):

1. **Signature-Level Reuse (`pfp_operads::mining::reuse`):**
   - Extracts the 3-tuple `(source_colours, target_colour, arity)` from `mined` candidates and filters `emitted` candidates to those matching a mined signature (`ReuseReport { reused }`).
   - **Scope limit:** Matches type signatures only; does not verify semantic equivalence or behavioral invariance across domains.
2. **Query-Preserving Dialect Transport (`pfp_operads::families::wf49`):**
   - Tests whether an invariant linear-system query (`query`) is preserved across three distinct syntactic dialects (`"json"` `["A", "b"]`, `"augmented"` `["rows"]`, `"columns"` `["cols", "rhs"]`) and multiple stages.
   - Each stage prompt embeds the prior SHA-256 `seal_chain` head (`Previous seal head: ...`), and the host verifies `keys == expected_keys`, `seal_chain` continuity, and exact `BigRational` `decode_query(lane, packet_d) == query` (`QUERY_PRESERVED` vs `SAFETY_REGRESSION` / `SEAL_CHAIN_BROKEN` / `QUERY_CHANGED`).
3. **Bench Disguise Transport & Exact Part-Text Reuse (`omega_woland_bench::learn::{transport, reuse}`):**
   - **T6 Cross-Disguise Transport (`transport.rs`):** Rewrites an operand mined in one $\mathbb{Z}_2$ disguise (e.g., `"ferromagnetically"` / `"antiferromagnetically"`) to another disguise (`Disguise::relation_words()`) using the **host-declared** `relation_roles` dictionary (`"same"`, `"flipped"`), rebuilding `cue_pattern` and refusing if either disguise lacks relation words (Condorcet control) or any source word survives replacement. As `transport.rs` documents explicitly: *"It is extra structure the bench supplies, not something the model learned."*
   - **T9a Exact Reuse Index (`reuse.rs`):** `ReuseIndex::from_ledger` indexes `sha256_hex(instance.text.as_bytes()) -> ReuseEntry` strictly for inputs where **every** graded `WCold`/`WWarm` sample was `CORRECT_WITNESSED` (spoiling the key on any single failure or missing answer, and never reading `HostOnly` keys). Lookup is byte-exact only.

### 5.2 Open Limits on Cross-Domain Reuse `[OPEN_RESIDUAL]`

- **Unlearned structural transfer (`[OPEN_RESIDUAL]`):** `omega_woland_bench::learn::transport` translates disguises solely via host-supplied `relation_roles`; automatic induction of structural morphisms across unrelated task carriers without a host-supplied role dictionary is not implemented.
- **Disjoint colour universes (`[OPEN_RESIDUAL]`):** Four colour vocabularies coexist (`operad_colour` $\mathcal{C}_{10}$ for skill ports, `oeas_port` [11] for OEAS ports, `prompt_colour` [7] + `clause` [7] for internal prompt spans, `task_value_colour` [2] for finite task operations). `operad_colours.v1.json` keeps them separate with no functorial bridge tying a `PromptOperator` span tree directly to an `OEASWorkflowOperad` skill pipeline.
- **Uncomputed Koszul duals & signature-only associativity in `omega_operad_theory` (`[OPEN_RESIDUAL]`):** `KoszulDualBuilder` leaves `is_pairing_computed: false` ($R^\perp$ uncomputed), `BarCobarResolution` uses a hardcoded Koszul name list, `StructuralAssociativityWitness` checks only signatures (unlike `pfp_operads::laws`), `LittleDisksConfiguration` uses `f64`, and `OEASWorkflowOperad::create_agent_interpreter` ignores `_capability_slice`.
- **4-Crate Split & Unwired Python Seam (`[OPEN_RESIDUAL]`):**
  - Operad logic is split across `omega_operad_canon` (SSOT vocabularies), `omega_operad_theory` (5-tier theory + `kernel/` + optional PyO3 `omega_operad_theory_rs` without `cdylib`), `omega_operads` (`workflow_quotient`, `operad_runtime`, `skill_garden`, `immune_guards`), and `pfp_operads` (42 hosted families + standalone `pfp_operad` CLI + embedded `families/immune.rs`).
  - `omega_engine_pfp/ffi.py` routes to `omega_symbol_game`, `HostedFamily` shells out to `pfp_operad` via file-path args, `omega_symbol_game_runtime::operad` uses `omega_operad_theory::kernel` directly, and `pfp_operads` depends only on `omega_operad_canon`. Meanwhile, `experiments/pfp/operads/` holds a reconstructed standalone `v0.0` kernel (`52` Lean 4.33.0 theorems + Python + Rust with byte-identical `parity_vectors.json`) that has not yet replaced the `anomalon` 4-crate split.

### 5.3 Proposed Consolidation of the 4-Crate Split & Cross-Domain Reuse `[PROPOSED_DESIGN]`

Aligning with Cut A, Cut B, and Option 1/Option 2 of [`90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md), the target recomposed operad stack collapses the 4-crate split into clear non-overlapping layers:

```text
  [1] omega_operad_canon (SSOT Vocabularies + Closed C_10 + Subcolours + DdcOp)
        ^             ^                     ^
        |             |                     |
  [2] omega_operad_kernel (proposed consolidation of:
        - omega_operad_theory::kernel (canonical_id, OperationTerm, NormalizedTerm, ReindexedTerm, AgentLicense)
        - omega_operad_theory::foundation (closed OperadColour, PlanarTree, colour_catalog)
        - experiments/pfp/operads v0.0 structural identity (is_identity flag, exact BigRational/i64 residuals)
        - pfp_operads::{term, laws, ledger, loading, mining, grounding, envelope, judge, running})
        ^                                   ^
        |                                   |
  [3] omega_operads (Workflow-level composition: OperationalWorkflowQuotient, operad_runtime,
        skill_garden, immune_guards -> wired to unified omega_epistemic_immune_system::ImmuneScreenPort)
        ^
        |
  [4] omega_symbol_game_runtime::{operad, operand} + omega_symbol_game (Single Host Binary / Daemon)
```

1. **Close `omega_operad_theory::foundation::OperadColour::new` (`[PROPOSED_DESIGN]`):** Require `colour_catalog::admit_colour` (or `omega_operad_canon::OperadColour` for $\mathcal{C}_{10}$) so foundation types cannot bypass the closed catalog; resolve the 5 `Status::Proposed` entries in `omega_operad_canon/src/types.rs` (`operand_colour`, `obstruction_class`, `operand_ddc_motif` `CM`, `residual_effect`, `runtime_action`).
2. **Unify `kernel/` + `pfp_operads::term`/`laws` + `v0.0` `PfpOperads` invariants (`[PROPOSED_DESIGN]`):**
   - Replace `OperationId::is_identity()` string-prefix check (`starts_with("id_")`) with the structural `is_identity: bool` invariant proven in `experiments/pfp/operads/lean4/PfpOperads.lean` (`identity_not_spoofed_by_name`).
   - Route `OEASWorkflowOperad::create_agent_interpreter` through `kernel::capability::authorize_term` instead of ignoring `_capability_slice`.
   - Quarantine or separate Tier 3/4 un-certified research prototypes (`KoszulDualBuilder`, `f64` `LittleDisksConfiguration`) behind an explicit `research_algebra` feature/module so exact verification crates never inherit `f64` tolerances.
3. **Retire `pfp_operads/src/families/immune.rs` into `omega_epistemic_immune_system` (`[PROPOSED_DESIGN]`):** Eliminate the fourth immune copy once `pfp_operads` library routines are hosted inside `omega_symbol_game` (or link `omega_epistemic_immune_system` directly through `ImmuneScreenPort`).
4. **Typed Cross-Domain Functorial Transport (`[PROPOSED_DESIGN]`):** Generalize `omega_woland_bench::learn::transport` from ad-hoc `relation_roles` string replacement to a declared `CarrierMorphism` record (`source_colour_family`, `target_colour_family`, `role_bijection`, `invariant_preservations`, `seal_chain` / `wf49` decoded-query check) that emits `OperationTerm` / `CertifiedPair` (`EquivalenceGrade::ScopedObservational` vs `CertifiedIsomorphism`) and keeps `AuthorityEffect: None` until a host verifier confirms the target-domain predicate.

---

## 6. Source & Contract Grounding Table

| Design Component | Verified File Path (`[ANOMALON_1ccfd859cc]` / `[CODEX_PFP_d8260ceb]`) | Verified Rust / Python / YAML Symbols |
|---|---|---|
| **Closed Vocabularies & $\mathcal{C}_{10}$** | `omega_engine/crates_rs/omega_operad_canon/src/{lib,types,subcolour,render}.rs` | `Family` (6), `Status::{Settled, Proposed}`, `OperadColour` (10), `OPERAD_TYPES`, `SUBCOLOUR_SCHEMAS` (8), `DdcOp`, `SCHEMA_VERSION` |
| **5-Tier Mathematical Operads** | `omega_engine/crates_rs/omega_operad_theory/src/{lib,foundation/*,realization/*,deformation/*,geometric/*,applications/*}.rs` | `PlanarColoredOperad`, `SymmetricColoredOperad`, `MonoidalOperad`, `TensorArityWitness`, `PlanarTree`, `OperadAlgebra`, `OperadicModule`, `StructuralAssociativityWitness`, `QuadraticOperad`, `QuadraticRelation`, `BarCobarResolution`, `KoszulDualBuilder`, `LittleDisksConfiguration`, `ExactIntervalOperad`, `OEASWorkflowOperad`, `AgentCapabilitySlice` |
| **Closed Colour Catalog** | `omega_engine/crates_rs/omega_operad_theory/src/{foundation/colour_catalog.rs,catalog/operad_colours.v1.json}` | `ColourCatalog`, `admit_colour`, `colour_catalog_sha256`, `UNDECLARED_COLOUR`, 5 families + 15 `declared_extensions` |
| **Estate Canonical Kernel** | `omega_engine/crates_rs/omega_operad_theory/src/kernel/{mod,canonical,terms,reindex,model,cells,capability,obligations,trace,result}.rs` | `canonical_id`, `canonical_bytes`, `OperationTerm`, `NormalizedTerm`, `normalize_term`, `substitute`, `InputPermutation`, `ReindexedTerm::route_inputs`, `ReindexBijection`, `OperationSpec`, `PortSpec`, `AgentLicense`, `ActionLicense`, `LicensedTerm`, `authorize_term`, `Homotopy2Cell`, `Path2`, `CertifiedPair`, `ObligationBundle`, `ExecutionEvent` |
| **Workflow Quotient, Runtime, Garden & Guards** | `omega_engine/crates_rs/omega_operads/src/{lib,workflow_quotient,operad_runtime,skill_garden,immune_guards}.rs` | `WorkflowStageSpec`, `TreeCompositionWitness::verify_sequential`, `OperationalWorkflowQuotient` (`validate_and_reduce_stages`, `compute_canonical_trace`, `quotient`), `operad_runtime::execute`, `skill_garden::execute`, `immune_guarded_substitute`, `allosteric_consensus_substitute` |
| **Prompt Operad, Ideals, Decoys & Injection** | `omega_engine/crates_rs/omega_symbol_game_runtime/src/{operad.rs,operand.rs,catalog/prompt_operads.v1.json}` | `PromptColour` (7 + `Custom(AdmittedColour)`), `OperadMeta`, `LeafTextSpan`, `PromptOperator`, `OperadTree` (`graft`, `NullTree`), `CongruenceIdeal`, `AnnihilatorDecoy`, `ColouredOperadPrompt`, `SkillOperandV1`, `OperandStatus`, `select_operands_for_injection` (`MAX_OPERAND_BYTES = 1600`, `MAX_OPERAND_TOKENS = 400`, `MAX_INJECTED_OPERANDS = 3`, `MAX_TOTAL_INJECTED_TOKENS = 1200`), `AP_PROMPT_001`..`009` <-> `HP_PROMPT_001`..`009` |
| **PFP Operad Host, Mining, Grounding, Ledger, Loading & `WF49`** | `omega_engine/crates_rs/pfp_operads/src/{lib,term,laws,ledger,mining,grounding,envelope,judge,learning,loading,running,turns,host,families/wf49,families/sealed}.rs` | `Colour`, `Body`, `Term`, `run_battery`, `Ledger` (`GENESIS`, `SPLIT_OVERLAP`, `NOT_EARNED`), `mining` (`NUMERICAL_GUIDANCE_FORBIDDEN`), `reuse`, `grounding` (`SUM_SLOTS`), `envelope`, `load`/`loaded` (`HEAD_DIGITS = 16`), `run` (`HOST_VERIFIED`), `wf49::FAMILY` (`json`/`augmented`/`columns` + `seal_chain`), `sealed::Guard` |
| **Bench Mining, Formulary, Transport & Reuse** | `omega_engine/crates_rs/omega_woland_bench/src/{manifest.rs,learn/{mine,formulary,transport,warm,reuse}.rs}` | `mine`, `reproduce_twice`, `BenchFormulary::admit_rule_a`, `ADMISSION_RULE_A_SHA256`, `transport` (`RELATION_ROLES`), `WarmLearner`, `ReuseIndex::from_ledger` |
| **Prompt Shape Shelf & Self-Digestion** | `omega_engine_pfp/shelf.py`; `omega_engine_woland/use_cases/self_digestion.py` | `PromptShapeShelf`, `ShapeSignature`, `ShelfEntry`; `load_corpus`, `Detector`, `Outcome::holds_after`, `validate` (`MIN_SUPPORT_RUNS = 2`), `catalogue_entry` (`oewas.typed-capability.v1`) |
| **YAML Operad Prompt Templates** | `omega_engine_pfp/infrastructure/yaml/prompts/templates/{template_operad_categorical,template_operad_compressed}.yaml` | `omega.coda.categorical-operad-prompt.v1` (`COPP-v1`), `omega.coda.compressed-operad-prompt.v2` (`COPP-v2-COMPACT`, `14.30x` historical ratio scoped non-semantic) |
| **Standalone Formal & Parity Baseline** | `experiments/pfp/operads/{README.md,paper.md,operads_redesign.md,lean4/PfpOperads.lean}` | Closed `C_10`, `52` Lean 4.33.0 theorems (`import Init`, 0 `sorry`), `parity_vectors.json` (Python `28/28`, Rust `25/25`) |

---

## 7. Open Residuals & Falsifiable Next Gates

### 7.1 Open Residuals Register `[OPEN_RESIDUAL]`

| ID | Location | Observed Residual | Impact / Fence |
|---|---|---|---|
| **OR-OP-01** | `omega_operad_theory/src/foundation/colour.rs` vs `omega_operad_canon/src/types.rs` | `OperadColour::new` accepts any non-empty trimmed string; 5 `OPERAD_TYPES` entries remain `Status::Proposed` (`operand_colour` `Open`/`Closed`, `obstruction_class` axis mix, `operand_ddc_motif` `CP`). | Open string colours bypass $\mathcal{C}_{10}$ unless routed through `admit_colour` or `pfp_operads::term::Colour::new`. |
| **OR-OP-02** | `omega_operad_theory/src/foundation/operation.rs` | `OperationId::is_identity` inspects string prefix `starts_with("id_")` instead of structural `is_identity` flag. | Legacy name-prefix spoofing vector already fixed in `experiments/pfp/operads/lean4/PfpOperads.lean`, pending backport to `omega_operad_theory`. |
| **OR-OP-03** | `omega_operad_theory/src/applications/oeas_workflow_operad.rs` | `OEASWorkflowOperad::create_agent_interpreter` ignores `_capability_slice: Option<AgentCapabilitySlice>`. | Slice confinement is enforced only when callers explicitly invoke `kernel::capability::authorize_term`. |
| **OR-OP-04** | `omega_operad_theory/src/{realization,deformation,geometric}` | `StructuralAssociativityWitness` checks signatures only; `KoszulDualBuilder` sets `is_pairing_computed: false`; `BarCobarResolution` uses a hardcoded name list; `LittleDisksConfiguration` uses `f64` (`1e-9`); `evaluate_tree` hardcodes `emitted_at`. | Tiers 2–4 are structural/exploratory; exact behavioral/law certification lives in `pfp_operads::laws` and `PfpOperads.lean`. |
| **OR-OP-05** | `omega_operad_canon` + `omega_operad_theory` + `omega_operads` + `pfp_operads` | 4-crate split + unwired `omega_operad_theory_rs` PyO3 module (no `cdylib`) + `omega_engine_pfp/ffi.py` routing to `omega_symbol_game` rather than `pfp_operad` + duplicate `families/immune.rs`. | Maintenance and schema drift risk across operad hosts. |
| **OR-OP-06** | `omega_woland_bench/src/learn/transport.rs`, `pfp_operads/src/mining.rs`, `template_operad_compressed.yaml` | Cross-domain transport requires host-supplied `relation_roles` (not learned structural transfer); `mining::reuse` matches signatures only; `COPP-v2-COMPACT` `14.30x` is lexical only; `pfp_operads` slice 2e–4i has zero live LLM runs. | No general cross-domain or live-LLM efficacy claim is permitted without new attested live runs. |

### 7.2 Falsifiable Next Gates

1. **Gate G-OP-01 (4-Crate Build & Parity Replay on `[ANOMALON_1ccfd859cc]`):**
   - Run `cargo test --offline -p omega_operad_canon -p omega_operad_theory -p omega_operads -p pfp_operads -p omega_symbol_game_runtime -p omega_woland_bench`.
   - **Falsifier:** Any failure in `canonical_parity.rs`, `operad_colours.v1.json` catalog pinning, `select_operands_for_injection` mutation gate, or `pfp_operads::ledger` `SPLIT_OVERLAP` / `NOT_EARNED` tests blocks consolidation.
2. **Gate G-OP-02 (Closed-Colour & Structural-Identity Hardening):**
   - Route `omega_operad_theory::foundation::OperadColour::new` through `admit_colour` (or $\mathcal{C}_{10}$) and replace `OperationId::is_identity` prefix matching with a structural flag.
   - **Falsifier:** A test creating `OperadColour::new("UndeclaredSort")` or a non-identity op named `"id_Code"` MUST fail closed (`UNDECLARED_COLOUR` / non-identity preservation).
3. **Gate G-OP-03 (Capability Slice Binding in `OEASWorkflowOperad`):**
   - Enforce `AgentCapabilitySlice` filtering inside `OEASWorkflowOperad::create_agent_interpreter` and `evaluate_tree`.
   - **Falsifier:** Evaluating a `PlanarTree` containing an unlicensed `skill_id` or unpermitted port colour MUST return an explicit escape refusal matching `OPERATION_CAPABILITY_ESCAPE` / `COLOUR_CAPABILITY_ESCAPE`.
4. **Gate G-OP-04 (Live Paired Trial for `loading::load` & `WarmLearner`):**
   - Execute a cost-capped live paired evaluation (`WF55` via `pfp_operad ledger trial`, and `omega_woland_bench` `WCold` vs `WWarm` with `ADMISSION_RULE_A_SHA256`) where the treated arm's `seed_prompt` is verified by `pfp_operads::loading::loaded`.
   - **Falsifier:** If `treated_correct <= baseline_correct` or `clean_panel_hits > 0`, `Ledger::append(Admission)` MUST refuse with `NOT_EARNED`, and the null/negative outcome MUST be retained in the ledger without fallback promotion.
