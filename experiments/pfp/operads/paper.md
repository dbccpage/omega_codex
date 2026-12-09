# PFP Operads v0.0: A Unified Coloured Planar Polarized Operad Kernel for Non-Authoritative Multi-Agent Composition

> **Canonical Consolidation Pointer:** For the consolidated Archive Band 008 operads paper (unifying `OP-01`–`OP-24`, `OP-18`, `OP-19`, the three-stratum Rust/Python/Lean architecture, and Woland swarm operad obligations), see [`../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md) and [`../../anomalon/moscow/operads/README.md`](../../anomalon/moscow/operads/README.md). This `v0.0` baseline paper remains preserved intact in place.

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Version / Status:** `v0.0` Experimental Baseline (Day 1 of the 7-day `v0.0` -> `v1.0RC` migration inside `omega_codex`).  
**DAG Status:** No node promoted to `dag/derivation_dag.json`; isolated under `experiments/pfp/operads/`.  
**Terms (`holds_on`):** Closed ten-colour universe `C_10`, strictly planar non-symmetric tree syntax, exact integer/rational arithmetic (zero floats), `AuthorityEffect: "None"`, pinned read-only source commits listed in §2, and checked offline replay in Lean 4.33.0, Python 3.12, and standalone Rust 1.99.0.

> **Epistemic Posture:** Prose carries `AuthorityEffect: None`. Every formal result below holds strictly on its declared `terms` (`holds_on`) as checked by standalone Lean 4.33.0 (`52` audited public theorems), pure-stdlib Python `unittest` (`28/28` tests), and standalone `std`-only Rust `cargo test --offline` (`25/25` tests). Every substantive claim is indexed in [`paper_claim_ledger.md`](paper_claim_ledger.md) (`OP-01`–`OP-24`, with `OP-13` split into `OP-13a` and `OP-13b`).

---

## 1. Motivation and PFP Migration Context

The Proposal Fidelity Protocol (PFP) ecosystem evolved across two sibling repositories—`proposal_fidelity_protocol_pfp` and `anomalon`—alongside the `omega_codex` documentation strand [`education/9_omega_engine_documentation/008_oeop/`](../../../education/9_omega_engine_documentation/008_oeop/README.md). Over successive engineering iterations, the operadic composition layer grew into eight partially overlapping implementations across Python, Rust, and an early Lean sketch. Historical audits recorded in `008_oeop/atlas/12` documented sixteen concrete defects, including an open colour carrier, vacuous unit and associativity checks, name-prefix identity spoofing, composite identifier collisions, double residual counting, floating-point leaks, unchecked executor exceptions, duplicate-colour dictionary collisions, and factorial blowup from unguarded symmetric closure.

Migrating the PFP stack into `omega_codex` under `experiments/pfp/` requires **reconstruction rather than bulk copying**. Six migration pillars have been scaffolded under [`experiments/pfp/README.md`](../README.md):

- `experiments/pfp/operads/` — **active `v0.0` slice** (this paper);
- `experiments/pfp/eis/` — Epistemic Immune System placeholder;
- `experiments/pfp/pciv/` — Prompt Civilization placeholder;
- `experiments/pfp/actors/` — Swarm roles and capability slice manifests placeholder;
- `experiments/pfp/institutions/` — Councils and deliberation registers placeholder;
- `experiments/pfp/workflows/` — Bounded execution graphs and DDC tape replay placeholder.

`operads/` is reconstructed first because every sibling pillar depends on its typed operation signatures, planar tree syntax, polarized anti-op gating, capability-slice confinement, exact rational residual/Treg arithmetic, and non-authoritative receipts. This `v0.0` paper establishes the Day-1 baseline toward a `v1.0RC` release candidate in seven days, explicitly separating what is formally derived in Lean 4.33.0 (`DERIVED_LEAN`), what is checked in executable Python and Rust (`VERIFIED_PYTHON`, `VERIFIED_RUST`), what remains `OPEN` for Days 2–7, and what is permanently excluded as a `NONCLAIM`.

---

## 2. Source Reconciliation and Unification

Every vocabulary item, enum, algorithm, and defect entry in `experiments/pfp/operads/` traces back to three pinned, read-only sources (detailed in [`docs/00_source_map_and_reconciliation.md`](docs/00_source_map_and_reconciliation.md)):

| Source | Repository / Path | Pinned Revision | Observed Footprint |
|---|---|---|---|
| **PFP Operads** | `proposal_fidelity_protocol_pfp` (`operads/`) | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | 23 top-level entries (`22` dirs + `__init__.py`), `2,113` files |
| **Anomalon Python** | `anomalon` (`omega_engine_operads/`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | 24 top-level entries (`22` dirs + `__init__.py` + `ffi.py`), `4,079` files |
| **Anomalon Rust** | `anomalon` (`omega_engine/crates_rs/{omega_operad_canon,omega_operad_theory,omega_operads,pfp_operads}`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | 4 crates (`9` + `37` + `15` + `171` files) |
| **008_oeop Reference** | `omega_codex` [`education/9_omega_engine_documentation/008_oeop/`](../../../education/9_omega_engine_documentation/008_oeop/README.md) | Local snapshot (`00_current_source_map.md`, 2026-11-16) | Atlas 00–29, Levels 00–10, `lean4/WasOperads.lean` |

### 2.1 Structural Delta Between PFP and Anomalon

At top level, `pfp@7f3eb7d1:operads/` and `anomalon@98fca6ef:omega_engine_operads/` share 22 directories and `__init__.py`; their symmetric difference is minimal: `canon/` exists only in `pfp` (in `anomalon` it lives in the Rust crate `omega_operad_canon`), while `data/` and `ffi.py` exist only in `anomalon`. The canonical vocabulary JSON (`operad_canon.json` vs `omega_operad_canon`) has identical semantic entries between the two repositories, differing only in its `generated_by` provenance stamp.

### 2.2 Reconciling the Closed Ten-Colour Universe (`C_10`)

Cross-checking `omega_operad_canon::OperadColour::NAMES`, `operad_canon.json`, `ADMITTED_FINITE_COLOURS`, and `008_oeop/atlas/03` settles the closed ten-colour universe `C_10`:

$$\mathcal{C}_{10} = \{\texttt{Audit}, \texttt{Code}, \texttt{Contract}, \texttt{Diagram}, \texttt{Ledger}, \texttt{Paper}, \texttt{Post}, \texttt{Proof}, \texttt{Receipt}, \texttt{State}\}.$$

Three legacy drifts are resolved from Day 1:

1. Tentative placeholders `Spec` and `Claim` are excluded from `C_10`.
2. Open string carriers—both `omega_operad_theory::OperadColour` (which accepted arbitrary non-empty strings) and `WasOperads.lean`'s 5-colour+`custom String` sketch—are replaced by a closed 10-variant enum/inductive with decidable equality across Lean, Python, and Rust.
3. Separate closed families (`prompt_colour` with 7 variants, `task_value_colour` with `Integer`/`IntegerList`, and the 8 settled subcolours `Audit.hype_hits` through `Ledger.source_hashes`) are kept distinct rather than merged into `C_10`.

### 2.3 Unifying Eight Legacy Implementations into One Kernel

The legacy estate spanned (1) `domain/operad/`, (2) `domain/planar_substitution.py`, (3) `domain/entities/*_v3.py`, (4) `domain/ddc_execution/`, (5) `skill_operad/domain/planar.py`, (6) `skill_operad/coloured_operad.py` + `symmetric_quotient.py`, (7) `anomalon:domain/pfp_operad/` + `free_multicategory.py`, and (8) the four-crate Rust split plus `WasOperads.lean`. In `v0.0`, all eight collapse into **one specification** ([`docs/01_architecture_v0.md`](docs/01_architecture_v0.md)) adopting `pfp_operads`'s inductive `Term::Leaf/Node` grafting and law battery, `omega_operad_canon`'s closed `C_10`, `omega_operads`'s shortest-tree planar resolver, and `domain/operad/treg.py`'s exact rational Treg supervisor—realized independently in Lean 4.33.0, zero-float Python 3.12, and zero-dependency Rust.

### 2.4 Terms Discipline

Following `AGENTS.md`, `v0.0` retires legacy precondition terminology in favor of **`terms`** (`Terms`, `holds_on`, `supplies_terms`). A result has force only on the shared terms agreed between parties, and every receipt records what was checked against those terms under `AuthorityEffect: "None"`.

---

## 3. Formal Coloured Planar and Polarized Operad Kernel

All formal definitions and proofs in this section live in the self-contained core-only Lean 4.33.0 module [`lean4/PfpOperads.lean`](lean4/PfpOperads.lean) (`import Init` only; `namespace PfpOperads`) and are mirrored in [`code/pfp_operads/`](code/README.md) and [`code/rust/src/`](code/rust/src/lib.rs).

### 3.1 Typed Multi-Input Operations and Anti-Spoofing Identities

An `OperadOp` specifies an ordered input colour profile `inputs : List Colour`, a single target `output : Colour`, a binary `Polarity` (`plus` = constructive $\mathcal{O}^+$, `minus` = interrogative $\mathcal{O}^-$), a 4-valued `ResidualEffect` (`unknown | contractive | neutral | dilative`), a `SwarmWing` (`techne | panepistimion | ooutwire | thanatos`), declared `Terms` (`holdsOn : List String`), and an explicit structural Boolean flag `isIdentity : Bool` (per-op residual steps `delta : OperadOp -> Int` are supplied parametrically to `treeDeltaPhi` in Lean, while Python and Rust carry integer `cost` and exact rational `ResidualTracker`).

Arity is always derived (`inputs.length`), never stored redundantly. An operation is well-formed (`OpWellFormed` / `opWellFormedBool_iff`) iff whenever `isIdentity = true`, it satisfies `inputs = [output]`, `polarity = .plus`, and `residualEffect = .neutral` (and in Python/Rust, `cost = 0`, while all operations enforce representable cost `0 <= cost <= 2^63 - 1` with checked tree summation). Canonical identities `identityOp c` satisfy `identityOp_arity`, `identityOp_output`, and `identityOp_wellFormed`. Crucially, `identity_not_spoofed_by_name` is universally quantified over any `op : OperadOp` with `op.isIdentity = false` (`op.isIdentity ≠ true`), while Python (`test_planar_laws.py`) and Rust (`operad_laws.rs`) additionally check concrete `"id_Code"` operations with `is_identity = false` to close the legacy `id_*` prefix-spoofing defect.

### 3.2 Planar Trees, Grafting, and Structural Normalization

A workflow term is an inductive planar tree:

$$\texttt{PlanarTree} ::= \texttt{leaf}(c : \mathcal{C}_{10}) \;\mid\; \texttt{node}(\mathit{op} : \texttt{OperadOp},\; \mathit{children} : \texttt{List}\;\texttt{PlanarTree}).$$

Derived boundary functions are `treeOutput : PlanarTree -> Colour` and left-to-right ordered `leaves : PlanarTree -> List Colour` (preserving multiplicity of repeated colours). Inductive well-typedness `WellTyped` (decidable via `wellTypedBool_iff`) enforces `OpWellFormed op`, arity equality `children.length = op.inputs.length`, slot-wise colour matching `treeOutput children[j] = op.inputs[j]`, and recursive well-typedness of every child.

Partial composition `graftAt (t : PlanarTree) (i : Nat) (u : PlanarTree) : Option PlanarTree` substitutes `u` into the `i`-th open leaf of `t` (0-based left-to-right) when `i < (leaves t).length` and `treeOutput u = (leaves t)[i]`, returning `none` otherwise. The total wrapper `composeAt` in Lean maps failures to typed refusal codes (`illTypedTree`, `outOfBoundsSlot`, `colourMismatch`), while Python and Rust emit `ARITY_MISMATCH`, `SLOT_OUT_OF_RANGE`, and `COLOUR_MISMATCH`.

In `PfpOperads.lean`, structural induction establishes:

- **Type and boundary preservation** (`graftAt_output`, `graftAt_wellTyped`, `graftAt_leaves`, `graftAt_leaves_length`, `graftAt_some_of_valid`, `graftAt_wellTyped_and_boundary`, `composeAt_ok_sound`): whenever `WellTyped t`, `WellTyped u`, `i < (leaves t).length`, and `treeOutput u = (leaves t)[i]`, grafting yields `some t'` with `WellTyped t'`, `treeOutput t' = treeOutput t`, and
  $$\texttt{leaves}(t') = \texttt{leaves}(t)[0..i) \mathbin{+\!+} \texttt{leaves}(u) \mathbin{+\!+} \texttt{leaves}(t)[i+1..).$$
- **Fail-closed refusals** (`graftAt_none_of_oob`, `graftAt_none_of_mismatch`): out-of-bounds indices and mismatched target colours always return `none`.

To treat explicit `identityTree c := node (identityOp c) [leaf c]` nodes without conflating identities with ordinary unary ops, Lean's `normalize : PlanarTree -> PlanarTree` collapses any unary `node op [child']` to `child'` strictly when `op.isIdentity = true` (never inspecting string names), and `normalize_preserves_wellTyped` derives `WellTyped`, `treeOutput`, and `leaves` preservation from `WellTyped t`. Structural induction derives:

- **Left and right unit laws** (`graftAt_leaf_left`, `graftAt_leaf_right`, `normalize_left_unit`, `normalize_graftAt_left_unit`, `normalize_graftAt_right_unit`, `normalize_preserves_wellTyped`, `normalize_idempotent`):
  $$\texttt{graftAt}\;(\texttt{leaf}(\texttt{treeOutput}\;t))\;0\;t = \texttt{some}\;t, \qquad \texttt{graftAt}\;t\;i\;(\texttt{leaf}\;c_i) = \texttt{some}\;t,$$
  and for explicit identity trees,
  $$\texttt{normalize}((\texttt{identityTree}(\texttt{treeOutput}\;t)) \circ_0 t) = \texttt{normalize}(t), \qquad \texttt{normalize}(t \circ_i \texttt{identityTree}(c_i)) = \texttt{normalize}(t).$$
- **Sequential associativity** (`graftAt_seq_assoc_bind`, `graftAt_seq_assoc`): for `0 <= i < |leaves t|` and `0 <= j < |leaves u|` with matching colours,
  $$(t \circ_i u) \circ_{i + j} v = t \circ_i (u \circ_j v).$$
- **Parallel associativity / independent-slot interchange** (`graftAt_par_assoc`): for `0 <= i < k < |leaves t|` with matching colours,
  $$(t \circ_i u) \circ_{k + |\texttt{leaves}(u)| - 1} v = (t \circ_k v) \circ_i u.$$
  When `u` is nullary (`|leaves u| = 0`), the index `k + 0 - 1 = k - 1` remains valid in `Nat` because `k >= i + 1 >= 1`.

In Python (`tests/test_planar_laws.py`) and Rust (`tests/operad_laws.rs`), these laws are additionally checked on **concrete multi-arity value evaluators** (including nullary, unary, binary, and ternary trees), with positional leaf consumption for repeated colours, atomic 1-tuple slot payloads, single-counted node costs/residuals, caught executor exceptions, and SHA-256 content-addressed tree digests that distinguish `(a o_1 b) o_1 e` from `a o_1 (b o_1 e)`.

### 3.3 Polarized Operad `(O^+, O^-)` and Fail-Closed Refusal Monotonicity

In `v0.0`, an interrogative anti-op (`Polarity.minus`) is a typed detector rather than an algebraic inverse. Following `008_oeop/atlas/13`, anti-ops attach at `VERTEX`, `EDGE`, or `TREE` graft sites (`polarized.py`, `polarized.rs`) with registration and preflight validation rejecting unknown named targets, out-of-bounds slots, and mismatched colours (`GUARD_SLOT_INVALID`; Rust also distinguishes explicit global guards with `target_op_id = None, slot = None`). A crashing or unbound detector fails closed (`DETECTOR_FAILED` in Python and Rust; `DETECTOR_UNAVAILABLE` additionally in Rust) and never counts as cleared.

In `PfpOperads.lean`, Section 3 establishes:

- **Subject preservation (Prime Law 1, `antiOp_subject_preservation`):** Running a list of anti-op detectors on a tree `t` returns the subject `t` unchanged alongside the gate outcome.
- **Finding non-erasure monotonicity (Prime Law 8, `antiOp_findings_monotone`):** Running an additional anti-op after a non-empty finding set preserves every prior finding (`f ∈ prior -> f ∈ post`).
- **Fail-closed screening and operation-local refusal monotonicity (`mem_treeOps_graftAt`, `screenTree_fail_closed`, `graftAt_refusal_monotone_inner`, `graftAt_refusal_monotone_outer`):** Pure checks `checkOp : OperadOp -> Option RefusalCode` on individual operations preserve their refusals monotonically under grafting because grafting preserves every existing operation in both operands.

**Runtime interface scope boundary:** In the executable runtimes, `screen_tree_ops` (Python) and `gate_tree_ops` (Rust) match Lean's operation-local `checkOp` interface and uphold refusal monotonicity unconditionally. By contrast, `screen_tree` / `gate_tree` pass an arbitrary `subject` or full `PlanarTree` to detectors: a detector that inspects only the root node of `PlanarTree` fires on `f(x)` (`POLARITY_BLOCKED`) yet clears `g(f(x))` because the root changed. Whole-tree screening therefore preserves refusal under grafting only under the additional term that the detector predicate/subject is invariant or monotone under grafting.

---

## 4. Exact Rational Residual Contractivity, Somatic Decay, and Treg Supervision

A strict **zero-float** boundary governs every arithmetic path in `v0.0`: Lean uses `Int`/`Nat` and `ExactRat` (`num : Int`, `den : Nat`, `denPos : 0 < den`); Python uses `fractions.Fraction` and `int` (explicitly rejecting `bool` and `float`); Rust uses a custom gcd-normalized `Ratio { num: i64, den: u64 }` with `i128` ordering and checked arithmetic (`f32`/`f64` banned from `src/`).

### 4.1 Additive Residual Contractivity and 3-Run Audit Window

For a single step with exact non-negative potentials $\Phi_{\mathrm{before}}, \Phi_{\mathrm{after}}$, define $\Delta\Phi = \Phi_{\mathrm{after}} - \Phi_{\mathrm{before}}$:

- $\Delta\Phi < 0 \implies$ contractive step; $\Delta\Phi = 0 \implies$ neutral step; $\Delta\Phi > 0 \implies$ dilative step (`NON_CONTRACTIVE` in Python/Rust; `dilativeResidual` in Lean).
- In `PfpOperads.lean`, `treeDeltaPhi_graftAt` derives exact single-count additivity of tree residuals under grafting:
  $$\texttt{treeDeltaPhi}(t \circ_i u) = \texttt{treeDeltaPhi}(t) + \texttt{treeDeltaPhi}(u),$$
  eliminating the legacy double-counting bug. Combined with `ExactRat.add_nonpos`, `graftAt_preserves_contractive` and `treeDeltaPhi_nonpos_of_ops` derive closure of $\Delta\Phi \le 0$ under composition.
- In Python (`treg_residual.py`) and Rust (`treg.rs`), `ResidualTracker` implements the 3-run empirical audit window: `< 3` non-expansive observations remain `PROVISIONAL`, `>= 3` consecutive observations with $\Delta\Phi \le 0$ reach `CONTRACTIVE_OBSERVED`, and any single $\Delta\Phi > 0$ triggers `NON_CONTRACTIVE`.

### 4.2 Exact Rational Somatic Decay

Antibody weights evolve strictly by exact rational multiplication $w' = w \cdot (d_{\mathrm{num}} / d_{\mathrm{den}})$ with $0 < d_{\mathrm{num}} \le d_{\mathrm{den}}$ (`somaticDecay_le_self` in Lean establishes $w' \le w$ for $w \ge 0$). On the shared parity vector `w = 3/4`, `decay = 1/2`, `steps = 3`, both Python and Rust compute the exact rational `3/32`.

### 4.3 Regulatory Treg Supervision ($\tau = 2/5$, $N \ge 3$)

To guard against autoimmune over-suppression by learned `O^-` anti-ops without weakening mandatory safety checks, `TregSupervisor` enforces exact cleared-denominator arithmetic over $N$ corroborated suppressions and $U$ deduplicated, independently checked false positives (`CheckedFalsePositive`):

1. **Mandatory gate protection:** If `protected = true`, downgrade is refused with `PROTECTED_GATE` (`treg_protected_gate_immune`).
2. **Independent evidence, intake validation, and deduplication (Python & Rust runtime, `OP-13b`):** In Python (`treg_residual.py`) and Rust (`treg.rs`), `CheckedFalsePositive` checks (`checker_id != target_operation` and 64-lowercase-hex SHA-256 digests) are enforced both at construction and again at supervisor intake (`record_step` / `record_event`) before touching counters or deduplication sets (`INVALID_FALSE_POSITIVE`), repeated reports for `(target_operation, subject_sha256)` are deduplicated, `learned_detector` status is immutable once recorded per `target_operation`, and uncorroborated/non-suppressed steps do not alter $N$ or $U$. *(Lean separation note: `PfpOperads.lean` declares the inductive constructor `RefusalCode.independentCheckerRequired`, whereas `tregSupervise` itself takes supplied booleans and counts (`protectedGate`, `learnedDetector`, `falsePositives`, `totalSuppressed`, `current`) and returns a `TregAuthorityLevel` without modeling checker IDs, SHA-256 digests, deduplication, or event histories.)*
3. **Exact downgrade rule (strict inequality, `OP-13a`):** On those supplied inputs, a learned detector downgrades from `BLOCKING_GATE` to `DIAGNOSTIC_ONLY` iff
   $$N \ge 3 \quad \land \quad \frac{U}{N} > \frac{2}{5} \iff N \ge 3 \quad \land \quad 5 \cdot U > 2 \cdot N.$$

In `PfpOperads.lean`, `treg_sample_floor_guard` ($N < 3 \implies$ no downgrade), `treg_exact_boundary_no_downgrade` ($5U \le 2N \implies$ no downgrade), `treg_downgrades_above_threshold` ($N \ge 3 \land 5U > 2N \implies$ `diagnosticOnly`), and `treg_boundary_witnesses` establish all five boundary points:

| Case | $(U, N)$ | Exact Toxicity $U/N$ | $5U$ vs. $2N$ | Verdict |
|---|---:|---:|---:|---|
| `n2_all_fp` | $(2, 2)$ | `1/1` | Below floor ($N < 3$) | `BLOCKING_GATE` (no downgrade) |
| `n3_one_fp` | $(1, 3)$ | `1/3` | $5 \le 6$ | `BLOCKING_GATE` (no downgrade) |
| `n5_exact_boundary` | $(2, 5)$ | `2/5` | $10 \not> 10$ | `BLOCKING_GATE` (strict `>`) |
| `n3_two_fp` | $(2, 3)$ | `2/3` | $10 > 6$ | `DIAGNOSTIC_ONLY` + `TregReceipt` |
| `n5_over_boundary` | $(3, 5)$ | `3/5` | $15 > 10$ | `DIAGNOSTIC_ONLY` + `TregReceipt` |

---

## 5. Deterministic Planar `OpResolver`, Capability Slices, and Non-Authority Receipts

### 5.1 Deterministic Planar `OpResolver`

Given ordered `inputs : List Colour` (`len <= 128`), `goal : Colour`, and `max_ops` (`<= 4` by default), `OpResolver` (implemented in `resolver.py` and `resolver.rs`):

1. Validates all ports against closed `C_10` (`INVALID_COLOUR`), checks bounds (`COMPOSITION_LIMIT`), and rejects duplicate `op_id`s (`DUPLICATE_OPERATION`).
2. **Fixes the legacy identity bug:** When `goal` is present in `inputs`, returns the canonical zero-constructive-cost identity tree `Node(identity_op(goal), [Leaf(goal)])` rather than failing with `NO_ADMISSIBLE_PATH`.
3. Enumerates well-typed planar trees within `max_ops` whose left-to-right leaves form an **ordered subsequence** of `inputs` (so `(State, Code) -> Receipt` for a `(Code, State) -> Receipt` pipeline fails closed with `NO_ADMISSIBLE_PATH`).
4. Selects the unique minimum by `(non_identity_op_count, canonical_sorted_json(tree))`, providing deterministic cross-language tie-breaking (e.g., `lint_code` beats `lint_code_b` on `Code -> Audit`).
5. Applies optional `AgentSlice` confinement (`SLICE_VIOLATION`) and active `O^-` anti-op screening (`POLARITY_BLOCKED`) before returning.

### 5.2 `AgentSlice` Confinement and Four Swarm Wings

Operations belong to one of four orthogonal swarm wings (`Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`). An `AgentSlice` restricts an agent to a `wing`, a set of `licensed_ops`, `allowed_inputs`, and `allowed_outputs`. In `PfpOperads.lean`, `graftAt_preserves_slice` and `graftAt_preserves_wings` derive least-privilege closure under grafting: composing two confined trees never escapes the slice or wing set. Python (`slices.py`) and Rust (`slices.rs`) enforce the same check on arbitrary trees and refuse escapes with `SLICE_VIOLATION`.

### 5.3 Sovereign Non-Authority Deliberation Receipts

Every operad run, audit, and Treg downgrade emits an immutable `DeliberationReceipt` or `TregReceipt` carrying `authority_effect = "None"`. In Lean, `AuthorityEffect` has a single constructor `.none`, and `emitOpReceipt_non_authority`, `emitTreeReceipt_non_authority`, `grafted_tree_receipt_non_authority`, and `emitTregReceipt_non_authority` verify that all receipt constructors preserve `.none`. In Python and Rust, any attempt to supply `authority_effect != "None"` fails closed with `AUTHORITY_VIOLATION`.

Digests are computed over a named **sorted-key compact ASCII JSON** profile (`separators=(",", ":")`, `ensure_ascii=True` including `\u007f` escaping for `U+007F`, reduced `"<num>/<den>"` rational strings, zero floats) using Python `hashlib.sha256` and an internal pure-Rust FIPS 180-4 SHA-256 implementation (`src/sha256.rs`, checked against NIST vectors `""`, `"abc"`, and the two-block message in `tests/sha256_and_receipts.rs`). Both `verify_receipt` (Python) and `DeliberationReceipt::verify` (Rust) replay receipt schema invariants before checking canonical payload and digest equality, and CLI `emit-receipt` binds the live `PolarizedOperad.inventory_digest()` in both `OK` and `REFUSED` branches. Tampering with any bound field (including `input_digest`, `inventory_digest`, `tree_digest`, `terms`, `op_ids`, or `outcome`) fails verification (`RECEIPT_TAMPERED` or `AUTHORITY_VIOLATION`).

---

## 6. Tri-Language Realization and Cross-Language Parity

All three implementations were executed and verified offline without touching any file outside `experiments/pfp/`:

| Implementation | Toolchain | Scope & Structure | Observed Check Result | Hygiene / Axiom Profile |
|---|---|---|---|---|
| **Lean 4** | `Lean 4.33.0` (`d8b18978322d`) | `lean4/PfpOperads.lean` (`import Init` only, `1,735` lines) | `lean experiments/pfp/operads/lean4/PfpOperads.lean`: exit `0`, **`52` public theorems** | `13` zero-axiom, `18` `[propext]`, `21` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorry`, `0` custom axioms, `0` `Float` |
| **Python** | `Python 3.12.10` | `code/pfp_operads/` (`11` pure-stdlib modules + CLI) & `code/tests/` (`4` test modules) | `py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v`: **`28/28` PASS** | AST-verified `0` floats, `0` legacy imports, `0` production `assert`s |
| **Rust** | `rustc 1.99.0` / `cargo 1.99.0` | `code/rust/` (`Cargo.toml` standalone `[workspace]`, `11` `src/*.rs` modules, unit + `4` integration test suites) | `cargo test --offline`: **`25/25` PASS**; `cargo clippy --offline --all-targets -- -D warnings`: **PASS** | `0` external deps, `#![forbid(unsafe_code)]`, `0` occurrences of `f32`/`f64` in `src/` |

### Byte-Identical Cross-Language Parity (`parity_vectors.json`)

Both `code/tests/test_hygiene_and_parity.py` (Python) and `code/rust/tests/parity_vectors.rs` (Rust) load `experiments/pfp/operads/code/tests/parity_vectors.json` (`schema: pfp.operads.parity_vectors.v0`, `authority_effect: "None"`) and assert byte-for-byte agreement across all vectors, including:

| Parity Vector | Shared Canonical Output / SHA-256 Digest |
|---|---|
| `composition` (`compile_receipt o_0 lint_code`) | `3f86f60bf98a64820925d41b8bb0a66c92a077c60fa7e5d85667f7ddcc213ade` |
| `resolver` identity (`Code -> Code`) | `76acfb02717cabd73c2350c7c35d4e35ce4ae24faa9dd0995ac321a752d5d50f` |
| `resolver` tie-break (`Code -> Audit`), multi-step (`(Code, State) -> Receipt`), reversed (`(State, Code)` -> `NO_ADMISSIBLE_PATH`), `POLARITY_BLOCKED`, `SLICE_VIOLATION` | Byte-identical canonical tree JSON / refusal codes across all 6 cases |
| `treg` downgrade `n3_two_fp` (`2/3 > 2/5`) receipt | `07e9fc1dfbbc9cbb2805e7b4d64069c18ee1dc5df95b6e7325945211824a825e` |
| `treg` downgrade `n5_over_boundary` (`3/5 > 2/5`) receipt | `efd312d6acfbaaa1a152b0caf24a5dda91596f13c85c7b7333880aa18c0839e5` |
| `treg` non-downgrade boundaries (`n2_all_fp`, `n3_one_fp`, `n5_exact_boundary`) | Identical `BLOCKING_GATE` verdicts & exact rational toxicities |
| `residual` 3-run window & `somatic_decay` | Identical `PROVISIONAL`, `CONTRACTIVE_OBSERVED`, `NON_CONTRACTIVE`, and `3/32` |
| `receipts.ok_receipt` | `7652534130a70a576ae0843621f00e757ceb913f3831beef8a2d4628a0d3ae9e` |
| `receipts.refused_receipt` | `7ad2c90fe5a437b160f3c4f01965f9ba26392cdc4042d66d854b20c1cad33e98` |

---

## 7. Legacy Defects Fixed in v0.0, Open Obligations, and Explicit `NONCLAIM`s

### 7.1 Legacy Defects Resolved in `v0.0`

Ten defect families from `008_oeop/atlas/12` and direct source inspection are fixed in `v0.0`:

1. Open colour carrier drift -> closed `C_10` enum in Lean, Python, and Rust (`OP-01`).
2. Vacuous associativity and unit checks -> structural inductive Lean proofs plus multi-arity Python/Rust value-evaluator tests (`OP-05`–`OP-07`).
3. Name-prefix identity spoofing (`id_*`) -> structural `is_identity` tag with negative control (`OP-02`).
4. Composite ID collisions (`f"{o}_o{slot}_{i}"`) -> content-addressed canonical tree SHA-256 (`OP-08`, `OP-16`).
5. Double residual addition and 1-tuple unpacking -> single-counted `treeDeltaPhi_graftAt` / `eval_tree_with_residual` and atomic slot values (`OP-08`, `OP-11`).
6. Floating-point leaks in antibodies/residuals -> AST-checked zero floats in Python, zero `f32`/`f64` in Rust, integer/rational types in Lean (`OP-11`, `OP-12`, `OP-17`).
7. Unchecked executor exceptions, unvalidated `anti.slot`, and duplicate-colour dict collisions -> preflight guard validation, typed refusals, and ordered leaf value lists (`OP-08`, `OP-09`, `OP-15`).
8. Unbounded factorial symmetric-closure blowup -> strictly planar `v0.0`; symmetry explicitly recorded as `NONCLAIM` (`OP-22`).
9. Incomplete receipt digests and mutable `authority_effect` -> full bound-field canonical JSON SHA-256 and enforced `AuthorityEffect: "None"` (`OP-14`, `OP-16`).
10. Dead facades and synthetic boilerplate -> one unified kernel with zero external dependencies in Python and Rust (`OP-17`).

### 7.2 Open Obligations Deferred to `v1.0RC` (`OPEN`)

- Subcolour refinement (`8` settled `Base.sub` subcolours) and 5-axis lifecycle facets (`OP-18`).
- Full four-polarity triad (`CORRECTIVE`, `GATE`) and fail-closed `ImmuneScreenPort` wiring into `experiments/pfp/eis/` (`OP-19`).
- Single-source `operad_canon.json` drift gate, populated 4-wing `actors/` slice manifests, and `232+` skill catalog / 4-host mirror parity (`OP-20`).
- Bounded host executor dispatch (`CORE_SYMBOL_GAME_HOST`), `workflows/` DDC tapes with append-only tail-truncation verification, 11-constraint 4-valued `structurebench` evaluator, `pciv/` untrusted intake, and `institutions/` review packets (`OP-21`).

### 7.3 Explicit `NONCLAIM`s

- **No symmetric operad or equivariance (`OP-22`):** `v0.0` is strictly a coloured planar (non-symmetric) operad. No permutation group action or equivariance law is claimed.
- **No behavioral equivalence or empirical LLM safety claim (`OP-23`):** Structural associativity on `PlanarTree` and finite fixture tests on concrete evaluators do not establish behavioral equivalence across arbitrary external host functions or empirical safety properties of real LLMs. Prompt conditioning is not claimed to be a mathematical manifold retraction.
- **No operational authority or DAG promotion (`OP-24`):** Every artifact carries `AuthorityEffect: None`. Passing checks in `experiments/pfp/operads/` confers no promotion into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/Cargo.toml`; any future landing requires explicit human author sign-off.
- **No RFC 8785 float serialization or asymmetric signing claim:** Digests use the named sorted-compact-ASCII-JSON SHA-256 profile (floats excluded); cross-party DSSE/asymmetric signatures are out of scope in `v0.0`.

---

## 8. Seven-Day Engineering Plan: `v0.0` -> `v1.0RC`

Full day-by-day specifications, pillar boundary contracts, and falsifiers are tracked in [`docs/02_roadmap_v0_to_v1rc.md`](docs/02_roadmap_v0_to_v1rc.md):

| Day | Milestone | Core Deliverable & Sibling Pillar Interface | Exit Falsifier |
|---|---|---|---|
| **Day 1** | **`v0.0` Core Kernel (Complete)** | Closed `C_10`, Lean `52` theorems, Python `28/28`, Rust `25/25`, `parity_vectors.json`, docs/paper/ledger. | All 6 verifier gates pass offline with `0` floats, `0` `sorry`/custom axioms. |
| **Day 2** | **Subcolours & 5-Axis Lifecycle** | `Base.sub` parser (`8` subcolours), 5 lifecycle facets, Lean subcolour-erasure preservation theorem. | Swapping two distinct subcolours of one base colour triggers `COLOUR_MISMATCH`. |
| **Day 3** | **Polarized Triad & `eis/` Bridge** | `CORRECTIVE`/`GATE` extensions, V/E/T graft dual-control fixtures, `experiments/pfp/eis/` `ImmuneScreenPort`. | Missing immune host or empty evidence refuses with zero constructive calls. |
| **Day 4** | **Type Registry Gate & `actors/`** | Single-source `operad_canon.json` drift checker across Lean/Python/Rust; populated 4-wing `actors/` manifests. | Undeclared enum variant or unlicensed op exits `1`. |
| **Day 5** | **Host Plans & `workflows/` DDC** | Rust-owned `OperadPlan` dispatch + poisoned Python oracle control; `workflows/` DDC tapes + hash-chain head commitment. | Poisoned Python oracle fails to alter native plan; truncated tail log refused. |
| **Day 6** | **`structurebench`, `pciv/`, `institutions/`** | 4-valued `StructureBench` evaluator; `pciv/` `PROPOSED`-only intake; `institutions/` non-authority review packets. | Any `UNVERIFIABLE` constraint fails `is_clean()`; self-promotion yields `AUTHORITY_VIOLATION`. |
| **Day 7** | **`v1.0RC` Freeze & Human Sign-Off** | Single offline replay script across all 6 pillars, negative-result register, and human ADR for selective `omega_codex` landing. | Clean isolated offline replay with `0` floats, `0` custom axioms, `100%` parity. |

---

## 9. Claim Discipline Summary

1. **What this paper supports:** Exact revision-pinned reconciliation of `proposal_fidelity_protocol_pfp@7f3eb7d1`, `anomalon@98fca6ef`, and `008_oeop`, together with a verified `v0.0` coloured planar polarized operad kernel checked by `52` core-only Lean 4.33.0 theorems (`{}` / `[propext]` / `[propext, Quot.sound]`), `28/28` zero-float Python tests, `25/25` standalone Rust tests (`clippy` clean), and byte-identical `parity_vectors.json` digests.
2. **What it does not support:** Symmetric operad equivariance, behavioral equivalence of arbitrary external executors, general LLM safety claims, production authority, whole-tree detector monotonicity without a graft-monotone predicate, Lean formalization of `CheckedFalsePositive` intake/deduplication (`OP-13b`), completion of Days 2–7, or promotion into `dag/derivation_dag.json`.
3. **Narrowest defensible claim:** Under the declared `terms` (`holds_on`), the unified `v0.0` kernel derives planar operad unit/associativity, op-local refusal monotonicity, slice closure, exact residual/Treg threshold arithmetic bounds, and `AuthorityEffect.none` in Lean 4.33.0 while matching Python and Rust byte-for-byte on `parity_vectors.json` (with intake/schema/runtime guards verified in Python and Rust).
4. **Next test needed:** Execute the Day-2 subcolour refinement and 5-axis lifecycle facet implementation against the `v1.0RC` falsifiers.
