---
id: "DER-118"
code: "WDP-ALL-ALONG-IMAGE-ADJUNCTION"
title: "wdp_all_along_image_adjunction"
stage: "06_wdp"
status: "DERIVED"
uuid: "d25f0c02-3e1a-56c7-9fab-1ef836cedaca"
parents:
  - "OWE-01"
  - "DER-43"
  - "TFQ-0626"
  - "TFQ-0660"
  - "TFQ-0593"
children:
  - "DER-153"
  - "DER-160"
ledger_rows:
  - "N09"
  - "N15"
  - "N21"
lean_module: "WitnessedDifference.UniversalImageDescent"
lean_theorems:
  - "allAlong_adjunction"
  - "allAlong_sound"
  - "allAlong_maximal"
  - "allAlong_greatest_sound"
  - "allAlong_exact_iff"
  - "propFiberConstant_iff_descent"
  - "allAlong_comp"
  - "allAlong_and"
  - "allAlong_off_image"
  - "offImage_vacuous"
  - "mixed_fiber_exact_fails"
  - "disjunction_not_distributed"
rust_oracle: "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g10/tests/test_universal_image_descent_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-118: Forall-Along-q Image of a Predicate: Adjunction with Pullback, Exact Descent and Composition

## §1. Mathematical Statement

**Reading for presentations.** A report map `q : X → Y` presents each state `x` by its report `q x`, and several states may share one report. Given a predicate `A` on states, `allAlong q A y` says that `A` holds at every state reported as `y`; it is the greatest predicate on reports that is sound for `A`. This node states when the presentation decides `A`: the exact form `allAlong q A (q x) ↔ A x` holds for all `x` exactly when `A` is constant on the fibres of `q` (`PropFiberConstant`). When a fibre is mixed, the price of working on reports is stated too: only the sound part survives, and it is false at the report of a mixed fibre even for a state where `A` holds. Reporting in two stages `r ∘ q` gives the same predicate as reporting once and then again. Off the image of `q` the predicate holds vacuously, so it says nothing about a report that no state produces.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-118` (`WDP-ALL-ALONG-IMAGE-ADJUNCTION`), stage `06_wdp`, DAG layer `6_WDP_CANONICAL_CHAPTER`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `docs/codex_spine.md`. The module imports `WitnessedDifference.Descent` and uses its `FiberConstant` in one bridge theorem. It is an order-theoretic statement about predicates along a given map; the Lean header states that it carries no authority, permission or institutional reading.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean (core-only reconstruction of LGGR@0b026fa:papers/100_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean, mirrored byte for byte in PFP@8050c66; layer: formal distinction, an order-theoretic statement about predicates along a given report map q, with no authority or institutional reading): the all-along image allAlong q A y := forall x, q x = y -> A x is right adjoint to pullback along q (allAlong_adjunction), is sound (allAlong_sound), and is the greatest sound predicate on Y (allAlong_maximal, allAlong_greatest_sound); exact descent allAlong q A (q x) <-> A x holds for all x exactly when A is PropFiberConstant (allAlong_exact_iff), which for Bool-valued reports agrees with Descent.FiberConstant (propFiberConstant_iff_descent); allAlong along r o q equals allAlong along r of allAlong along q (allAlong_comp) and distributes over conjunction (allAlong_and). All Iff forms are axiom-free. Negative fixtures: off the image of q the predicate holds vacuously even when A holds nowhere, so it says nothing about reports no state produces (allAlong_off_image, offImage_vacuous); a mixed fibre defeats exact descent (mixed_fiber_exact_fails; the general mixed-fibre obstruction is cited from ZeroEquivalence.unary_no_factor_of_witness, not restated); the disjunction analogue of allAlong_and is false (disjunction_not_distributed). Differences from the source: renamed definitions, universe-polymorphic types, own proofs, composition stated in the opposite direction; function-equality forms left out because they need funext and propext. Admissions: Prop-valued predicates with no decidability, the report map q is given, Lean core as host. OPEN/OWED: equality forms of the composition law; the existential left adjoint.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: The report map `q` (and `r` in the composition law) is given, not constructed. Predicates are `Prop`-valued and no decidability is assumed. The bridge theorem `propFiberConstant_iff_descent` uses Bool-valued reports with `a x = true` as the predicate.
- **Carrier Domain**: Arbitrary types `X : Type u`, `Y : Type v`, `Z : Type w`. Fixtures: `onePoint : Unit → Bool` and `collapse : Bool → Unit`.

### 1.4 Governing Obligation
Keep the 12 theorems of `WitnessedDifference.UniversalImageDescent` (`fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`) checked by `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` against the receipt `dag/derivations/06_wdp/evidence/lean_receipts/wdp_universal_image_descent_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: Formal distinction, as named in the Lean header and the node statement. The mixed-fibre obstruction in general form is cited from `ZeroEquivalence.unary_no_factor_of_witness` and is not restated here; what is carried is its effect on `allAlong` in one fixture. Not an operational specification and not a performed witnessing.
- **What it supports**: For a given `q`: the adjunction between pullback along `q` and `allAlong q`; soundness; greatest-sound; exact descent if and only if fibre constancy; agreement with `Descent.FiberConstant` for Bool reports; the composition law and distribution over conjunction, all as `Iff` statements with no axioms.
- **What it does not support**: Equality forms between functions (`allAlong (r ∘ q) A = ...`), which the Lean header leaves out because they would need funext and propext; the existential left adjoint (image of a predicate), which is not part of the source; a disjunction law (the fixture shows it is false); any claim about reports outside the image of `q`; any authority or institutional reading.
- **Minimum or bound**: None is claimed. `allAlong_greatest_sound` is an order statement: task, restating a predicate on reports; comparison class, predicates `B` on `Y` that are sound for `A` along `q`; order, pointwise implication. It is a greatest element in that order, not a cost minimum.
- **Narrowest defensible claim**: For every `q`, `A` and `B` of the stated types the quoted `Iff` statements hold in Lean core 4.33.0 with no axioms, and the three fixtures hold as stated.
- **Next test needed**: The two items the node statement lists as OPEN/OWED: the equality forms of the composition law and the existential left adjoint. Neither is carried.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.UniversalImageDescent`
- **Source File**: `fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_universal_image_descent_verification.json` (`verified`: true; `theorems_checked`: 12; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `412a99deb93275f73d6a7533e0003c796b9c7372b27c7aba8f91b498bfa45e6d`)
- **Direct imports recorded in the receipt**: `fm/lean/Math/WitnessedDifference/Descent.lean`
- **Legacy source and differences**: LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, `papers/100_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean`; the Lean header records that the PFP file at revision `8050c66900899771766f33e8f5fdd200b7dd9120` is a byte-identical mirror. Differences recorded there: renamed definitions (`all_q` to `allAlong`, `FiberConstant` to `PropFiberConstant`), universe-polymorphic types, own proofs, the composition law stated in the opposite direction, and no authority reading kept.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`; theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=
  ∀ x, q x = y → A x
def PropFiberConstant {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) : Prop :=
  ∀ x x', q x = q x' → (A x ↔ A x')
theorem allAlong_adjunction {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (B : Y → Prop) : (∀ x, B (q x) → A x) ↔ (∀ y, B y → allAlong q A y)
theorem allAlong_sound {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (x : X) : allAlong q A (q x) → A x
theorem allAlong_greatest_sound {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) : (∀ x, allAlong q A (q x) → A x) ∧ ∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, B y → allAlong q A y
theorem allAlong_exact_iff {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) : (∀ x, allAlong q A (q x) ↔ A x) ↔ PropFiberConstant q A
theorem propFiberConstant_iff_descent {X : Type u} {Y : Type v} (q : X → Y) (a : X → Bool) : PropFiberConstant q (fun x => a x = true) ↔ WitnessedDifference.Descent.FiberConstant q a
theorem allAlong_comp {X : Type u} {Y : Type v} {Z : Type w} (q : X → Y) (r : Y → Z) (A : X → Prop) (z : Z) : allAlong (r ∘ q) A z ↔ allAlong r (allAlong q A) z
theorem allAlong_and {X : Type u} {Y : Type v} (q : X → Y) (A B : X → Prop) (y : Y) : allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∧ allAlong q B y
theorem allAlong_off_image {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) (hy : ∀ x, q x ≠ y) : allAlong q A y
theorem offImage_vacuous : allAlong onePoint (fun _ => False) false ∧ ¬ allAlong onePoint (fun _ => False) true
theorem mixed_fiber_exact_fails : ¬ PropFiberConstant collapse (fun x => x = true) ∧ ¬ allAlong collapse (fun x => x = true) (collapse true) ∧ (fun x : Bool => x = true) true
theorem disjunction_not_distributed : allAlong collapse (fun x => x = true ∨ x = false) () ∧ ¬ (allAlong collapse (fun x => x = true) () ∨ allAlong collapse (fun x => x = false) ())
```

All 12 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `allAlong_adjunction`: no axioms
- `allAlong_sound`: no axioms
- `allAlong_maximal`: no axioms
- `allAlong_greatest_sound`: no axioms
- `allAlong_exact_iff`: no axioms
- `propFiberConstant_iff_descent`: no axioms
- `allAlong_comp`: no axioms
- `allAlong_and`: no axioms
- `allAlong_off_image`: no axioms
- `offImage_vacuous`: no axioms
- `mixed_fiber_exact_fails`: no axioms
- `disjunction_not_distributed`: no axioms

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/06_wdp/evidence/lean_receipts/wdp_universal_image_descent_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 12 theorems: none: 12. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`. Per the Lean header, the `Iff`-form theorems use no `simp` and no `rw` with propositional equalities.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g10/tests/test_universal_image_descent_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. `allAlong q A y` quantifies over all states with report `y`; the module gives no procedure for evaluating it and assumes no decidability. The fixtures are closed statements on `Unit` and `Bool`.

### 3.3 Exact Arithmetic & Refusal Semantics
No numeric computation occurs. There is no refusal path in the module; a predicate that is not fibre-constant is covered by the sound, non-exact form.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`, by any axiom appearing in the census of these twelve theorems (the receipt records none), or by one of the mutations of §4.2 compiling.

### 4.2 Concrete Negative Controls & Countermodels
- `offImage_vacuous`: with `onePoint : Unit → Bool` and the predicate that holds nowhere, `allAlong` holds at the report `false`, which no state produces, and fails at `true`.
- `mixed_fiber_exact_fails`: for `collapse : Bool → Unit` and `A x := x = true`, `A` is not `PropFiberConstant`, `allAlong collapse A (collapse true)` fails, and `A true` holds.
- `disjunction_not_distributed`: the disjunction analogue of `allAlong_and` is false on the same map.
- Statement mutations in `code/rust/checks/checks_g10/tests/test_universal_image_descent_mutations.rs`, each of which must fail to compile: `M1_allAlong_negated_body`, `M2_adjunction_reversed_left`, `M3_sound_converse`, `M4_greatest_reversed`, `M5_fiber_constant_conjunction`, `M6_and_becomes_or`, `M7_off_image_drops_hypothesis`, `M8_one_point_map_hits_false`, `M9_offimage_fixture_wrong_report`, `M10_disjunction_fixture_both_true`, `M11_mixed_fiber_pointwise_a_false`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g10/tests/test_universal_image_descent_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-43`, `TFQ-0626`, `TFQ-0660`, `TFQ-0593`
- **Downstream Children**: `DER-153`, `DER-160`

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic; Prop-valued predicates, no decidability and a given report map q are free admissions listed separately.
- from `DER-43` (extends_to; DERIVED; Witnessed-Difference Constrained Pointwise Observer Descent: Sheaf Condition Split, Unique Union Glue, and Admissibility Countermodel): sits beside observer descent: both concern glueing along a given report map; no result of DER-43 is used
- from `TFQ-0626` (extends_to; DERIVED; Wdp Gb01 Proposal Admission Fiber Constancy): the Prop-valued fibre-constancy criterion generalises the report-factorization criterion for Bool decisions
- from `TFQ-0660` (extends_to; DERIVED; Wdp Sc13 Component Reports Decoder Presheaf Gluing): decoder existence iff fibre constancy has a Prop-valued exact-descent form here
- from `TFQ-0593` (derives; DERIVED; Spatial Curved Complex Fiber Constancy and Descent): imports Descent and uses FiberConstant in propFiberConstant_iff_descent
- to `DER-153` (extends_to; DERIVED; Greatest Sound Report-Only Acceptor, Verdict Ceiling and k-Pair Error Floor): whole-fiber acceptance is the all-along acceptance of the image-descent module on another carrier; cited, not imported
- to `DER-160` (derives; DERIVED; Record-Relative Determination Operator: Factivity, Introspection, Refinement and Sound Gates): Imports UniversalImageDescent; Determined r p x is allAlong r p (r x) and the gate statement is derived from allAlong_maximal.
