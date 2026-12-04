---
id: "DER-05"
code: "N28-N33-ZERO-EQUIVALENCE-AND-RESIDUAL-QUOTIENT"
title: "n28_n33_zero_equivalence_and_residual_quotient"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "b4d72b05-2376-5fed-b359-6996a593650f"
parents:
  - "OWE-01"
  - "OWE-04"
children:
  - "DER-06"
  - "DER-09"
  - "DER-11"
  - "DER-12"
  - "DER-13"
  - "DER-31"
  - "DER-34"
  - "DER-35"
  - "DER-39"
  - "DER-41"
  - "DER-43"
  - "DER-86"
ledger_rows:
  - "N18"
  - "N28"
  - "N29"
  - "N30"
  - "N31"
  - "N32"
  - "N33"
lean_module: "ZeroEquivalence"
lean_theorems:
  - "zeroRel_equivalence"
  - "nonzero_irrefl"
  - "nonzero_symm"
  - "nonzero_implies_ne"
  - "classOf_eq_iff_zeroRel"
  - "nonzero_iff_classes_ne"
  - "exists_nonzero_iff_distinct_classes"
  - "quotient_subsingleton_iff"
  - "unaryFactor_mk"
  - "unary_descends_iff"
  - "unaryFactor_unique"
  - "unary_no_factor_of_witness"
  - "binaryFactor_mk"
  - "binary_descends_iff"
  - "binaryFactor_unique"
  - "binary_no_factor_of_witness"
  - "zero_status_descends_iff_refines"
  - "zero_status_descends_own"
  - "deltaFactor_exists_iff_deltaCongruent"
  - "pair_descends_iff"
  - "localGreenGlobalRed_pair_obstruction"
  - "fromSetoid_zeroRel"
  - "forget_reconstruct_zeroRel"
  - "fromSetoid_exact_descends"
  - "exact_descends_implies_zero_status"
  - "four_fixtures_zero_status_descends"
  - "constantAllZero_one_class"
  - "constantAllZero_exact_descends"
  - "nonconstantAllZero_one_class"
  - "nonconstantAllZero_failure_witness"
  - "nonconstantAllZero_not_exact_descends"
  - "binary_zeroRel_iff_eq"
  - "binary_nonzero_iff_S2"
  - "binary_two_classes"
  - "binary_exact_descends"
  - "rich_zeroRel_classes"
  - "rich_two_classes"
  - "rich_failure_witness"
  - "rich_not_exact_descends"
  - "presentation_inequality_without_class_inequality"
  - "same_zeroRel_different_values"
  - "same_zeroRel_different_descent"
  - "finite_localGreenGlobalRed"
  - "isolatedEdge_irrefl"
  - "isolatedEdge_symm"
  - "isolatedEdge_witness"
  - "isolatedEdge_not_zero_complement"
  - "isolatedEdge_not_equivalence_complement"
  - "empty_quotient"
  - "singleton_quotient"
  - "empty_exact_descends"
  - "singleton_exact_descends"
  - "empty_and_singleton_zero_status"
  - "relabel_zeroRel"
  - "relabel_nonzero"
  - "relabel_quotient_left_inverse"
  - "relabel_quotient_right_inverse"
  - "relabel_exact_descends_iff"
  - "relabel_unary_descends_iff"
  - "zero_status_refuses_nonzero_identification"
  - "nonzero_collision_violates_irrefl"
  - "static_kernel_does_not_determine_terminal"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-05: Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination

- **Statement** The native observer and the frozen S1.1 observer both support unary descent on their zero classes. A question factors exactly when it is constant on each class. On the shared types their projections and lifts agree by reduction. For observers on one carrier, inclusion of fine zero pairs in coarse zero pairs induces a surjection of their classes. It has a two-sided inverse exactly when the reverse inclusion also holds.

- **Holds On (Terms)** The registered node holds on `S0_lean_core_host` and `M2_indexed_context_family`. The native observer takes a comparison, zero predicate and three equivalence laws, with `X : Type u`, `R : Type v` and `f : X → Y` for `Y : Type w`. The compatibility theorem specializes to `Type 0`. The proof uses Lean equality and quotient elimination. No indexed family, selected representatives, finite carrier or decision procedure appears as an extra argument. S3.1 supplies both observers and the one-way inclusion. Its stage supplies liveness, retention, guarding and an observer. Closure-step demand membership and off-diagonalness require their own fields.

- **Discharges / Extends** Reconstructs the selected unary observer interface in Eschaton and records its correspondence. The native proofs specialize `unary_descends_iff` and `unaryFactor_unique` at `Observation.obsSetoid O`. On the shared types, `ObservationCompat.setoid_eq` identifies this setoid for a translated observer with `DiffInterface.obsSetoid O`, used in S1.1. The indexed-report instance recovers the three archived PreMssn task statements. The existing typed parents OWE-01 and OWE-04, status and mathematical dependencies carry forward. S1.3 and S3.2 cover subsequent questions about updates. The authorization, L1, spine, succession and continuum obligations remain open on their own terms. The S3.1 map specializes unary descent to the coarse projection. The comparison with the frozen setoid map is pointwise. On a fixed stage with only its observer refined, activity of a pair after refinement implies its previous activity.

- **Counterexamples / Excluded Scope** countermodel: Two red cards agree in the observer quotient and disagree on “is A?”. The Boolean kernels in `same_zeroRel_different_descent` have identical zero relations and different raw-comparator descent verdicts. obstructs: Neither a question separating zero-related inputs nor arbitrary raw comparison values can be recovered merely by forming the quotient. For an arbitrary report codomain, factors need not agree on unattained values. countermodel: Two distinct fine Boolean classes collapse to one coarse class. Either chosen Boolean gives a section. A dormant diagonal pair can satisfy all three stage gates. obstructs: A section cannot recover every starting fine class under strict coarsening, and activity alone cannot certify a distinct demanded pair.

- **Lean / Rust / Receipt Pointers** [Native observer](../../../lean4/OmegaCodexEschaton/Observation.lean) · [Native audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/observation.json) · [Compatibility audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/observation_compat.json) · [Bridge](../../../lean4/OmegaCodexEschaton/ObsDescentBridge.lean) · [Compiler receipt](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/obs_descent_bridge.json) · [Owner receipt](lean_receipts/zero_equivalence_verification.json) · [Rust owner checker](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Lesson 001](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Genesis_Reconstruction.md#the-maintained-observer) · [Stage and refinement](../../../lean4/OmegaCodexEschaton/StageRefinement.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/StageRefinementCompat.lean) · [Stage audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/stage_refinement.json) · [Comparison audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/stage_refinement_compat.json) · [Two-card lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Stage_Refinement.md)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-05` (`N28-N33-ZERO-EQUIVALENCE-AND-RESIDUAL-QUOTIENT`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
For K : Kernel α β, the supplied zero laws make ZeroRel K an equivalence. Two inputs project to the same class exactly when they are zero-related. The quotient is subsingleton exactly when all pairs are zero-related. A unary question factors uniquely exactly when it is constant on classes. At any supplied class, halted and identity step relations give different successor behavior.

### 1.3 Supplied terms

`Kernel α β` contains a comparison `δ : α → α → β`, a predicate `Zero : β → Prop`, and proofs of reflexivity, symmetry and transitivity for `Zero (δ x y)`. The general theorem takes arbitrary types. Forming its quotient uses the supplied laws. The unary question supplies its own answer type.

### 1.4 Verification

The [owner receipt](lean_receipts/zero_equivalence_verification.json) audits the maintained general kernel. The native and compatibility receipts above bind the local Lean sources used for the Eschaton reconstruction.

### 1.5 Scope of the finite checks

The historical Python/Rust fixtures in §3–4 test particular carriers and comparisons. Arithmetic and finite enumeration belong to those fixtures. The Lean unary theorem has neither premise. Update compatibility and the continuum obligations retain their separate terms.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ZeroEquivalence`
- **Source File**: `fm/lean/Studies/ZeroEquivalence.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json`

### 2.2 Primary Declarations & Theorems
- `zeroRel_equivalence`
- `nonzero_irrefl`
- `nonzero_symm`
- `nonzero_implies_ne`
- `classOf_eq_iff_zeroRel`
- `nonzero_iff_classes_ne`
- `exists_nonzero_iff_distinct_classes`
- `quotient_subsingleton_iff`
- `unaryFactor_mk`
- `unary_descends_iff`
- `unaryFactor_unique`
- `unary_no_factor_of_witness`
- `binaryFactor_mk`
- `binary_descends_iff`
- `binaryFactor_unique`
- `binary_no_factor_of_witness`
- `zero_status_descends_iff_refines`
- `zero_status_descends_own`
- `deltaFactor_exists_iff_deltaCongruent`
- `pair_descends_iff`
- `localGreenGlobalRed_pair_obstruction`
- `fromSetoid_zeroRel`
- `forget_reconstruct_zeroRel`
- `fromSetoid_exact_descends`
- `exact_descends_implies_zero_status`
- `four_fixtures_zero_status_descends`
- `constantAllZero_one_class`
- `constantAllZero_exact_descends`
- `nonconstantAllZero_one_class`
- `nonconstantAllZero_failure_witness`
- `nonconstantAllZero_not_exact_descends`
- `binary_zeroRel_iff_eq`
- `binary_nonzero_iff_S2`
- `binary_two_classes`
- `binary_exact_descends`
- `rich_zeroRel_classes`
- `rich_two_classes`
- `rich_failure_witness`
- `rich_not_exact_descends`
- `presentation_inequality_without_class_inequality`
- `same_zeroRel_different_values`
- `same_zeroRel_different_descent`
- `finite_localGreenGlobalRed`
- `isolatedEdge_irrefl`
- `isolatedEdge_symm`
- `isolatedEdge_witness`
- `isolatedEdge_not_zero_complement`
- `isolatedEdge_not_equivalence_complement`
- `empty_quotient`
- `singleton_quotient`
- `empty_exact_descends`
- `singleton_exact_descends`
- `empty_and_singleton_zero_status`
- `relabel_zeroRel`
- `relabel_nonzero`
- `relabel_quotient_left_inverse`
- `relabel_quotient_right_inverse`
- `relabel_exact_descends_iff`
- `relabel_unary_descends_iff`
- `zero_status_refuses_nonzero_identification`
- `nonzero_collision_violates_irrefl`
- `static_kernel_does_not_determine_terminal`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `ZeroEquivalence` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Historical finite verification mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Historical fixture controls and DAG references

### 4.1 Epistemic Falsification Boundary
A counterexample satisfying the mathematical terms would challenge the corresponding theorem. A fixture disagreement calls for checking the implementation against those terms. A receipt hash mismatch calls for checking which source was run.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`
- **Downstream Children**: `DER-06`, `DER-09`, `DER-11`, `DER-12`, `DER-13`, `DER-31`, `DER-34`, `DER-35`, `DER-39`, `DER-41`, `DER-43`, `DER-86`
