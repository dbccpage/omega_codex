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

- **Statement** S1.1 specializes unary descent on the quotient by the frozen observer's zero relation. A question factors exactly when it is constant on each class. The factor equals the frozen quotient lift everywhere.

- **Holds On (Terms)** The registered node holds on `S0_lean_core_host` and `M2_indexed_context_family`. This specialization takes a single `DiffObs X R`, its supplied zero-equivalence proofs, and a named `f : X → Y` at `Type 0`. The proof uses Lean equality and quotient elimination. No indexed family, selected representatives, finite carrier or decision procedure appears as an extra argument.

- **Discharges / Extends** Adds correspondence evidence to DER-05. The proof specializes `unary_descends_iff` and `unaryFactor_unique` at `DiffInterface.obsSetoid O`. The adapter reuses the comparison and zero predicate. The existing typed parents OWE-01 and OWE-04, status and mathematical dependencies carry forward. S1.3 and S3.2 cover subsequent questions about updates. The authorization, L1, spine, succession and continuum obligations remain open on their own terms.

- **Counterexamples / Excluded Scope** countermodel: Two red cards agree in the observer quotient and disagree on “is A?”. The Boolean kernels in `same_zeroRel_different_descent` have identical zero relations and different raw-comparator descent verdicts. obstructs: Neither a question separating zero-related inputs nor arbitrary raw comparison values can be recovered merely by forming the quotient. Unused report values also escape quotient-wide uniqueness.

- **Lean / Rust / Receipt Pointers** [Bridge](../../../lean4/OmegaCodexEschaton/ObsDescentBridge.lean) · [Compiler receipt](../../../education/4_genesis_primitives/omega_codex_eschaton/verification/obs_descent_bridge.json) · [Owner receipt](lean_receipts/zero_equivalence_verification.json) · [Rust owner checker](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Lesson 001](../../../education/4_genesis_primitives/omega_codex_eschaton/Genesis_Reconstruction.md#read-the-bridge-in-lean)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-05` (`N28-N33-ZERO-EQUIVALENCE-AND-RESIDUAL-QUOTIENT`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Every observation kernel K : alpha -> beta induces an equivalence relation zeroRel; the canonical map factors injectively through ResidualQuotient K; collapse to a subsingleton quotient holds iff all pairs are zero-related; static kernel equivalence does not determine terminal behavior under admissible extensions.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `ZeroEquivalence`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `ZeroEquivalence` (`lean4/ZeroEquivalence.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `ZeroEquivalence` (`62` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ZeroEquivalence`
- **Source File**: `lean4/ZeroEquivalence.lean`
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

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `ZeroEquivalence` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/lean_receipts/zero_equivalence_verification.json`.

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
