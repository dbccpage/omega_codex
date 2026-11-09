---
id: "DER-45"
code: "WDP-PRIMITIVE-ADMISSION-FLOOR-NO-PHANTOM-REDUCTION"
title: "wdp_primitive_admission_floor_no_phantom_reduction"
stage: "06_wdp"
status: "DERIVED"
uuid: "9220c683-4749-51ad-8db3-e80d1430b901"
parents:
  - "OWE-01"
  - "OWE-02"
  - "OWE-03"
  - "DER-01"
  - "DER-02"
  - "DER-32"
children:
  - "DER-46"
  - "DER-70"
ledger_rows:
  - "N00"
  - "N03"
  - "N05"
  - "N12"
lean_module: "WitnessedDifference.PrimitiveAdmissionFloor"
lean_theorems:
  - "endpoints_apart"
  - "no_cut_on_subsingleton"
  - "identification_breaks_law"
  - "instance_without_law_allows_singleton"
  - "law_without_instance_allows_singleton"
  - "minimum_has_two_orientations"
  - "raw_item_cost_ties"
  - "declared_arity_cost_selects"
python_oracle: "code/python/src/wdp/genesis_bridges/primitive_floor.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-45: Witnessed-Difference Primitive Admission Floor, Non-Empty Token Supply Requirement, and No-Phantom-Reduction Witnesses

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-45` (`WDP-PRIMITIVE-ADMISSION-FLOOR-NO-PHANTOM-REDUCTION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/PrimitiveAdmissionFloor.lean, establishes the primitive admission floor showing that an empty supply admits no witness token, every inhabited distinction or pair witness requires an explicit supply admission, and no internal re-indexing or projection creates an inhabited off-diagonal distinction from an empty or un-supplied carrier.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S3_endomorphism_composition`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.PrimitiveAdmissionFloor`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.PrimitiveAdmissionFloor` (`lean4/WitnessedDifference/PrimitiveAdmissionFloor.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/primitive_floor.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.PrimitiveAdmissionFloor` (`8` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/primitive_floor.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.PrimitiveAdmissionFloor`
- **Source File**: `lean4/WitnessedDifference/PrimitiveAdmissionFloor.lean`
- **Verification Receipt**: `docs/wdp_primitive_admission_floor_verification.json`

### 2.2 Primary Declarations & Theorems
- `endpoints_apart`
- `no_cut_on_subsingleton`
- `identification_breaks_law`
- `instance_without_law_allows_singleton`
- `law_without_instance_allows_singleton`
- `minimum_has_two_orientations`
- `raw_item_cost_ties`
- `declared_arity_cost_selects`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.PrimitiveAdmissionFloor` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/primitive_floor.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.PrimitiveAdmissionFloor` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/primitive_floor.py`, or by a receipt hash mismatch in `docs/wdp_primitive_admission_floor_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-02`, `OWE-03`, `DER-01`, `DER-02`, `DER-32`
- **Downstream Children**: `DER-46`, `DER-70`
