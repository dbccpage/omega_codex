---
id: "DER-29"
code: "SLICE-XIV-PAIR-QUOTIENT-MULTIPLICITY-AND-SYMMETRY-FLOOR-BRIDGE"
title: "slice_xiv_pair_quotient_multiplicity_and_symmetry_floor_bridge"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "ab5d95e4-be57-5b4d-a6db-9491ded6e371"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-02"
  - "DER-03"
children:
  - "OWE-06"
  - "DER-56"
ledger_rows:
  - "N10"
  - "N12"
  - "N16"
lean_module: "TorsorAndOperations"
lean_theorems:
  - "diagSwap_involutive_and_free"
  - "transposePair_fixed_iff_diagonal"
  - "pairToFin3_surjective"
  - "pairToFin3_kernel_iff"
  - "pairToFin3_intertwines_swap3_and_offer12"
  - "pairToFin3Dual_intertwines_swap3"
python_oracle: "audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-29: Endogenous Pair-Quotient Multiplicity Bridge (Bool × Bool → Fin 3) and S2Bool × S2Bool Symmetry-Floor Intertwiners

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-29` (`SLICE-XIV-PAIR-QUOTIENT-MULTIPLICITY-AND-SYMMETRY-FLOOR-BRIDGE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Constructs the 4-element pair space Bool x Bool with diagonal S2Bool action diagSwap and coordinate exchange transposePair (diagSwap_involutive_and_free, transposePair_fixed_iff_diagonal) and exhibits two canonical surjective 3-class quotients pairToFin3 and pairToFin3Dual onto Fin 3 (pairToFin3_surjective, pairToFin3_kernel_iff) that collapse the diagonal or off-diagonal orbit to the fixed point 0 of swap3 and intertwine diagSwap / transposePair with swap3 and offer12 (pairToFin3_intertwines_swap3_and_offer12, pairToFin3Dual_intertwines_swap3), narrowing OWE-06 to non-quotient single-copy carrier extension beyond 2 elements without product formation.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S2_symmetric_closure`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `TorsorAndOperations`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `TorsorAndOperations` (`lean4/TorsorAndOperations.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `TorsorAndOperations` (`6` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `TorsorAndOperations`
- **Source File**: `lean4/TorsorAndOperations.lean`
- **Verification Receipt**: `docs/torsor_and_operations_verification.json`

### 2.2 Primary Declarations & Theorems
- `diagSwap_involutive_and_free`
- `transposePair_fixed_iff_diagonal`
- `pairToFin3_surjective`
- `pairToFin3_kernel_iff`
- `pairToFin3_intertwines_swap3_and_offer12`
- `pairToFin3Dual_intertwines_swap3`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `TorsorAndOperations` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `TorsorAndOperations` for which the target invariant fails in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`, or by a receipt hash mismatch in `docs/torsor_and_operations_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-02`, `DER-03`
- **Downstream Children**: `OWE-06`, `DER-56`
