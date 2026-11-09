---
id: "DER-15"
code: "RT-07-RT-08-NATURAL-SECTION-AND-HOLONOMY"
title: "rt_07_rt_08_natural_section_and_holonomy"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "45c80e5f-593e-5937-b227-93b0c63fd6e1"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-13"
children:
  - "IMG-01"
  - "DER-52"
ledger_rows:
  - "N11"
  - "N17"
  - "N18"
  - "N28"
  - "N30"
  - "RT-06"
  - "RT-07"
  - "RT-08"
lean_module: "LocalGlobalObstruction"
lean_theorems:
  - "fixed_pair_of_natural_section"
  - "natural_section_exists_iff_fixed_pair"
  - "rt07_carrier_fixed_point_insufficient_fin3"
  - "selection_is_possible_naturality_is_not"
  - "untwisted_triangle_glues_uniquely"
  - "twisted_triangle_pairwise_solvable_no_global"
  - "faithful_network_descent_forces_trivial_loops"
python_oracle: "audit/2026-11-05_minimal_chain/10_post_seal_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15: Off-Diagonal Fixed-Pair Criterion for Natural Sections and Twisted Holonomy Obstruction (RT-07 / RT-08)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-15` (`RT-07-RT-08-NATURAL-SECTION-AND-HOLONOMY`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
A natural section sec : Unit -> alpha x alpha of AdmissiblePair obs under endomorphism sigma exists iff sigma fixes both components of an admissible pair; on Bool with obs = id and sigma = counterpart, raw admissible selection (false, true) exists while naturality is obstructed, and on Fin 3 a single fixed carrier point 0 under swap3 is insufficient (N17 / RT-07); on a 3-locus Bool triangle, untwisted transports glue uniquely while twisted transports are pairwise solvable with no global section (N18 / RT-08); faithful network descent forces trivial loop holonomy (RT-06).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `LocalGlobalObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `LocalGlobalObstruction` (`lean4/LocalGlobalObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `LocalGlobalObstruction` (`7` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/10_post_seal_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `LocalGlobalObstruction`
- **Source File**: `lean4/LocalGlobalObstruction.lean`
- **Verification Receipt**: `docs/local_global_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `fixed_pair_of_natural_section`
- `natural_section_exists_iff_fixed_pair`
- `rt07_carrier_fixed_point_insufficient_fin3`
- `selection_is_possible_naturality_is_not`
- `untwisted_triangle_glues_uniquely`
- `twisted_triangle_pairwise_solvable_no_global`
- `faithful_network_descent_forces_trivial_loops`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `LocalGlobalObstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `LocalGlobalObstruction` for which the target invariant fails in `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`, or by a receipt hash mismatch in `docs/local_global_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-13`
- **Downstream Children**: `IMG-01`, `DER-52`
