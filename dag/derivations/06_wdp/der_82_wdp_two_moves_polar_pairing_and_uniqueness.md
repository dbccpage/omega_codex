---
id: "DER-82"
code: "WDP-TWO-MOVES-POLAR-PAIRING-AND-UNIQUENESS"
title: "wdp_two_moves_polar_pairing_and_uniqueness"
stage: "06_wdp"
status: "DERIVED"
uuid: "466279e4-d327-5298-9661-3ceb78223d1d"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-14"
  - "OWE-15"
  - "OWE-16"
  - "DER-78"
  - "DER-79"
  - "DER-80"
  - "DER-81"
  - "DER-51"
  - "DER-61"
  - "DER-62"
children:
  - "IMG-03"
ledger_rows:
  - "N20"
  - "N29"
  - "RT-07"
lean_module: "WitnessedDifference.TwoMoves"
lean_theorems:
  - "upper_implies_law"
  - "polar_additive"
  - "polar_additive_right"
  - "polar_int_homogeneous"
  - "polar_int_homogeneous_right"
  - "four_N_linear_comb"
  - "law_implies_capacity_bound"
  - "law_implies_reciprocity"
  - "polar_is_the_readout"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-82: Conditional Closure Under the Two Moves: Polar Bi-Additivity, Integer Homogeneity, Capacity Bound, Reciprocity, and Readout Uniqueness

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-82` (`WDP-TWO-MOVES-POLAR-PAIRING-AND-UNIQUENESS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 formalization in WitnessedDifference.TwoMoves (Slices S7-S8, 9 theorems, zero placeholders, zero Classical.choice): conditional on presentation-observation reciprocity (OWE-14), witness capacity conservation (OWE-15), and quadratic-surd scalar action (OWE-16), derives full capacity conservation from its upper half (upper_implies_law), bi-additivity and integer homogeneity of the polarised pairing (polar_additive, polar_additive_right, polar_int_homogeneous, polar_int_homogeneous_right, four_N_linear_comb), the discrete integer Cauchy-Schwarz capacity bound polar(u,v)^2 <= 16*N(u)*N(v) (law_implies_capacity_bound), presentation-observation reciprocity (law_implies_reciprocity), and uniqueness of the polarised readout on the integer carrier (polar_is_the_readout).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `reciprocity_admission`, `capacity_conservation_admission`, `sqrt2_scalar_action_admission`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.TwoMoves`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.TwoMoves` (`lean4/WitnessedDifference/TwoMoves.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.TwoMoves` (`9` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.TwoMoves`
- **Source File**: `lean4/WitnessedDifference/TwoMoves.lean`
- **Verification Receipt**: `docs/wdp_two_moves_verification.json`

### 2.2 Primary Declarations & Theorems
- `upper_implies_law`
- `polar_additive`
- `polar_additive_right`
- `polar_int_homogeneous`
- `polar_int_homogeneous_right`
- `four_N_linear_comb`
- `law_implies_capacity_bound`
- `law_implies_reciprocity`
- `polar_is_the_readout`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.TwoMoves` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.TwoMoves` for which the target invariant fails in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`, or by a receipt hash mismatch in `docs/wdp_two_moves_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-14`, `OWE-15`, `OWE-16`, `DER-78`, `DER-79`, `DER-80`, `DER-81`, `DER-51`, `DER-61`, `DER-62`
- **Downstream Children**: `IMG-03`
