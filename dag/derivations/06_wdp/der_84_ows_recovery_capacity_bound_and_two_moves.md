---
id: "DER-84"
code: "OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES"
title: "ows_recovery_capacity_bound_and_two_moves"
stage: "06_wdp"
status: "DERIVED"
uuid: "d3d21af8-2c24-58aa-8129-636308153c66"
parents:
  - "DER-83"
  - "OWE-01"
  - "OWE-03"
children:
  - "DER-85"
  - "OWE-14"
  - "OWE-15"
  - "IMG-03"
ledger_rows:
  - "N29"
  - "N30"
  - "N31"
lean_module: "OmegaCodex.Recovery"
lean_theorems:
  - "int_sq_nonneg"
  - "sq_sum_le_twice"
  - "chsh_sq_le_eight_of_bitClause"
  - "counting_table_violates_bitClause"
  - "all_agree_table_meets_bitClause"
  - "counting_table_capacity_eight"
  - "counting_account_violates_bitClause"
  - "law_of_upper_half"
  - "cap_vzero"
  - "cap_vneg"
  - "cap_double"
  - "pol_symm"
  - "pol_double_right"
  - "pol_add_left"
  - "pol_add_right"
  - "pol_vzero_left"
  - "pol_vneg_left"
  - "pol_smul_nat"
  - "pol_smul_left"
  - "pol_smul_right"
  - "pol_self"
  - "cap_smul_sq"
  - "cap_expand"
  - "le_mul_of_nonneg_of_one_le"
  - "mul_le_neg_of_nonneg_of_le_neg_one"
  - "pol_eq_zero_of_independent"
  - "independent_of_pol_zero"
  - "independent_iff_pol_zero"
  - "reciprocity_of_law"
  - "bit_clause_of_law"
  - "chsh_sq_le_eight_of_law"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-84: Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-84` (`OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean/OmegaCodex/Recovery.lean, over stagings S -> Int with pointwise operations and a capacity map cap : Staging S -> Int (ordered target Int, declared): (p + q)^2 <= 2 (p^2 + q^2) and the bit clause (e00 + e10)^2 + (e01 - e11)^2 <= 4 gives (e00 + e01 + e10 - e11)^2 <= 8 (sq_sum_le_twice, chsh_sq_le_eight_of_bitClause); the counting table (1, 1, 1, -1) violates the clause with value 8 while the all-agree table meets it with 4, and the correlators of the two-sector counting account violate it (counting_table_violates_bitClause, all_agree_table_meets_bitClause, counting_table_capacity_eight, counting_account_violates_bitClause); the upper half of the law with doubling gives the full law (law_of_upper_half); from the law: cap vzero = 0, evenness, doubling (cap_vzero, cap_vneg, cap_double), the polarized pairing pol u v = cap (u + v) - cap (u - v) is symmetric, additive in each argument, integer-homogeneous, and satisfies pol u u = 4 cap u (pol_symm, pol_double_right, pol_add_left, pol_add_right, pol_vzero_left, pol_vneg_left, pol_smul_nat, pol_smul_left, pol_smul_right, pol_self, cap_smul_sq, cap_expand); under the law and nonnegativity, independence with cleared denominators holds iff the polarized pairing vanishes, hence reciprocity (le_mul_of_nonneg_of_one_le, mul_le_neg_of_nonneg_of_le_neg_one, pol_eq_zero_of_independent, independent_of_pol_zero, independent_iff_pol_zero, reciprocity_of_law); for additive probes bounded by the capacity and stagings of capacity at most 1, the law gives the bit clause and S^2 <= 8 (bit_clause_of_law, chsh_sq_le_eight_of_law). No continuity and no ordering beyond Int is used. The law and reciprocity themselves are Props, not derived here (OWE-14, OWE-15).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `OmegaCodex.Recovery`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `OmegaCodex.Recovery` (`lean4/OmegaCodex/Recovery.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `OmegaCodex.Recovery` (`31` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `OmegaCodex.Recovery`
- **Source File**: `lean4/OmegaCodex/Recovery.lean`
- **Verification Receipt**: `docs/omega_codex_recovery_verification.json`

### 2.2 Primary Declarations & Theorems
- `int_sq_nonneg`
- `sq_sum_le_twice`
- `chsh_sq_le_eight_of_bitClause`
- `counting_table_violates_bitClause`
- `all_agree_table_meets_bitClause`
- `counting_table_capacity_eight`
- `counting_account_violates_bitClause`
- `law_of_upper_half`
- `cap_vzero`
- `cap_vneg`
- `cap_double`
- `pol_symm`
- `pol_double_right`
- `pol_add_left`
- `pol_add_right`
- `pol_vzero_left`
- `pol_vneg_left`
- `pol_smul_nat`
- `pol_smul_left`
- `pol_smul_right`
- `pol_self`
- `cap_smul_sq`
- `cap_expand`
- `le_mul_of_nonneg_of_one_le`
- `mul_le_neg_of_nonneg_of_le_neg_one`
- `pol_eq_zero_of_independent`
- `independent_of_pol_zero`
- `independent_iff_pol_zero`
- `reciprocity_of_law`
- `bit_clause_of_law`
- `chsh_sq_le_eight_of_law`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `OmegaCodex.Recovery` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `OmegaCodex.Recovery` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/omega_codex_recovery_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-83`, `OWE-01`, `OWE-03`
- **Downstream Children**: `DER-85`, `OWE-14`, `OWE-15`, `IMG-03`
