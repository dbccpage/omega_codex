---
id: "DER-83"
code: "OWS-CORE-COUNTING-COST-ACCOUNT-INDEPENDENCE-BOOKKEEPING"
title: "ows_core_counting_cost_account_independence_bookkeeping"
stage: "06_wdp"
status: "DERIVED"
uuid: "ec7dc120-4203-5171-94ca-011e2c9d913b"
parents:
  - "DER-27"
  - "DER-14"
  - "DER-51"
  - "DER-01"
  - "OWE-01"
  - "OWE-03"
children:
  - "DER-84"
  - "OWE-14"
ledger_rows:
  - "N05"
  - "N06"
  - "N29"
  - "N30"
  - "OQ-07"
  - "RT-11"
lean_module: "OmegaCodex.Core"
lean_theorems:
  - "vadd_comm"
  - "vsub_eq_neg_vsub"
  - "vsub_eq_vadd_vneg"
  - "vadd_vzero"
  - "vsub_vzero"
  - "vzero_vadd"
  - "vzero_vsub"
  - "vadd_self"
  - "vsub_self"
  - "vadd_vneg_self"
  - "vadd_vsub_self"
  - "vsub_vadd_vsub"
  - "vadd_vadd_right"
  - "vsub_vadd_right"
  - "vadd_vsub_right"
  - "vsub_vsub_right"
  - "vadd_vadd_vadd"
  - "vsub_vadd_vadd"
  - "vadd_vsub_vsub"
  - "vsub_vsub_vsub"
  - "vsmul_zero_cast"
  - "vsmul_succ"
  - "vsmul_neg"
  - "four_sq"
  - "cost_vzero"
  - "cost_head"
  - "decompose"
  - "disjoint_head_rest"
  - "supported_rest"
  - "weightedCount_congr"
  - "counting_cost_forced"
  - "weight_equal_along_relabeling"
  - "sector_bound"
  - "pairingOn_le_costOn"
  - "pairing_le_countCost"
  - "countCost_e1"
  - "countCost_e2"
  - "countCost_fplus"
  - "countCost_fminus"
  - "probeBound_fplus"
  - "probeBound_fminus"
  - "pr_correlators"
  - "pr_account_reaches_four"
  - "prob4_normalized"
  - "prob4_marginal_left"
  - "prob4_marginal_right"
  - "prob4_nonneg"
  - "basis_defect_four"
  - "comparison_changes_total"
  - "countCost_double"
  - "countCapacity_doubling"
  - "e1_independent_of_fminus"
  - "fminus_not_independent_of_e1"
  - "e1_certificate_family"
  - "fminus_certificate_unique"
  - "nonneg_pairs_self_dual"
  - "nonneg_pair_splits"
  - "axis_of_unit_cost"
  - "signed_permutation_of_counting_invariant"
  - "counting_symmetries_are_signed_permutations"
  - "iabs_of_nonneg"
  - "iabs_third_order_sum_zero"
python_oracle: "code/python/src/wdp/chapters/ch22_synthesis_calculus.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-83: Counting Cost Forced on a Declared Sector List, Two-Sector Counting Account Reaching 4, One-Way Independence, Signed-Permutation Bookkeeping, and the Dual Bound on a Sector List

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-83` (`OWS-CORE-COUNTING-COST-ACCOUNT-INDEPENDENCE-BOOKKEEPING`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean/OmegaCodex/Core.lean: on a declared repeat-free sector list, a cost that is disjoint-support additive, nonnegatively homogeneous, and sign-symmetric equals the counting cost with weights read off single cuts (counting_cost_forced, cost_head, decompose), and weights are equal along any cost-preserving relabeling (weight_equal_along_relabeling); a probe within the declared weights never reads more than the counting cost on a sector list (sector_bound, pairingOn_le_costOn) and on two sectors (pairing_le_countCost); the two-sector counting account with stagings (1, 0), (0, 1) and probes (1, 1), (1, -1) has correlators (1, 1, 1, -1), readout sum 4, basis defect +4, nonnegative normalized tables with both marginals 1/2 (pr_correlators, pr_account_reaches_four, basis_defect_four, prob4_nonneg, prob4_normalized, prob4_marginal_left, prob4_marginal_right), and its comparison changes the total cost pair-dependently (comparison_changes_total); (1, 0) is independent of (1, -1) for every rational multiple while the reverse fails at a = -1, b = 1, (1, 0) is read at full cost by the family (1, s) and (1, -1) by one probe only (e1_independent_of_fminus, fminus_not_independent_of_e1, e1_certificate_family, fminus_certificate_unique); nonnegative pairs are self-dual and split with zero pairing (nonneg_pairs_self_dual, nonneg_pair_splits); an additive, sign-respecting, cost-preserving map of the two-sector counting account sends the two unit stagings to one of the eight signed permutation pairs (signed_permutation_of_counting_invariant, counting_symmetries_are_signed_permutations); the counting cost doubles under the double map and the counting capacity scales by 4 (countCost_double, countCapacity_doubling); the third-order sum of iabs vanishes on nonnegative values (iabs_third_order_sum_zero). Declared: the sector list, the three cost laws, the probe bound, the readout prescription prob4.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `OmegaCodex.Core`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `OmegaCodex.Core` (`lean4/OmegaCodex/Core.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `OmegaCodex.Core` (`62` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `OmegaCodex.Core`
- **Source File**: `lean4/OmegaCodex/Core.lean`
- **Verification Receipt**: `docs/omega_codex_core_verification.json`

### 2.2 Primary Declarations & Theorems
- `vadd_comm`
- `vsub_eq_neg_vsub`
- `vsub_eq_vadd_vneg`
- `vadd_vzero`
- `vsub_vzero`
- `vzero_vadd`
- `vzero_vsub`
- `vadd_self`
- `vsub_self`
- `vadd_vneg_self`
- `vadd_vsub_self`
- `vsub_vadd_vsub`
- `vadd_vadd_right`
- `vsub_vadd_right`
- `vadd_vsub_right`
- `vsub_vsub_right`
- `vadd_vadd_vadd`
- `vsub_vadd_vadd`
- `vadd_vsub_vsub`
- `vsub_vsub_vsub`
- `vsmul_zero_cast`
- `vsmul_succ`
- `vsmul_neg`
- `four_sq`
- `cost_vzero`
- `cost_head`
- `decompose`
- `disjoint_head_rest`
- `supported_rest`
- `weightedCount_congr`
- `counting_cost_forced`
- `weight_equal_along_relabeling`
- `sector_bound`
- `pairingOn_le_costOn`
- `pairing_le_countCost`
- `countCost_e1`
- `countCost_e2`
- `countCost_fplus`
- `countCost_fminus`
- `probeBound_fplus`
- `probeBound_fminus`
- `pr_correlators`
- `pr_account_reaches_four`
- `prob4_normalized`
- `prob4_marginal_left`
- `prob4_marginal_right`
- `prob4_nonneg`
- `basis_defect_four`
- `comparison_changes_total`
- `countCost_double`
- `countCapacity_doubling`
- `e1_independent_of_fminus`
- `fminus_not_independent_of_e1`
- `e1_certificate_family`
- `fminus_certificate_unique`
- `nonneg_pairs_self_dual`
- `nonneg_pair_splits`
- `axis_of_unit_cost`
- `signed_permutation_of_counting_invariant`
- `counting_symmetries_are_signed_permutations`
- `iabs_of_nonneg`
- `iabs_third_order_sum_zero`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `OmegaCodex.Core` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `OmegaCodex.Core` for which the target invariant fails in `code/python/src/wdp/chapters/ch22_synthesis_calculus.py`, or by a receipt hash mismatch in `docs/omega_codex_core_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_18_to_22_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-27`, `DER-14`, `DER-51`, `DER-01`, `OWE-01`, `OWE-03`
- **Downstream Children**: `DER-84`, `OWE-14`
