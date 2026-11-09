---
id: "DER-80"
code: "WDP-READOUT-PLURALITY-QUARTIC-AND-QS2-CONJUGATE"
title: "wdp_readout_plurality_quartic_and_qs2_conjugate"
stage: "06_wdp"
status: "DERIVED"
uuid: "a390deb0-5e93-53da-87b6-721fdcc58f52"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-76"
  - "DER-62"
children:
  - "DER-82"
ledger_rows:
  - "N29"
  - "RT-07"
lean_module: "WitnessedDifference.ReadoutPlurality"
lean_theorems:
  - "quadratic_conserved_two_sector"
  - "quartic_not_conserved_two_sector"
  - "qs2_weights"
  - "qs2_weights_nonneg"
  - "qs2_both_readouts_normalise"
  - "qs2_readouts_diverge"
  - "qs2_order_reversal"
  - "g_half_nonneg"
  - "g_half_two_sector_conserved"
  - "g_half_sq_ne"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-80: Readout Non-Uniqueness: Quartic Conservation Failure and Z[sqrt(2)] Galois Conjugate Plurality

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-80` (`WDP-READOUT-PLURALITY-QUARTIC-AND-QS2-CONJUGATE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 formalization in WitnessedDifference.ReadoutPlurality (Slice S5, 10 theorems, zero placeholders, zero Classical.choice): shows that two-sector comparison on [3,4,0] conserves the quadratic total (50 = 50) but breaks the quartic total (1348 != 2402), while over QS2 (Z[sqrt(2)]) both the standard quadratic readout and its Galois conjugate are nonnegative, conserve two-sector totals, and normalise to 289/289 = 1 on 17*c = (-(3+8*sqrt(2)), 12-2*sqrt(2)) yet diverge with reversed sector ordering, and the equal-weight average g_half(a+b*sqrt(2)) = a^2 + 2*b^2 fails multiplicativity (17 != 9).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ReadoutPlurality`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ReadoutPlurality` (`lean4/WitnessedDifference/ReadoutPlurality.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ReadoutPlurality` (`10` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ReadoutPlurality`
- **Source File**: `lean4/WitnessedDifference/ReadoutPlurality.lean`
- **Verification Receipt**: `docs/wdp_readout_plurality_verification.json`

### 2.2 Primary Declarations & Theorems
- `quadratic_conserved_two_sector`
- `quartic_not_conserved_two_sector`
- `qs2_weights`
- `qs2_weights_nonneg`
- `qs2_both_readouts_normalise`
- `qs2_readouts_diverge`
- `qs2_order_reversal`
- `g_half_nonneg`
- `g_half_two_sector_conserved`
- `g_half_sq_ne`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ReadoutPlurality` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ReadoutPlurality` for which the target invariant fails in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`, or by a receipt hash mismatch in `docs/wdp_readout_plurality_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-76`, `DER-62`
- **Downstream Children**: `DER-82`
