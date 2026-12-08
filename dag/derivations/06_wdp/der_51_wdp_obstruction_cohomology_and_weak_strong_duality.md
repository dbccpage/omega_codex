---
id: "DER-51"
code: "WDP-OBSTRUCTION-COHOMOLOGY-AND-WEAK-STRONG-DUALITY"
title: "wdp_obstruction_cohomology_and_weak_strong_duality"
stage: "06_wdp"
status: "DERIVED"
uuid: "9f4ead3c-5172-5bb0-8f84-bace4f364bb5"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-30"
  - "DER-38"
  - "DER-48"
  - "DER-50"
children:
  - "DER-52"
  - "DER-53"
  - "DER-54"
  - "DER-55"
  - "DER-60"
  - "DER-83"
  - "DER-85"
  - "DER-82"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "OQ-02"
lean_module: "WitnessedDifference.Obstruction"
lean_theorems:
  - "mk_repair"
  - "kappa_well_defined"
  - "kappa_mk"
  - "kappa_exact_sequence"
  - "closure_ratio_le_opnorm"
  - "closure_ratio_nonneg"
  - "closure_charge_le_opnorm_mul_phi"
  - "closure_ratio_bound_of_infimum"
  - "closure_ratio_signature"
  - "sumOver_add"
  - "sumOver_le"
  - "mul_le_weight_mul_qabs"
  - "dual_certificate_lower_bound"
  - "matching_certificate_is_optimal"
  - "tri_d1_d0"
  - "tri_dual_annihilates"
  - "tri_dual_bounded"
  - "tri_dual_pairing"
  - "tri_residual_lower_bound"
  - "tri_residual_at_witness"
  - "tri_closure_charge"
  - "tri_dual_linf"
  - "tri_closure_ratio"
  - "tri_d1_row"
  - "tri_d1_row_bounded"
  - "tri_d1_opbound"
  - "tri_d1_opnorm_least"
  - "filled_triangle_signature"
  - "observer_passivity_of_infimum"
  - "induced_observer_norm_largest_passive"
  - "observer_exact_class_stays_exact"
rust_oracle: "code/rust/src/wdp/chapters/ch04_cochains_quotients.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-51: Witnessed-Difference Repair Quotient Q^1 = C^1 / im(d0), First Cohomology H^1 = ker(kappa), Exact Sequence 0 -> H^1 -> Q^1 -> im(d1) -> 0, Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm

- **Statement** Under `d1 o d0 = 0`, `d1` descends from `C^1` to `kappa : Q^1 = C^1 / im(d0) -> C^2`, yielding the exact sequence `0 -> H^1 -> Q^1 -> im(d1) -> 0` where `H^1 = ker(kappa)`. Weak `L^1`–`L^infinity` duality gives `<z, phi - d0 u> <= ||z||_infty ||phi - d0 u||_1` for every dual circulation `z` (`d0^T z = 0`), with matching primal-dual certificates attaining `Phi_1` (`dual_certificate_lower_bound`, `matching_certificate_is_optimal`) and closure-ratio bound `||d1||_{1->1} = 1` on the filled triangle (`tri_d1_opnorm_least`).
- **Holds On (Terms)** `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, finite discrete complexes satisfying `d1 o d0 = 0`, and exact rational/integer arithmetic in `WitnessedDifference.Obstruction`.
- **Discharges / Extends** Fed by `DER-13`, `DER-30`, `DER-38`, `DER-48`, `DER-50`; feeds `DER-52`, `DER-53`, `DER-54`, `DER-55`, `DER-60`, `DER-82`, `DER-83`, `DER-85`, and [`cochain_discipline_and_failed_routes.md`](cochain_discipline_and_failed_routes.md).
- **Counterexamples / Excluded Scope** Does not discharge `OWE-05`–`OWE-16` or extend to continuum field theories or curved complexes (`K = d1 * d0 != 0`) without additional terms.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/WitnessedDifference/Obstruction.lean) · [Rust chapter oracle](../../../code/rust/wdp/chapters/ch04_cochains_quotients.rs) · [Rust exact LP & complex](../../../code/rust/wdp/obstruction.rs) · [Lean receipt](evidence/lean_receipts/wdp_obstruction_verification.json) · [LGGR C15–C18 recovery](lggr_cochain_recovery/README.md) · [Cochain discipline & failed routes](cochain_discipline_and_failed_routes.md)

countermodel: On the unfilled triangle (`dim C^2 = 0`), `c = (1, 1, 1)` has zero closure charge `Gamma_2 = 0` while `Phi_1 = 3`, and on the 4-vertex hole `(0,0,0,1,0)` with only face `(0,1,2)` filled, `Gamma_2 = 0` coexists with an obstructed `(0,2,3)` loop; meanwhile on the filled triangle `z = (1,1,1)` certifies `Phi_1 = 1` for `(1,1,1)` and `Phi_1 = 2` for `(1,1,0)` (distinct inputs).

obstructs: Conflating `Gamma_2 = 0` (closure) with `Phi_1 = 0` (exactness in `im(d0)`), omitting `d1 * d0 = 0` on flat quotients, or identifying different input cochains (`(1,1,1)` vs `(1,1,0)`) without checking the certificate inequalities.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-51` (`WDP-OBSTRUCTION-COHOMOLOGY-AND-WEAK-STRONG-DUALITY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/Obstruction.lean, constructs the Classical.choice-free Lean-core port of the WDP cohomological obstruction calculus: defines the repair equivalence relation Repair d0 and the repair quotient Q1 d0 = Quot (Repair d0), that is C^1 / im(d0) (mk_repair), shows that the closure map d1 descends to kappa : Q1 -> C2 under d1 o d0 = 0 (kappa_well_defined, kappa_mk), defines the first cohomology H1 as the subtype of Q1 on which kappa vanishes, and establishes via Quot.ind the exactness of 0 -> H1 -> Q1 -> im(d1) -> 0: the inclusion of H1 into Q1 is injective, its image is ker(kappa), a class has zero closure charge exactly when every representative is closed, and kappa maps onto im(d1) (kappa_exact_sequence), establishes cleared-denominator closure-ratio bounds, weak L1-Linfinity duality <z, phi - d0 u> <= ||z||_infty ||phi - d0 u||_1, and strong duality optimality of matching dual certificates (closure_ratio_le_opnorm, closure_ratio_nonneg, closure_charge_le_opnorm_mul_phi, closure_ratio_bound_of_infimum, closure_ratio_signature, sumOver_nil, sumOver_cons, sumOver_add, sumOver_le, mul_le_weight_mul_qabs, dual_certificate_lower_bound, matching_certificate_is_optimal), verifies the filled-triangle exactness, optimal dual witness z = (1, 1, 1), minimum gauge residual Phi_1 = 1, operator norm ||d1||_{1->1} = 1, and induced passive observer norm (tri_d1_d0, tri_dual_annihilates, tri_dual_bounded, tri_dual_pairing, tri_residual_lower_bound, tri_residual_at_witness, tri_closure_charge, tri_dual_linf, tri_closure_ratio, tri_d1_row, tri_d1_row_bounded, tri_d1_opbound, tri_d1_opnorm_least, filled_triangle_signature, observer_passivity_of_infimum, induced_observer_norm_largest_passive, observer_exact_class_stays_exact).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.Obstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.Obstruction` (`fm/lean/Math/WitnessedDifference/Obstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch04_cochains_quotients.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.Obstruction` (`31` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch04_cochains_quotients.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Obstruction`
- **Source File**: `fm/lean/Math/WitnessedDifference/Obstruction.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `mk_repair`
- `kappa_well_defined`
- `kappa_mk`
- `kappa_exact_sequence`
- `closure_ratio_le_opnorm`
- `closure_ratio_nonneg`
- `closure_charge_le_opnorm_mul_phi`
- `closure_ratio_bound_of_infimum`
- `closure_ratio_signature`
- `sumOver_add`
- `sumOver_le`
- `mul_le_weight_mul_qabs`
- `dual_certificate_lower_bound`
- `matching_certificate_is_optimal`
- `tri_d1_d0`
- `tri_dual_annihilates`
- `tri_dual_bounded`
- `tri_dual_pairing`
- `tri_residual_lower_bound`
- `tri_residual_at_witness`
- `tri_closure_charge`
- `tri_dual_linf`
- `tri_closure_ratio`
- `tri_d1_row`
- `tri_d1_row_bounded`
- `tri_d1_opbound`
- `tri_d1_opnorm_least`
- `filled_triangle_signature`
- `observer_passivity_of_infimum`
- `induced_observer_norm_largest_passive`
- `observer_exact_class_stays_exact`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.Obstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch04_cochains_quotients.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.Obstruction` for which the target invariant fails in `code/python/src/wdp/chapters/ch04_cochains_quotients.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_01_to_05_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-30`, `DER-38`, `DER-48`, `DER-50`
- **Downstream Children**: `DER-52`, `DER-53`, `DER-54`, `DER-55`, `DER-60`, `DER-83`, `DER-85`, `DER-82`

## LGGR C15-C18 correspondence (2026-11-15)

The [scoped recovery](lggr_cochain_recovery/README.md) applies the existing certificate and nilpotence theorems to the exact LGGR fixtures. The canonical `(1,1,0)` example has minimum two; the source `(1,1,1)` example has minimum one with dual `(1,1,-1)`. See the [claim map](lggr_cochain_recovery/recovery.json) and [native execution evidence](lggr_cochain_recovery/execution/summary.json). Historical receipts above are retained; no new canonical node or solver is introduced.
