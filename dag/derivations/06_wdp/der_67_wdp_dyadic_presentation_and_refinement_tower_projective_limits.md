---
id: "DER-67"
code: "WDP-DYADIC-PRESENTATION-AND-REFINEMENT-TOWER-PROJECTIVE-LIMITS"
title: "wdp_dyadic_presentation_and_refinement_tower_projective_limits"
stage: "06_wdp"
status: "DERIVED"
uuid: "5aac8ab3-53d2-5263-8a76-dcb2bff2fe5b"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-56"
  - "DER-58"
children:
  - "OWE-10"
  - "IMG-01"
ledger_rows:
  - "N23"
  - "N25"
  - "N26"
  - "OQ-05"
lean_module: "WitnessedDifference.DyadicPresentation"
lean_theorems:
  - "order_positive"
  - "inclusion_bound"
  - "inclusion_injective"
  - "inclusion_addition"
  - "pairing_inclusion"
  - "pairing_restriction"
  - "restriction_bound"
  - "restriction_composition"
  - "lower_extension_restricts"
  - "upper_extension_restricts"
  - "extensions_in_carrier"
  - "extensions_distinct"
  - "restriction_fiber"
  - "tower_pairing"
  - "no_unique_adjacent_extension"
rust_oracle: "code/rust/src/wdp_standalone_calculi/calculi.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-67: Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-67` (`WDP-DYADIC-PRESENTATION-AND-REFINEMENT-TOWER-PROJECTIVE-LIMITS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.DyadicPresentation (15 theorems, zero sorry, zero Classical.choice): dyadic cell orders with inclusion and restriction maps and their composition and pairing compatibility, and the binary restriction fibre: for a < N and b < 2N, b mod N = a iff b = a or b = a + N (restriction_fiber), the two extensions a and a + N being distinct and both restricting to a (lower_extension_restricts, upper_extension_restricts, extensions_distinct), with no unique adjacent extension (no_unique_adjacent_extension); projective restriction compatibility relates to OWE-10. Not established here: the fibre {2a, 2a + 1} of the interleaved binary convention, or a reindexing between the two conventions.

Correction, 2026-11-17 (external review): an earlier version named the fibre 2k, 2k+1; restriction_fiber gives a, a + N.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.DyadicPresentation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.DyadicPresentation` (`fm/lean/WitnessedDifference/DyadicPresentation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/dyadic_presentation.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.DyadicPresentation` (`15` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/dyadic_presentation.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.DyadicPresentation`
- **Source File**: `fm/lean/WitnessedDifference/DyadicPresentation.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_dyadic_presentation_verification.json`

### 2.2 Primary Declarations & Theorems
- `order_positive`
- `inclusion_bound`
- `inclusion_injective`
- `inclusion_addition`
- `pairing_inclusion`
- `pairing_restriction`
- `restriction_bound`
- `restriction_composition`
- `lower_extension_restricts`
- `upper_extension_restricts`
- `extensions_in_carrier`
- `extensions_distinct`
- `restriction_fiber`
- `tower_pairing`
- `no_unique_adjacent_extension`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.DyadicPresentation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/dyadic_presentation.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.DyadicPresentation` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/dyadic_presentation.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_dyadic_presentation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-56`, `DER-58`
- **Downstream Children**: `OWE-10`, `IMG-01`
