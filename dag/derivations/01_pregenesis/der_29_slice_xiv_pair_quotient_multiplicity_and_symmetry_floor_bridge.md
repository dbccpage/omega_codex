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
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-29: Endogenous Pair-Quotient Multiplicity Bridge (Bool × Bool → Fin 3) and S2Bool × S2Bool Symmetry-Floor Intertwiners

- **Statement** Constructs the 4-element pair carrier `Bool x Bool` with diagonal `S2Bool` action `diagSwap` and coordinate exchange `transposePair` (`diagSwap_involutive_and_free`, `transposePair_fixed_iff_diagonal`), and exhibits two surjective 3-class quotients `pairToFin3` and `pairToFin3Dual` onto `Fin 3` (`pairToFin3_surjective`, `pairToFin3_kernel_iff`) collapsing the diagonal or off-diagonal orbit to the fixed point `0` of `swap3` while intertwining `diagSwap` / `transposePair` with `swap3` and `offer12` (`pairToFin3_intertwines_swap3_and_offer12`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S2_symmetric_closure` (`OWE-01`, `OWE-03`), extending `DER-02` and `DER-03`. Holds over `Bool x Bool` and quotient `Fin 3` with `S2Bool x S2Bool` actions.

- **Discharges / Extends** Realizes `Fin 3` symmetry-floor intertwiners cleanly inside `Bool x Bool` quotients without ad hoc 3-element axioms, narrowing `OWE-06` to non-quotient single-copy extension beyond 2 elements.

- **Counterexamples / Excluded Scope** Because `pairToFin3` quotients a product `Bool x Bool` (`|Bool x Bool| = 4 -> 3`), it does not discharge single-copy carrier growth beyond 2 without product formation (`OWE-06`), and collapses either the diagonal or off-diagonal orbit into `0`.

- **Lean / Rust / Receipt Pointers** [TorsorAndOperations Lean](../../../fm/lean/AnomalonCosmos/loose_files/TorsorAndOperations.lean) · [Lean receipt](evidence/lean_receipts/torsor_and_operations_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: Under `pairToFin3`, diagonal pairs `(false, false)` and `(true, true)` map to the single `swap3`-fixed point `0` (`pairToFin3_kernel_iff`), erasing diagonal multiplicity without a dual quotient or unquotiented `Bool x Bool` carrier.

obstructs: Quotienting `Bool x Bool` to `Fin 3` recovers the `swap3` intertwiner only by identifying two states in the fixed orbit, leaving non-quotient 3-point extension open (`OWE-06`).

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-29` (`SLICE-XIV-PAIR-QUOTIENT-MULTIPLICITY-AND-SYMMETRY-FLOOR-BRIDGE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Constructs the 4-element pair space Bool x Bool with diagonal S2Bool action diagSwap and coordinate exchange transposePair (diagSwap_involutive_and_free, transposePair_fixed_iff_diagonal) and exhibits two canonical surjective 3-class quotients pairToFin3 and pairToFin3Dual onto Fin 3 (pairToFin3_surjective, pairToFin3_kernel_iff) that collapse the diagonal or off-diagonal orbit to the fixed point 0 of swap3 and intertwine diagSwap / transposePair with swap3 and offer12 (pairToFin3_intertwines_swap3_and_offer12, pairToFin3Dual_intertwines_swap3), narrowing OWE-06 to non-quotient single-copy carrier extension beyond 2 elements without product formation.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S2_symmetric_closure`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `TorsorAndOperations`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `TorsorAndOperations` (`fm/lean/TorsorAndOperations.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `TorsorAndOperations` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `TorsorAndOperations`
- **Source File**: `fm/lean/TorsorAndOperations.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json`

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
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `TorsorAndOperations` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json`.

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
