---
id: "DER-03"
code: "OQ-01-RT-03-N16-CARRIER-BOUNDS-AND-SYMMETRY-FLOOR"
title: "oq_01_rt_03_n16_carrier_bounds_and_symmetry_floor"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "83f83fe2-615f-5b9c-8a5c-cf0e7179488b"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-02"
children:
  - "OWE-08"
  - "DER-21"
  - "DER-26"
  - "DER-29"
ledger_rows:
  - "N06"
  - "N07"
  - "N16"
  - "OQ-01"
  - "RT-03"
lean_module: "TorsorAndOperations"
lean_theorems:
  - "subsingleton_image_no_irrefl_witness"
  - "indexed_admission_requires_index_ne"
  - "list_expansion_requires_length_two"
  - "second_token_required"
  - "equivariant_witness_is_S2Bool"
  - "no_swap_fixed_offdiag_pair"
  - "equivariant_fixed_point_preserved"
  - "equivariant_family_invariant"
  - "swap3_deterministic_vs_multi_offer"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-03: Root-to-Two-Point Carrier Bounds, List-Length Radix Bound, and Symmetry Floor (OQ-01 / RT-03 / N16)

- **Statement** A subsingleton carrier admits no irreflexive difference witness (`subsingleton_image_no_irrefl_witness`), and indexed expansion requires a distinct second index (`indexed_admission_requires_index_ne`, `list_expansion_requires_length_two`). For any swap-equivariant binary relation on `Bool` with an off-diagonal pair, the witness must be symmetric `S2Bool` with no swap-fixed point (`equivariant_witness_is_S2Bool`, `no_swap_fixed_offdiag_pair`). Under the declared 3-token swap (`swap3_deterministic_vs_multi_offer`), deterministic readout collapses the multi-offer distinction (`OQ-01` / `RT-03`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `M1_carrier_multiplicity` (`OWE-01`, `OWE-04`), extending `DER-02`. For the radix bound, the task is representing two distinct states, the comparison class is indexed or list carriers over a singleton vs multi-element index set, and the cost measure is carrier/list cardinality (`>= 2`). Equivariance holds over declared `Bool` swap maps.

- **Discharges / Extends** Formalizes why the 1-point root (`N16`) cannot carry an irreflexive distinction and why `C2` symmetry forces `S2Bool` unless a symmetry-breaking orientation is supplied (`DER-02`). Feeds `OWE-08`, `DER-21`, `DER-26`, `DER-29`.

- **Counterexamples / Excluded Scope** On a singleton carrier (`Unit`), every binary relation coincides on the sole point and admits no irreflexive pair. Symmetry-breaking requires external pointing or an explicit orientation choice (`DER-331`, `DER-102`), not a swap-equivariant operation on `Bool`.

- **Lean / Rust / Receipt Pointers** [TorsorAndOperations Lean](../../../fm/lean/AnomalonCosmos/loose_files/TorsorAndOperations.lean) · [Lean receipt](evidence/lean_receipts/torsor_and_operations_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: Any subsingleton carrier maps all indexed entries to the same point, yielding `R x x` on every pair; any deterministic single-choice readout on the 3-token swap orbit merges swapped offers.

obstructs: Single-element carriers and strictly swap-equivariant deterministic readouts cannot establish an irreflexive asymmetry without expanding the carrier to cardinality at least 2 and supplying an asymmetric term.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-03` (`OQ-01-RT-03-N16-CARRIER-BOUNDS-AND-SYMMETRY-FLOOR`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
No subsingleton image admits an irreflexive witness; indexed pair admission requires distinct indices i != j; any list-expansion step [t] ++ next with [t].length = 1 requires next != [] to reach length >= 2 (OQ-01 / RT-03); under swap-equivariance on Bool, any non-empty irreflexive relation equals S2Bool, no single off-diagonal pair is swap-fixed, and on Fin 3 deterministic equivariant choice collapses to the fixed point 0 whereas invariant multi-element offers retain the 2-orbit {1, 2} (N16).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `TorsorAndOperations`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `TorsorAndOperations` (`fm/lean/TorsorAndOperations.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `TorsorAndOperations` (`9` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- `subsingleton_image_no_irrefl_witness`
- `indexed_admission_requires_index_ne`
- `list_expansion_requires_length_two`
- `second_token_required`
- `equivariant_witness_is_S2Bool`
- `no_swap_fixed_offdiag_pair`
- `equivariant_fixed_point_preserved`
- `equivariant_family_invariant`
- `swap3_deterministic_vs_multi_offer`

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
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-02`
- **Downstream Children**: `OWE-08`, `DER-21`, `DER-26`, `DER-29`
