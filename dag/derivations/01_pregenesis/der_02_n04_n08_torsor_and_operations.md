---
id: "DER-02"
code: "N04-N08-TORSOR-AND-OPERATIONS"
title: "n04_n08_torsor_and_operations"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "e35f9127-cdd2-5614-b845-f26ff410d0e9"
parents:
  - "OWE-01"
  - "OWE-02"
  - "OWE-03"
  - "DER-01"
children:
  - "DER-03"
  - "DER-06"
  - "DER-09"
  - "DER-13"
  - "DER-16"
  - "DER-29"
  - "DER-45"
  - "DER-86"
ledger_rows:
  - "N04"
  - "N06"
  - "N07"
  - "N08"
  - "N13"
  - "N14"
  - "N15"
  - "N27"
lean_module: "TorsorAndOperations"
lean_theorems:
  - "offdiag_nonempty_iff"
  - "D2_initial_pointed"
  - "D2_preserve_iff_id"
  - "D2_automorphism_trivial"
  - "S2_automorphism_iff"
  - "c2Mul_assoc"
  - "c2Mul_id_left"
  - "c2Mul_id_right"
  - "c2Mul_self_inv"
  - "singleton_action_trivial"
  - "c2_collapse_homomorphism"
  - "c2_faithful_injective"
  - "c2Act_id"
  - "c2Act_mul"
  - "c2Act_faithful"
  - "c2Act_free"
  - "c2Act_transitive"
  - "c2Displacement_spec"
  - "c2Displacement_unique"
  - "c2Displacement_swap_invariant"
  - "c2Displacement_nonid_iff_S2"
  - "irred_empty_iff_ne"
  - "irred_antitone"
  - "merger_erases"
  - "indist_equivalence"
  - "s2_isApart"
  - "cotrans_not_forced_by_irrefl_symm"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-02: Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra

- **Statement** Among the 16 binary relations on `Bool`, 4 are irreflexive (`empty`, `D2`, `D2rev`, `S2Bool`). `D2` has trivial automorphism group while `S2Bool` has automorphism group `C2 = {id, flip}` acting freely and transitively as a `C2`-torsor. Idempotent closure (`merger_erases`) collapses off-diagonal difference. Irreflexivity and symmetry alone do not force cotransitivity on a 3-point carrier (`cotrans_not_forced_by_irrefl_symm`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S2_symmetric_closure`, and `S3_endomorphism_composition`, supplied by `OWE-01`, `OWE-02`, `OWE-03` together with `DER-01`. Carriers for the 16-relation census are `Bool`, and the cotransitivity counterexample uses a declared 3-point carrier.

- **Discharges / Extends** Establishes the 4-way irreflexive split (`D2_automorphism_trivial`, `S2_automorphism_iff`), free and transitive `C2` displacement (`c2Act_free`, `c2Act_transitive`, `c2Displacement_spec`), and incompatibility of diagonal merger with an off-diagonal witness. Extends `DER-01` to operational swap/closure algebra and feeds `DER-03`, `DER-06`, `DER-09`, `DER-13`, `DER-16`, `DER-29`, `DER-86`.

- **Counterexamples / Excluded Scope** `D2` breaks swap symmetry and therefore fails `S2Bool` automorphisms; `merger_erases` collapses any pair merged into the diagonal; and on a 3-point carrier with two indistinguishable pairs `0 ~ 1` and `1 ~ 2` (equivalently `0 ≠ 2` without edge `(0,1)` or `(1,2)`), irreflexivity and symmetry hold without cotransitivity (`cotrans_not_forced_by_irrefl_symm`). Notice `D2_initial_pointed` in `TorsorAndOperations` requires `R x x = false` and existence only, differing from general pointed initiality in `DER-102`.

- **Lean / Rust / Receipt Pointers** [TorsorAndOperations Lean](../../../fm/lean/AnomalonCosmos/loose_files/TorsorAndOperations.lean) · [Lean receipt](evidence/lean_receipts/torsor_and_operations_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: On a 3-point carrier, an irreflexive symmetric relation linking `(0, 2)` without `(0, 1)` or `(1, 2)` satisfies irreflexivity and symmetry while failing cotransitivity (`cotrans_not_forced_by_irrefl_symm`), matching the non-transitive tolerance `0 ~ 1`, `1 ~ 2`, `0 ≁ 2`.

obstructs: Irreflexivity and symmetry of an apartness/tolerance relation on three or more points cannot yield cotransitivity or quotient transitivity without an explicit cotransitivity/transitivity term.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-02` (`N04-N08-TORSOR-AND-OPERATIONS`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Among the 16 binary relations on Bool, 4 are irreflexive (empty, D2, D2rev, S2Bool); D2 has trivial automorphism group while S2Bool has automorphism group C2 = {id, flip} acting freely and transitively as a C2-torsor; idempotent closure and diagonal merger collapse difference.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S2_symmetric_closure`, `S3_endomorphism_composition`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `TorsorAndOperations`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `TorsorAndOperations` (`fm/lean/TorsorAndOperations.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `TorsorAndOperations` (`27` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- `offdiag_nonempty_iff`
- `D2_initial_pointed`
- `D2_preserve_iff_id`
- `D2_automorphism_trivial`
- `S2_automorphism_iff`
- `c2Mul_assoc`
- `c2Mul_id_left`
- `c2Mul_id_right`
- `c2Mul_self_inv`
- `singleton_action_trivial`
- `c2_collapse_homomorphism`
- `c2_faithful_injective`
- `c2Act_id`
- `c2Act_mul`
- `c2Act_faithful`
- `c2Act_free`
- `c2Act_transitive`
- `c2Displacement_spec`
- `c2Displacement_unique`
- `c2Displacement_swap_invariant`
- `c2Displacement_nonid_iff_S2`
- `irred_empty_iff_ne`
- `irred_antitone`
- `merger_erases`
- `indist_equivalence`
- `s2_isApart`
- `cotrans_not_forced_by_irrefl_symm`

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
- **Upstream Parents**: `OWE-01`, `OWE-02`, `OWE-03`, `DER-01`
- **Downstream Children**: `DER-03`, `DER-06`, `DER-09`, `DER-13`, `DER-16`, `DER-29`, `DER-45`, `DER-86`
