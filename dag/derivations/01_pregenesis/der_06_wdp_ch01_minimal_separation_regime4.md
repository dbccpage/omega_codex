---
id: "DER-06"
code: "WDP-CH01-MINIMAL-SEPARATION-REGIME4"
title: "wdp_ch01_minimal_separation_regime4"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "5afcf06b-db10-5e3c-9963-6f48222c3abb"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-05"
  - "DER-02"
children:
  - "DER-07"
  - "DER-08"
  - "DER-17"
  - "DER-18"
  - "OWE-07"
  - "DER-23"
  - "DER-24"
  - "DER-26"
  - "OWE-13"
  - "DER-33"
  - "DER-34"
  - "DER-37"
  - "DER-40"
  - "DER-46"
  - "TFQ-0537"
ledger_rows:
  - "N12"
  - "N17"
  - "N24"
lean_module: "MinimalSeparation"
lean_theorems:
  - "separable4_not_collapsed4"
  - "separableWithRules_implies_separable4"
  - "ctxKernel4_zeroRel_iff"
  - "collapsed4_iff_all_ctxKernel4_zero"
  - "collapsed4_equivalence"
  - "collapsed4_of_no_insts"
  - "no_insts_no_separation4"
  - "applyDelta4_pair"
  - "collapsed4_fresh_datum_imp"
  - "getD_append_left4"
  - "collapsed4_fresh_form_iff"
  - "separable4_perm_invariant"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-06: Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge

- **Statement** Separability in the 6-tuple WDP regime is independent of rule lists and mention tags, reducing cleanly to the 4-tuple `Regime4 = (items, forms, insts, eval)` (`separableWithRules_implies_separable4`, `separable4_not_collapsed4`). Collapsedness coincides with the joint `ZeroEquivalence.Kernel` across all instantiated forms (`ctxKernel4_zeroRel_iff`, `collapsed4_iff_all_ctxKernel4_zero`). Delta-extensions preserve prior separability and are invariant under item/form bijections (`separable4_perm_invariant`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `M2_indexed_context_family` (`OWE-01`, `OWE-04`), extending `DER-02` and `DER-05`. Holds on finite `Regime4` structures with declared `forms`, `insts`, and `eval`.

- **Discharges / Extends** Establishes faithful reduction from 6-tuple regimes to `Regime4` and bridges directly to `DER-05` zero-equivalence kernels. Feeds `DER-07`, `DER-08`, `DER-17`, `DER-18`, `DER-23`, `DER-24`, `DER-26`.

- **Counterexamples / Excluded Scope** When `insts` is empty (`no_insts_no_separation4`), `Regime4` stays completely collapsed (`collapsed4_of_no_insts`) regardless of how many fresh forms or inert rule mentions are supplied. Results on `Regime4` do not carry over automatically to unanchored `C^0` encodings (`test_question_preserving_encoding.rs`) or free unary weights (`DER-07`).

- **Lean / Rust / Receipt Pointers** [MinimalSeparation Lean](../../../fm/lean/AnomalonCosmos/MinimalSeparation.lean) · [Lean receipt](evidence/lean_receipts/minimal_separation_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: A `Regime4` configuration with inert forms and `insts = []` (`no_insts`) has zero `ctxKernel4` difference on every pair (`collapsed4_of_no_insts`).

obstructs: Rule tags and uninstantiated forms alone cannot separate any pair of states in `Regime4`.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-06` (`WDP-CH01-MINIMAL-SEPARATION-REGIME4`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Separability in the 6-tuple WDP regime is independent of rule lists and mention tags, reducing faithfully to the 4-tuple Regime4 = (items, forms, insts, eval); collapsed4 coincides with the joint ZeroEquivalence.Kernel over all instantiated forms; Delta-extensions preserve prior separability and are invariant under item/form bijections.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MinimalSeparation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MinimalSeparation` (`fm/lean/Studies/MinimalSeparation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MinimalSeparation` (`12` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `MinimalSeparation`
- **Source File**: `fm/lean/Studies/MinimalSeparation.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`

### 2.2 Primary Declarations & Theorems
- `separable4_not_collapsed4`
- `separableWithRules_implies_separable4`
- `ctxKernel4_zeroRel_iff`
- `collapsed4_iff_all_ctxKernel4_zero`
- `collapsed4_equivalence`
- `collapsed4_of_no_insts`
- `no_insts_no_separation4`
- `applyDelta4_pair`
- `collapsed4_fresh_datum_imp`
- `getD_append_left4`
- `collapsed4_fresh_form_iff`
- `separable4_perm_invariant`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `MinimalSeparation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `MinimalSeparation` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-05`, `DER-02`
- **Downstream Children**: `DER-07`, `DER-08`, `DER-17`, `DER-18`, `OWE-07`, `DER-23`, `DER-24`, `DER-26`, `OWE-13`, `DER-33`, `DER-34`, `DER-37`, `DER-40`, `DER-46`, `TFQ-0537`
