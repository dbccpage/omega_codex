---
id: "DER-52"
code: "WDP-LOCAL-COMPATIBILITY-AND-OVERLAP-FRUSTRATION"
title: "wdp_local_compatibility_and_overlap_frustration"
stage: "06_wdp"
status: "DERIVED"
uuid: "b9d91102-76c0-5183-b808-71a30bd01b9a"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-11"
  - "DER-15"
  - "DER-43"
  - "DER-51"
children:
  - "DER-73"
ledger_rows:
  - "N17"
  - "N18"
  - "N28"
  - "N30"
  - "OQ-06"
  - "RT-08"
  - "RT-10"
lean_module: "WitnessedDifference.LocalCompatibility"
lean_theorems:
  - "decoder_iff"
  - "quotient_decoder_iff"
  - "concrete_binary_decoder"
  - "blind_observer_collision"
  - "abs_le_iff"
  - "abs_triangle"
  - "local_readout_bound"
  - "conditioning_bound"
  - "common_report_error"
  - "triangle_circulation_invariant"
  - "corrected_triangle_gradient"
  - "actual_exchange_product"
  - "six_negative_hops_do_not_exchange"
  - "local_section_compatibility_necessary"
  - "three_window_frustrated_parity_obstruction"
rust_oracle: "code/rust/src/spine/information/local_observation.rs"
test_tiers:
  unit: "code/rust/tests/spine/information.rs"
  integration: "code/rust/src/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs"
  e2e: "code/rust/tests/spine/information.rs"
  mutation: "code/rust/tests/spine/information.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-52: Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration

- **Statement** Under the stated section and symmetry/transitivity hypotheses, a decoder recovers the repair class exactly when equal observations imply equivalent inputs. Any global section gives agreeing restrictions. On a Boolean triangle, each local parity condition can hold while the three conditions have no common assignment.
- **Holds On (Terms)** `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, and `M1_carrier_multiplicity`.
- **Discharges / Extends** DER-11, DER-15, DER-43, and DER-51 feed this derivation. DER-73 uses it, and DER-117 extends it.
- **Counterexamples / Excluded Scope** countermodel: In the three-window Boolean fixture, every pair admits an assignment and the triple admits none. obstructs: Pairwise satisfiability alone cannot supply a global assignment.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/AnomalonCosmos/loose_files/LocalCompatibility.lean) · [Rust fixture](../../../code/rust/math/information_theory/information/local_observation.rs) · [WDP presheaf solver](../../../code/rust/wdp/presheaf.rs) · [Lean receipt](evidence/lean_receipts/wdp_local_compatibility_verification.json) · [Cochain discipline & failed routes](cochain_discipline_and_failed_routes.md)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, finite Rust verification, and falsification boundaries for node `DER-52` (`WDP-LOCAL-COMPATIBILITY-AND-OVERLAP-FRUSTRATION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/LocalCompatibility.lean, constructs the Classical.choice-free Lean-core port of local observation completion and multi-window overlap compatibility: establishes constructive section-backed and quotient-level decoding criteria for observation maps obs : E -> R modulo a repair equivalence equiv (decoder_iff, quotient_decoder_iff), concrete 3-bit XOR repair-class recovery vs. blind-observer collision (concrete_binary_decoder, blind_observer_collision), cleared-denominator integer locality, conditioning, and two-state common-report separation bounds (abs_le_iff, abs_triangle, local_readout_bound, conditioning_bound, common_report_error), discrete triangle circulation and exchange-sign identities (triangle_circulation_invariant, corrected_triangle_gradient, actual_exchange_product, six_negative_hops_do_not_exchange), and the necessary agreement of any two restrictions of a supplied global section on their overlap (local_section_compatibility_necessary). The Boolean triangle theorem states that each window is satisfiable and the three constraints have no common assignment (three_window_frustrated_parity_obstruction). The Rust three_window_frustration fixture also checks joint satisfiability for each pair of windows. The all-length cycle, arc-cover, and noncontextual-fraction claims in L035-B11 are separate from this finite triangle result.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.LocalCompatibility`.

### 1.4 Governing Obligation
Separately record the restriction lemma, the Boolean triangle theorem and the Rust pair checks. The restriction lemma takes sections obtained from one global assignment. The triangle theorem takes the three explicit Boolean predicates.

### 1.5 Claim Hygiene Scope
The overlap concerns the single three-window Boolean example shared with [L035-B11](../../../atlas/papers/002_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/claim_ledger.md#foc-035-claim-ledger). DER-52 covers this example. The all-length section criterion, arc-cover conclusions and noncontextual fraction in the archived row lie outside this result.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.LocalCompatibility`
- **Source File**: `fm/lean/LocalCompatibility.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_local_compatibility_verification.json`

### 2.2 Primary Declarations & Theorems
- `decoder_iff`
- `quotient_decoder_iff`
- `concrete_binary_decoder`
- `blind_observer_collision`
- `abs_le_iff`
- `abs_triangle`
- `local_readout_bound`
- `conditioning_bound`
- `common_report_error`
- `triangle_circulation_invariant`
- `corrected_triangle_gradient`
- `actual_exchange_product`
- `six_negative_hops_do_not_exchange`
- `local_section_compatibility_necessary`
- `three_window_frustrated_parity_obstruction`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.LocalCompatibility` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
The [local observation mirror](../../../code/rust/math/information_theory/information/local_observation.rs) evaluates the three Boolean predicates.

### 3.2 Algorithmic Complexity
The triangle fixture enumerates all eight assignments to three Boolean vertices. It checks each individual window, each pair and the full triple.

### 3.3 Exact Arithmetic & Refusal Semantics
The triangle uses Boolean equality and inequality. The remaining module also tests integer readout bounds and circulation.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A Boolean assignment satisfying the two equalities and the closing inequality would refute the triangle obstruction.

### 4.2 Concrete Negative Controls & Countermodels
Removing any one window gives a satisfiable pair in the Rust fixture. Requiring all three leaves no satisfying assignment.

### 4.3 Test Suite Integration
[The spine information target](../../../code/rust/tests/spine/information.rs) runs `three_window_frustration`. [The earlier-layers suite](../../../code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs) also checks the three-window case in `test_constructive_decoder_bounds_circulation_and_frustrated_cycle`.

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-11`, `DER-15`, `DER-43`, `DER-51`
- **Downstream Children**: `DER-73`
