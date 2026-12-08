---
id: "DER-11"
code: "OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION"
title: "oq_06_rt_05_rt_10_choice_free_report_factorization"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "d8576d7c-5c6e-59b9-8449-63db85ce6dd7"
parents:
  - "OWE-01"
  - "DER-05"
children:
  - "DER-52"
ledger_rows:
  - "N18"
  - "N30"
  - "OQ-06"
  - "RT-05"
  - "RT-10"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "decode_implies_fiber_const"
  - "fiber_const_implies_decodeFin_exact"
  - "oq06_history_report_criterion_fin"
  - "rt10_decodeFin_order_and_default_invariant_on_image"
  - "rt10_decodeFin_off_image_eq_default"
  - "rt05_unaryCongruent_iff_fiberConstant_all"
  - "rt05_fiberConstant_fixed_D_not_unaryCongruent"
rust_oracle: "code/rust/src/wdp/sameness_and_refinement.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-11: Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)

- **Statement** For a question and a report on a supplied list, a total decoder agrees with the question on that list exactly when equal reports there give equal answers. Two correct decoders agree on every report attained on the list. On the whole carrier the corresponding quotient and realized image each support a unique factor for a question constant on report fibers.

- **Holds On (Terms)** The registered term is `S0_lean_core_host`. Supply a carrier, report and question. The finite-list construction takes decidable equality on reports and a fallback answer. Its input types may be infinite. A section over the entire report type supplies a representative for every report and a proof that it reports back to that value. The archived construction on the realized image selects a preimage using `Classical.choice`.

- **Discharges / Extends** The finite-list theorem reuses `RetentionAndRefusal.oq06_history_report_criterion_fin`. S1.2 adds the domain comparison, the correspondence with the frozen list declarations, and replay of the archived image proofs at their original signatures. The section gives the explicit decoder `f ∘ s`; its right-inverse law fixes the answer at every report. The typed parents are OWE-01 and DER-05.

- **Counterexamples / Excluded Scope** countermodel: Let the list be `[0]` and both report and question be identity on the natural numbers. One total decoder is identity. Another sends 5 to 6 and agrees with identity everywhere else. Both satisfy every list constraint. obstructs: Correctness on a list cannot establish equality of total decoders at unobserved values. A section for the whole report type needs a preimage even for reports outside the list. Actual witnessing and a rule for succession require further terms.

- **Lean / Rust / Receipt Pointers** [RetentionAndRefusal Lean](../../../fm/lean/AnomalonCosmos/loose_files/RetentionAndRefusal.lean) · [Lean receipt](../integration/evidence/lean_receipts/retention_and_refusal_verification.json) · [Rust sameness oracle](../../../code/rust/wdp/sameness_and_refinement.rs) · [Rust cochains/obstruction tests](../../../code/rust/tests/port/wdp/cochains_obstruction.rs) · Historical Eschaton references: `lean4/OmegaCodexEschaton/FactorDomains.lean`, `lean4/OmegaCodexEschaton/FactorDomainsCompat.lean`, `education/004_u1_genesis/primitives/omega_codex_eschaton/Factor_Domains.md`.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-11` (`OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Over any finite history list H : List Hist with DecidableEq V, state factors through report on H iff state is constant on report-fibers, realized constructively by first-match lookup decodeFin without Classical.choice (OQ-06); on the report image of H, decodeFin is invariant under list reordering/duplication and fallback default changes, while off-image queries return defaultS (RT-10); global UnaryCongruent S phi is equivalent to fiber constancy across all finite lists D : List alpha, whereas fiber constancy on a single fixed list D = [false] is strictly weaker (RT-05).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: The Lean finite-list theorem accepts arbitrary types in its declared universe. The executable examples use finite data.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`fm/lean/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/sameness_and_refinement.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`7` checked declaration(s)) and the executable checks in `code/python/src/wdp/sameness_and_refinement.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `RetentionAndRefusal`
- **Source File**: `fm/lean/RetentionAndRefusal.lean`
- **Verification Receipt**: `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`

### 2.2 Primary Declarations & Theorems
- `decode_implies_fiber_const`
- `fiber_const_implies_decodeFin_exact`
- `oq06_history_report_criterion_fin`
- `rt10_decodeFin_order_and_default_invariant_on_image`
- `rt10_decodeFin_off_image_eq_default`
- `rt05_unaryCongruent_iff_fiberConstant_all`
- `rt05_fiberConstant_fixed_D_not_unaryCongruent`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `RetentionAndRefusal` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/sameness_and_refinement.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `RetentionAndRefusal` for which the target invariant fails in `code/python/src/wdp/sameness_and_refinement.py`, or by a receipt hash mismatch in `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-05`
- **Downstream Children**: `DER-52`
