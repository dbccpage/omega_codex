---
id: "DER-01"
code: "N03-N09-PRIMITIVE-DIFFERENCE"
title: "n03_n09_primitive_difference"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "97440996-4c68-53fc-bf68-fb6fd0864fcf"
parents:
  - "OWE-01"
  - "OWE-02"
children:
  - "DER-02"
  - "DER-04"
  - "DER-36"
  - "DER-45"
  - "DER-83"
  - "DER-86"
ledger_rows:
  - "N03"
  - "N04"
  - "N05"
  - "N06"
  - "N08"
lean_module: "PrimitiveDifference"
lean_theorems:
  - "irrefl_witness_ne"
  - "irrefl_iff_soundness"
  - "universal_soundness_iff_entails_irrefl"
  - "local_pair_does_not_force_irrefl"
  - "S2_legacy_reading"
  - "S2_irrefl"
  - "counterpart_involution"
  - "counterpart_ne"
  - "counterpart_characterization"
  - "counterpart_unique"
  - "swap_preserves_relation"
  - "counterpart_equivariant"
  - "no_swap_fixed_participant"
  - "no_invariant_unary_separator"
  - "difference_correct"
  - "binary_difference_swap_invariant"
  - "binary_difference_nonconstant"
  - "nontrivial_output_action"
  - "identified_witness_violates_irrefl"
  - "reject_iff_identifies"
  - "reject_invariant_under_input_swap"
  - "reject_invariant_under_output_swap"
  - "registered_refusal_correct"
  - "registered_refusal_on_collapse"
  - "registered_acceptance_on_identity"
  - "static_relation_does_not_force_refusal"
rust_oracle: "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
test_tiers:
  receipt: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-01: Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution

- **Statement** For a relation on a supplied type, irreflexivity is equivalent to every related pair having unequal ends. In the off-diagonal Boolean relation each position has a unique counterpart.
- **Holds On (Terms)** `S0_lean_core_host` and `S1_off_diagonal_pair_witness`. The global characterization quantifies over every related pair. For the local conclusion `a ≠ b` from `r a b`, a single refusal `¬ r a a` suffices. In the Boolean construction the carrier and off-diagonal relation are given. The partition comparison also uses symmetry and cotransitivity.
- **Discharges / Extends** `OWE-01` and `OWE-02` supply terms. `irrefl_iff_soundness` proves both directions of the global result. `counterpart_unique` and `counterpart_involution` certify the Boolean structure. A separate S2.1 theorem compares one-way and reciprocal Boolean arrows under every supplied labeling map.
- **Counterexamples / Excluded Scope** A one-point self-loop shows why a term of the bare relation cannot certify distinct ends. A related off-diagonal pair can coexist with a loop at its other endpoint. An empty relation is compatible with unequal labels. A relation term alone supplies no physical registration or record of a response on this occasion.
- **Lean / Rust / Receipt Pointers** [Primary Lean](../../../lean4/PrimitiveDifference.lean) · [Primary receipt](lean_receipts/primitive_difference_verification.json) · [Rust receipt verifier](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [S2.1 Lean](../../../lean4/OmegaCodexEschaton/PrimitiveWitness.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/PrimitiveWitnessCompat.lean) · [Three-card lesson and separate S2.1 receipts](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Primitive_Witness.md)

countermodel: With precisely A → B and B → A, the complement relates A to C and C to B while failing to relate A to B.

obstructs: Irreflexivity and symmetry alone cannot identify a given difference relation with the complement of an equivalence.

## The third point

With exactly A → B and B → A, C is isolated. The complement relates A to C
and C to B while leaving A and B unrelated. Thus irreflexivity and symmetry
alone fail to make the complement an equivalence. Cotransitivity repairs
that step. This is the supplementary S2.1 partition result.

The one-way Boolean arrow and its reciprocal completion give the same
collision test after a labeling map, namely whether the labels of the two
positions coincide. They still answer the original question about the reverse
arrow differently.

## Verification scope

The primary receipt binds `fm/lean/PrimitiveDifference.lean` and gives the
axiom dependencies of 26 declarations under Lean 4.33.0. Its allowed axiom
list is `propext`. The generic characterization ranges over an arbitrary
supplied type. The two-position classifiers and controls use Bool. The
Rust command verifies the Lean build and receipt binding.

```sh
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module PrimitiveDifference --verify-receipt
```

A receipt mismatch invalidates that evidence binding. Refuting a mathematical
statement requires a counterexample on its stated terms. The physical
occurrence question remains with OWE-05.
