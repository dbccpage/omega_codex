---
id: "DER-704"
code: "UNORDERED-POINTING-INITIALITY"
title: "unordered_pointing"
stage: "01_pregenesis"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-102"
children:
  - "OWE-3010"
  - "OWE-3011"
  - "OWE-3200"
lean_module: "WitnessedDifference.UnorderedPointing"
lean_theorems:
  - "uhom_ext"
  - "not_ne_self"
  - "no_initial_unordered"
  - "uhom_ordered_of_oneway"
  - "d2_initial_unordered_oneway"
  - "s2_id_ne_swap"
  - "d2_swap_not_uhom"
rust_oracle: "code/rust/checks/checks_g02/src/unordered_pointing.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_unordered_pointing.rs"
  integration: "code/rust/checks/checks_g02/tests/test_unordered_pointing.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_unordered_pointing.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_unordered_pointing.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-704: Unordered pointings

- **Statement** Under unordered-pair pointing morphisms (`UHom`) that allow swapping designated endpoints, no object is initial in any class containing symmetric `s2` (`no_initial_unordered`). On targets whose designated edge has no reverse (`oneway`), every unordered morphism is ordered (`uhom_ordered_of_oneway`) and `d2` is initial (`d2_initial_unordered_oneway`). On `Bool`, `s2` admits identity and swap (`s2_id_ne_swap`), whereas no unordered endomorphism of `d2` is the swap (`d2_swap_not_uhom`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) together with objects `d2` and `s2` of `DER-102`. Formal distinction only; no minimum or performed occurrence receipt is claimed.

- **Discharges / Extends** Discharges `OWE-3010`, `OWE-3011`, and `OWE-3200`, clarifying how target asymmetry vs symmetry controls initiality for unordered pointings.

- **Counterexamples / Excluded Scope** Whenever the class includes `s2`, both identity and `Bool.not` are valid unordered maps into `s2`, obstructing initiality (`no_initial_unordered`). Does not add a tenth column to `DER-103` or fix the price of producing `s2` ends (`OWE-202`).

- **Lean / Rust / Receipt Pointers** [UnorderedPointing Lean](../../../fm/lean/Math/WitnessedDifference/UnorderedPointing.lean) · [Lean receipt](evidence/lean_receipts/wdp_unordered_pointing_verification.json) · [Rust unordered pointing](../../../code/rust/checks/checks_g02/unordered_pointing.rs) · [Rust unordered pointing tests](../../../code/rust/checks/checks_g02/tests/test_unordered_pointing.rs)

countermodel: Into the symmetric object `s2`, both the identity map and the Bool swap are valid unordered morphisms (`s2_id_ne_swap`), breaking uniqueness out of any candidate initial object (`no_initial_unordered`).

obstructs: Unordered-pointing initiality fails in any pointed category containing symmetric `s2` unless target edges are restricted to asymmetric (`oneway`) relations.

## §1. Mathematical Statement

In fm/lean/Math/WitnessedDifference/UnorderedPointing.lean (section E of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, the check file of the referee answer dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md of 2026-11-11, taken over with the same arguments; formal distinctions only, none an operational specification or a performed witnessing). A morphism that keeps the pointing only as an unordered pair (UHom) may swap the two designated points. (1) In any class of pointed witnessed relations that contains the symmetric two-point object s2 of DER-102, no object is initial for these morphisms: the Bool swap of an unordered map into s2 is a second unordered map (no_initial_unordered). (2) When the target's designated edge has no reverse, an unordered morphism is ordered (uhom_ordered_of_oneway). (3) Among targets whose designated edge has no reverse, d2 of DER-102 is initial for unordered morphisms (d2_initial_unordered_oneway). On the carrier Bool the identity and the swap are two distinct unordered endomorphisms of s2 (s2_id_ne_swap), and no unordered endomorphism of d2 is the swap (d2_swap_not_uhom). Equality of unordered morphisms is equality of their functions (uhom_ext). The Bool negation differs from its input (not_ne_self). Terms: S0_lean_core_host, and the objects d2 and s2 of DER-102. Not claimed: a tenth reading of the one-way property in the matrix of DER-103; a derivation of two-ness; the price of producing the two ends of a symmetric single-edge relation as data (OWE-202); any minimum (no comparison class and no cost measure is fixed under which an unordered pointing is least). This node discharges OWE-3010, OWE-3011 and OWE-3200.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_unordered_pointing_verification.json`, toolchain leanprover/lean4:v4.33.0. `uhom_ext`, `not_ne_self` and `uhom_ordered_of_oneway` use no axioms. `no_initial_unordered`, `s2_id_ne_swap` and `d2_swap_not_uhom` use `propext`. `d2_initial_unordered_oneway` uses `Quot.sound`.

## §3. Computational Complexity / Mechanics

`unordered_endo_census` in `code/rust/checks/checks_g02/src/unordered_pointing.rs` enumerates the four maps `Bool → Bool`. The test `two_point_objects_have_the_enumerated_unordered_endomorphisms` asserts that the returned census is the swap and the identity on `s2`, and the identity alone on `d2`.

## §4. Falsification Criteria / Negative Controls

The census would refute the node if `s2` had an unordered endomorphism other than the identity and the swap, if the swap were missing on `s2`, or if `d2` admitted the swap. The test checks all four maps `Bool → Bool` against both objects, so each of these outcomes fails it by name.
