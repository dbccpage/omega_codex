---
id: "DER-38"
code: "WDP-COCHAIN-TRANSPORT-NATURALITY"
title: "wdp_cochain_transport_naturality"
stage: "06_wdp"
status: "DERIVED"
uuid: "bab3a486-0efc-52aa-92c9-0a55559c3bbc"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-37"
children:
  - "DER-42"
  - "DER-47"
  - "DER-48"
  - "DER-51"
  - "DER-54"
  - "DER-71"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
lean_module: "WitnessedDifference.CochainTransport"
lean_theorems:
  - "repair_transport"
  - "composed_square"
  - "retraction_reflects_repair"
  - "homotopy_agrees_on_closed_classes"
rust_oracle: "code/rust/src/wdp/linalg.rs"
rust_oracle_gap: "Finite LGGR transport and retraction slice only; no executable coverage is asserted for all four generic declarations."
test_tiers:
  unit: "code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs"
  integration: "code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs"
  e2e: "code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs"
  mutation: "code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-38: Cochain Repair Transport, Retraction Reflection, and Homotopy on Closed Classes

## §1. Mathematical Statement

In fm/lean/Math/WitnessedDifference/CochainTransport.lean, Repairs add d x y means there exists r with y = add x (d r). For arbitrary Type carriers and supplied binary operations, repair_transport sends repairs across maps preserving the operation and commuting with d; composed_square composes two commuting squares; retraction_reflects_repair pulls a target repair back when the backward map preserves the operation, commutes with d, and is a left inverse of the forward cochain map; homotopy_agrees_on_closed_classes gives a repair between two maps under the explicitly supplied filler, zero and right-unit laws on a closed input. These four declarations are the actual module inventory; no standalone pullback, coboundary_pullback or coboundary_diff_transport declaration is claimed. The LGGR C19/C20 package at dag/derivations/06_wdp/lggr_transport_recovery/recovery.json applies the retraction theorem to exact-image repair with right-projection operations, reuses the original generic collision lemma and DER-208 chord-drop results, and retains all source conjuncts. Noninjectivity excludes a left inverse but alone does not exclude reflection of exactness; the chord-drop fixture supplies that failure. Native Lean and exact rational Rust checks cover this transport slice, including the distinct original zero-projection JSON fixture. The Rust matrix checker requires both commuting squares and both degreewise left inverses, a stronger contract than the generic Lean reflection theorem. This is no claim of a full LGGR CLI migration, rational rank theorem, physical interpretation or LGGR retirement.

## §2. Formal Proof Correspondence

The canonical Lean module is unchanged. Its four theorems are:

- `repair_transport`: preservation of `Repairs` under an operation-preserving map and a commuting square.
- `composed_square`: two commuting squares compose.
- `retraction_reflects_repair`: a backward operation-preserving, commuting map that retracts the forward cochain map reflects a target repair.
- `homotopy_agrees_on_closed_classes`: the supplied filler and zero/right-unit laws give a repair between the two maps on a closed input.

Types, operations, differentials, maps and every displayed equation are hypotheses. The generic module does not construct a chain complex or a contravariant pullback. It does not contain the previously listed `pullback`, `coboundary_pullback` or `coboundary_diff_transport` declarations. That older prose has been corrected against the actual source. A supplied binary operation need not be a group operation. No norm, physical interpretation or unrestricted horn filling is inferred.

## §3. Computational Complexity / Mechanics

The [C19/C20 recovery](lggr_transport_recovery/README.md) gives an exact-image specialisation by using right-projection operations in `Repairs`. It retains both source repair/nonrepairability conclusions. DER-208 supplies the chord-drop obstruction; the unchanged source supplies the general collision lemma. The new boundary theorem shows why noninjectivity alone is insufficient to assert failure of exactness reflection.

The [native check](../../../code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs) exercises exact rational matrix operations, original JSON fixtures, unchanged source Rust, actual Lean statements and executions, and rejected mutations. Matrix verification checks a stronger contract than the minimal reflection theorem: both commuting squares and both degreewise left inverses. Shape failures never produce evidence. This finite check does not certify arbitrary Rust execution, formalize the rational rank criterion, or cover all generic DER-38 theorems.

The [execution summary](lggr_transport_recovery/execution/summary.json), [source custody](lggr_transport_recovery/source_custody.json), and [bound inputs](lggr_transport_recovery/inputs.json) state the exact scope and replay. The [earlier canonical receipt](evidence/lean_receipts/wdp_cochain_transport_verification.json) is preserved as historical evidence; its contents are not replaced by current execution.

## §4. Falsification Criteria / Negative Controls

The native replay rejects three changed Lean proofs (missing retraction, missing backward square, and replacing the obstructed chord with the exact chord) and a corrupted finite oracle verdict. Matrix checks separately refuse each broken law and malformed shapes. The generic hypotheses and finite comparison domain remain part of the claim.

### Remaining obligations

No existing LGGR paper or file is removed. Full CLI and library API migration, general rational rank formalization, C15-C18 cochain recovery, and wider semantic reconciliation remain separate obligations. The Python oracle named by the earlier generated manuscript was not a valid executable counterpart; this page makes no current Python replay claim.
