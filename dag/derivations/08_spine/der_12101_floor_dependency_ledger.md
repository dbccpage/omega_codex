# Floor Dependency Ledger and Ten-Rule Former Closure (`DER-12101`, `DER-12102`)

## Source and Scope

- Lean module: `fm/lean/WitnessedDifference/FloorDependencyLedger.lean` (`WitnessedDifference.FloorDependencyLedger`, receipt `dag/derivations/06_wdp/evidence/lean_receipts/wdp_floor_dependency_ledger_verification.json`).
- Elaborated-expression census receipt: `dag/derivations/06_wdp/floor_dependency_ledger/elaborated_expr_census.json`.
- Rust kernel and check: `code/rust/math/information_theory/floor_dependency_ledger.rs`, `code/rust/checks/checks_g07/tests/test_floor_dependency_ledger.rs`.

## Results Checked on Terms

1. **`DER-12101` (Elaborated-expression floor dependency ledger)**:
   - Walks Lean 4.33 elaborated `Expr`s (`ci.type` and `ci.value?`) across `DER-401` (`WitnessedDifference.TwonessSupply`), `DER-800..804` (`research.unnamed_structure.C2.UnnamedStructure`, `C2.Presentations`, `C6.Rebuild`, `C6.OrientationPrice`, `C1.Yardstick`), and `DER-12102`.
   - Records exact usage of `Prop` (`Sort 0`), `Eq`, `forallE` arrow/pi types, `Quot`, inductive families (`Bool`, `Nat`, `Empty`, `PUnit`, `Prod`, `Sigma`, `Subtype`, `PLift`), and external module imports, with collected host dependencies strictly inside `{propext, Quot.sound}`.
2. **`DER-12102` (Ten-rule former closure, odd-carrier obstruction, and proof-lift separation)**:
   - Extends the type-former closure of `DER-401` to the ten-rule inductive grammar `ClosedFormer` (`atom`, `unit`, `empty`, `prod`, `arrow`, `subtype`, `quot`, `sigma`, `pi`, `proofLift`), showing `closedFormer_atMostOne`, `closedFormer_no_twoness`, and `code_in_closedFormer` whenever every atom sort has at most one element, while `proof_carrier_atMostOne` and `propext_collapses_equivalent` separate proof inhabitants in `PLift P` and equivalent propositions from `Prop` two-ness.
   - Establishes on `Fin 3` (`partner3`) that a symmetric irreflexive full-support partner relation exists while every endomap fails fixed-point-free involution (`three_point_no_free_involution`) and every partner selector fails permutation equivariance (`no_automorphism_invariant_selector_fin3`).
   - Leaves `OWE-201` (cross-signature comparison of `S1` vs `Unpointed`) open.

## Claim Hygiene Summary

1. **What it supports**: Within the ten-rule `ClosedFormer` grammar, carriers over at-most-one-point atoms remain at-most-one-point, `PLift P` collapses proof inhabitants, `Fin 3` separates partner relations from free involutions, and the elaborated Lean `Environment` dependencies of `DER-401` and `DER-800..804` are inventoried explicitly.
2. **What it does not support**: Any claim outside the ten-rule grammar or a discharge of cross-signature comparison `OWE-201`.
3. **Narrowest defensible claim**: All 7 theorems in `WitnessedDifference.FloorDependencyLedger` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_floor_dependency_ledger` checks the finite models and the 7-module elaborated-expression census receipt.
4. **Next test needed**: Specify a signature-neutral functorial encoding before revisiting `OWE-201`.
