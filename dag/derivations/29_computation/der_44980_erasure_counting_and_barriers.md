---
id: "DER-44980"
code: "COMP-ERASURE-COUNTING-AND-BARRIERS"
title: "erasure_counting_and_barriers"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-12901"
  - "DER-44977"
  - "DER-44978"
  - "DER-44979"
children:
  - "DER-44981"
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.ErasureCountingAndBarriers"
lean_theorems:
  - "flipVec_invol"
  - "flipVec_length"
  - "flipVec_ne_self_of_nonempty"
  - "evalList_flipVec"
  - "mixedBit_flip"
  - "checkAllMixed_flipVec"
  - "allBitsHead_length"
  - "nodup_map_cons"
  - "allBitsHead_nodup"
  - "flipVec_mem_allBitsHead"
  - "allBitsHead_map_flip"
  - "filter_reverse_length"
  - "filter_map_eq_length"
  - "totalCountHead_eq_two_mul_halfCount"
  - "totalCountHead_mod_two_zero"
  - "signed_sum_vanishes"
  - "mod2_blindness_countermodel"
  - "mod5_blindness_countermodel"
  - "ag23Ten_halfCount_one"
  - "hypertree_small_counts"
  - "fano_unsealed_interior_breaks_mod5"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44980: Global Pole-Flip Involution, Sign Cancellation, and Sealed-Interior Modular Counting Blindness

- **Statement** Global pole negation `flipVec` is a fixed-point-free involution on nonempty bitvectors that preserves `AllMixed`. Hence total model counts always double the symmetry-broken `halfCount` (`totalCountHead_eq_two_mul_halfCount`, even mod 2), every pole-flip sign-reversing sum vanishes via `DER-12901` (`signed_sum_vanishes`), and explicit finite countermodels exhibit blindness of mod-2 and mod-5 half-counts to satisfiability when a punctured Fano patch has a **sealed interior** (`mod5_blindness_countermodel`), whereas touching an interior port can break the `×5` orbit (`fano_unsealed_interior_breaks_mod5`) and `ag23Ten` maintains `halfCount = 1`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-12901`, `DER-44977`, `DER-44978`, and `DER-44979` feed this derivation. It feeds `DER-44981` and `DER-44991` and motivates a bridge to `OWE-51`.
- **Counterexamples / Excluded Scope** countermodel: `mod2_blindness_countermodel` pairs satisfiable `eq2NonLinear` (`halfCount = 4 ≡ 0 mod 2`) against unsatisfiable `fanoComplete` (`0`); `mod5_blindness_countermodel` pairs satisfiable `fanoPatch` (`halfCount = 5 ≡ 0 mod 5` under a sealed interior) against `fanoComplete` (`0`), while `fano_unsealed_interior_breaks_mod5` exhibits both `fanoBreached7Nat` (`fanoPatch + NAE(0,1,3)`, `8` models, `halfCount = 4 ≢ 0 mod 5`) and strictly 3-uniform linear `fanoBreachedLinear14Nat` (`14` vertices, `16` reports attaching `ag23TenPatch` between boundary `0` and interior `3`, `2` models, `halfCount = 1`). obstructs: Treating `mod 2` or `mod 5` evaluations of `halfCount` as complete satisfiability indicators, or claiming `mod 5` divisibility for a punctured Fano subpatch whose interior vertices are touched by ambient reports.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/ErasureCountingAndBarriers.lean) · [Lean receipt](evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ErasureCountingAndBarriers.lean` (17 public theorems, 2 with 0 axioms, 21 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Involution doubling (`flipVec_invol`, `flipVec_ne_self_of_nonempty`, `checkAllMixed_flipVec`, `allBitsHead_map_flip`, `totalCountHead_eq_two_mul_halfCount`, `totalCountHead_mod_two_zero`):** Total satisfying assignments on `n + 1` vertices equal `2 * halfCount`, so `totalCountHead % 2 = 0`.
- **Sign-reversing cancellation (`signed_sum_vanishes`):** Direct instantiation of `Computation.SignCancellation.involution_cancel` (`DER-12901`) with `ι := flipVec` yields exact zero sum over `allBitsHead (n + 1)`.
- **Sealed-interior modular blindness & unsealed counterexamples (`mod2_blindness_countermodel`, `mod5_blindness_countermodel`, `fano_unsealed_interior_breaks_mod5`, `ag23Ten_halfCount_one`, `hypertree_small_counts`):** Explicit finite countermodels separate satisfiability from `halfCount mod 2` and `halfCount mod 5` when the patch interior is sealed, show that touching an interior port can break mod-5 divisibility (`halfCount = 4` and strictly linear `halfCount = 1`, whereas e.g. `NAE(3, 7, 8)` with fresh `7, 8` gives `halfCount = 15`), and verify `ag23Ten` has `halfCount = 1` (total `2`).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ErasureCountingAndBarriers` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json` (`21` theorems checked, `[propext, Quot.sound]`).
- **Open:** Does not establish `#P`-hardness or permanent-counting lower bounds; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
