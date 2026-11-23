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
  - "checkAllMixed_flipVec"
  - "allBitsHead_length"
  - "allBitsHead_nodup"
  - "flipVec_mem_allBitsHead"
  - "allBitsHead_map_flip"
  - "totalCountHead_eq_two_mul_halfCount"
  - "totalCountHead_mod_two_zero"
  - "signed_sum_vanishes"
  - "mod2_blindness_countermodel"
  - "mod5_blindness_countermodel"
  - "ag23Ten_halfCount_one"
  - "hypertree_small_counts"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44980: Global Pole-Flip Involution, Sign Cancellation, and Modular Counting Blindness

- **Statement** Global pole negation `flipVec` is a fixed-point-free involution on nonempty bitvectors that preserves `AllMixed`. Hence total model counts always double the symmetry-broken `halfCount` (`totalCountHead_eq_two_mul_halfCount`, even mod 2), every pole-flip sign-reversing sum vanishes via `DER-12901` (`signed_sum_vanishes`), and explicit finite countermodels exhibit blindness of mod-2 and mod-5 half-counts to satisfiability while `ag23Ten` maintains `halfCount = 1`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-12901`, `DER-44977`, `DER-44978`, and `DER-44979` feed this derivation. It feeds `DER-44981` and motivates a bridge to `OWE-51`.
- **Counterexamples / Excluded Scope** countermodel: `mod2_blindness_countermodel` pairs satisfiable `eq2NonLinear` (`halfCount = 4 ≡ 0 mod 2`) against unsatisfiable `fanoComplete` (`0`); `mod5_blindness_countermodel` pairs satisfiable `fanoPatch` (`halfCount = 5 ≡ 0 mod 5`) against `fanoComplete` (`0`). obstructs: Parity (`mod 2`) or `mod 5` evaluations of `halfCount` cannot serve as complete satisfiability indicators for witnessed-difference diagrams.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/ErasureCountingAndBarriers.lean) · [Lean receipt](evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ErasureCountingAndBarriers.lean` (16 public theorems, 1 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Involution doubling (`flipVec_invol`, `flipVec_ne_self_of_nonempty`, `checkAllMixed_flipVec`, `allBitsHead_map_flip`, `totalCountHead_eq_two_mul_halfCount`, `totalCountHead_mod_two_zero`):** Total satisfying assignments on `n + 1` vertices equal `2 * halfCount`, so `totalCountHead % 2 = 0`.
- **Sign-reversing cancellation (`signed_sum_vanishes`):** Direct instantiation of `Computation.SignCancellation.involution_cancel` (`DER-12901`) with `ι := flipVec` yields exact zero sum over `allBitsHead (n + 1)`.
- **Modular blindness & `×1` contrast (`mod2_blindness_countermodel`, `mod5_blindness_countermodel`, `ag23Ten_halfCount_one`, `hypertree_small_counts`):** Explicit finite countermodels separate satisfiability from `halfCount mod 2` and `halfCount mod 5`, whereas double-punctured `AG(2,3)` has `halfCount = 1` (total `2`).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ErasureCountingAndBarriers` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json` (16 theorems, `[propext, Quot.sound]`).
- **Open:** Does not establish `#P`-hardness or permanent-counting lower bounds; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
