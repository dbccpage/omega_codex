---
id: "DER-44983"
code: "COMP-FANO-RETRACTION-AND-MATCHGATES"
title: "fano_retraction_and_matchgates"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-191"
  - "DER-16038"
  - "DER-44977"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.FanoRetractionAndMatchgates"
lean_theorems:
  - "encoder_spec"
  - "reduces_iff_inP"
  - "universality_iff_pequalsnp"
  - "canonical_present_line"
  - "present_line_iff"
  - "all_rows_lift_iff"
  - "present_line_count"
  - "three_rotations"
  - "fixed_readout_weight"
  - "total_rotated_count"
  - "exchange_global_flip"
  - "section_and_failed_sign_descent"
  - "no_binary_exchange_factor"
  - "odd_fibre_survives_signs"
  - "walsh_nae_table"
  - "wire_is_weighted_equality"
  - "crossing_residuals"
  - "crossing_and_correction"
  - "closed_cancellation"
  - "unit_crossing_algebra"
  - "double_crossing_cancels_in_any_closure"
  - "crossing_fan_two_terms"
  - "disjoint_crossings_closure"
  - "chainLinkTuples_length"
  - "chainRelReadouts_length"
  - "easy_chain_linear_witness"
  - "chainRelReadouts_legal"
  - "affine_subspace_chain_card_le"
  - "easy_chain_affine_cover_lower_bound"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44983: Fano Dual-Interface Retraction, Matchgate Crossing Algebra, and Exponential Affine-Cover Lower Bound

- **Statement** Formalizes the Holographic Retraction Gambit and its exact algebraic extensions in `lean4/Computation/FanoRetractionAndMatchgates.lean`: (1) the same 6-report punctured Fano patch has a surviving-line interface realizing `mixedBit` (`present_line_iff`, `all_rows_lift_iff`) whose three-rotation parallel cover multiplies exact model counts by `3^m` (`total_rotated_count`); (2) under explicit polynomial-time finite-test and recoding hypotheses over `PolyTimeClasses` (`DER-191`), polynomial-time reduction of every NP language to the fixed 3-bit deleted-line Fano target is equivalent to `PEqualsNP` (`universality_iff_pequalsnp`); (3) an explicit constant-size section coexists with failed `LGGR.PrimitiveDifference.DeltaCongruent` (`DER-16038`) under the pole-flip-invariant exchange sign `(-1)^((u xor a)(v xor a))` (`section_and_failed_sign_descent`, `no_binary_exchange_factor`), while every 5-element legal fibre has nonzero ±1 sign sum (`odd_fibre_survives_signs`); (4) the Walsh–Hadamard NAE table is `[6, 0, -2, 0]` (`walsh_nae_table`), the 4-terminal ordinary crossing `X` has Pfaffian residual `1250` repaired by `X = F + 50P` (`crossing_residuals`, `crossing_and_correction`, `closed_cancellation`), and for unit equality wires (`X_u = F_u + 2P`) the relations `F_u ∘ P = P ∘ F_u = -P`, `P ∘ P = P` yield exact cancellation `X_u ∘ X_u = I` (`4 -> 1` terms in every external closure, `double_crossing_cancels_in_any_closure`) and `2^k -> 2` collapse on any `k`-crossing single-wire fan (`crossing_fan_two_terms`), contrasting with `disjoint_crossings_closure`; and (5) on the easy `m`-link loose NAE chain (which admits a linear witness, `easy_chain_linear_witness`), every cover of the `2 · 3^m` legal readouts by binary affine subspaces inside the support needs `3^m ≤ sectors.length * 2^m`, i.e., `⌈(3/2)^m⌉` sectors (`easy_chain_affine_cover_lower_bound`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-191`, `DER-16038`, and `DER-44977` feed this derivation. It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `section_and_failed_sign_descent` + `no_binary_exchange_factor` exhibit an explicit `OmegaCore.PrimitiveDifference` instance with a legal section where `DeltaCongruent` fails; `closed_cancellation` shows the fermionic crossing sends 1,250 ordinary completions to signed sum `0`; `disjoint_crossings_closure` shows two crossings on disjoint wire pairs yield `4` distinct closure contributions (`+625`, `-625`, `-625`, `+625`) rather than cancelling to `1`; `easy_chain_affine_cover_lower_bound` shows explicit binary affine-subspace covers require `≥ (3/2)^m` sectors even on a linearly decidable chain. obstructs: Planar matchgate contraction for general graphs is cited as an external result (Cai–Gorenstein / planar #CSP) and is not mechanized here; `universality_iff_pequalsnp` is conditional on its declared `CostModel` finite-test/recoding hypotheses; `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/FanoRetractionAndMatchgates.lean) · [Lean receipt](evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/FanoRetractionAndMatchgates.lean` (29 public theorems, 11 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Dual-interface Fano cover & fixed-target completeness (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`, `canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `present_line_count`, `three_rotations`, `fixed_readout_weight`, `total_rotated_count`):** All 10 cover and fixed-target theorems from `FanoRetractionProbe.lean` integrated cleanly into the core library.
2. **Section vs. failed sign descent (`exchange_global_flip`, `section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`):** Direct bridge to `LGGR.PrimitiveDifference` (`DER-16038`) showing that an explicit section does not enforce `DeltaCongruent` for the declared exchange sign, and that odd fibre cardinality (`5`) prevents per-fibre ±1 cancellation.
3. **Walsh–Hadamard NAE table, Pfaffian repair, and multi-crossing cancellation (`walsh_nae_table`, `wire_is_weighted_equality`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`, `unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`, `crossing_fan_two_terms`, `disjoint_crossings_closure`):** Establishes the exact `4 -> 1` double-crossing cancellation identity `(F + 2P) ∘ (F + 2P) = I` inside any external 4-terminal linear closure, the `2^k -> 2` planar pinned collapse for a `k`-crossing single-wire fan, and the disjoint-pair contrast.
4. **Easy-chain exponential binary-affine-cover lower bound (`chainLinkTuples_length`, `chainRelReadouts_length`, `easy_chain_linear_witness`, `chainRelReadouts_legal`, `affine_subspace_chain_card_le`, `easy_chain_affine_cover_lower_bound`):** Mechanizes the prose counting argument from `fano_retraction_gambit`: under the invertible binary linear recoding `(x_0, (y_i ⊕ x_{i-1}, x_i ⊕ x_{i-1}))`, every legal chain readout lies in `Bool × ({01, 10, 11})^m` (size `2 · 3^m`), any binary affine subspace contained in that support has cardinality `≤ 2 · 2^m`, so any finite cover requires `3^m ≤ sectors.length * 2^m`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.FanoRetractionAndMatchgates` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json` (29 theorems, `[propext, Quot.sound]`).
- **Independent Python replay:** `experiments/computation/witnessed_difference_erasure/sources/fano_retraction_gambit/check_gambit.py` matches `expected.json` verbatim (including 128 seeded random 3-SAT instances on 6 variables / 28 clauses, 8,192 readouts, and all 4,096 forced mark words on the 12-link chain).
- **Open:** General planar matchgate contraction (`O(n^ω)` / FKT) is cited as external (`IMPORTED`); `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
