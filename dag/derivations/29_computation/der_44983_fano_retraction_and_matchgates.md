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
  - "xor_zero"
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
  - "planarFanChords_length"
  - "planarFanChords_planar_noncrossing"
  - "phasedWire_parallel_pfaffian_zero"
  - "foldl_mul_int_shift"
  - "foldl_phasedWire_eq"
  - "planar_fan_ordinary_and_fermionic"
  - "disjoint_crossings_closure"
  - "disjoint_two_crossings_normalizations"
  - "chainLinkTuples_length"
  - "chainRelReadouts_length"
  - "easy_chain_linear_witness"
  - "chainRelReadouts_legal"
  - "pair_triple_xor_zero"
  - "filter_empty_of_forall_false"
  - "affine_subspace_chain_card_le"
  - "easy_chain_affine_cover_lower_bound"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44983: Fano Dual-Interface Retraction, Planar Matchgate Fan Decomposition, and Exponential Affine-Cover Lower Bound

- **Statement** Formalizes the Holographic Retraction Gambit and its exact algebraic extensions in `lean4/Computation/FanoRetractionAndMatchgates.lean`: (1) the 6-report punctured Fano patch has a surviving-line interface realizing `mixedBit` (`present_line_iff`, `all_rows_lift_iff`) whose three-rotation parallel cover multiplies exact model counts by `3^m` (`total_rotated_count`); (2) under explicit polynomial-time finite-test and recoding hypotheses over `PolyTimeClasses` (`DER-191`), polynomial-time reduction of every NP language to the fixed 3-bit deleted-line Fano target is equivalent to `PEqualsNP` (`universality_iff_pequalsnp`); (3) an explicit constant-size section coexists with failed `LGGR.PrimitiveDifference.DeltaCongruent` (`DER-16038`) under the pole-flip-invariant exchange sign `(-1)^((u xor a)(v xor a))` (`section_and_failed_sign_descent`, `no_binary_exchange_factor`), while every 5-element legal fibre has nonzero ±1 sign sum (`odd_fibre_survives_signs`); (4) the Walsh–Hadamard NAE table is `[6, 0, -2, 0]` (`walsh_nae_table`), the 4-terminal ordinary crossing `X` has Pfaffian residual `1250` repaired by `X = F + 50P` (`crossing_residuals`, `crossing_and_correction`, `closed_cancellation`), unit equality wires (`X_u = F_u + 2P`, `fourPortResidual unitOrdinary = 2`, `fourPortResidual unitFermionic = 0`) satisfy `X_u ∘ X_u = I` (`4 -> 1` in every external closure, `unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`), each pole-conditioned term of a `k`-crossing single-wire fan has a planar realization of `k` nested non-crossing equality or Z-phased-equality chords `(1 + i, 2k + 1 - i)` and `2` boundary pins at `0` and `k + 1` whose local `phasedWire` pairs satisfy `fourPortResidual = 0` and whose two-term sum recovers `fanOrdinary` or `fanFermionic` (`crossing_fan_two_terms`, `planarFanChords_length`, `planarFanChords_planar_noncrossing`, `phasedWire_parallel_pfaffian_zero`, `planar_fan_ordinary_and_fermionic`), and two disjoint crossings have exact weight-5 closure `(1250^2 = 1,562,500; +390,625, -390,625, -390,625, +390,625)` vs unit-adjacent closure `(2500; +625, -625, -625, +625)` (`disjoint_crossings_closure`, `disjoint_two_crossings_normalizations`); and (5) on the easy `m`-link loose NAE chain (`easy_chain_linear_witness`), every cover of the `2 · 3^m` legal readouts by binary affine subspaces inside the support needs `3^m ≤ sectors.length * 2^m` (`easy_chain_affine_cover_lower_bound`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-191`, `DER-16038`, and `DER-44977` feed this derivation, and it feeds `DER-44992`. It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `section_and_failed_sign_descent` + `no_binary_exchange_factor` exhibit an explicit `OmegaCore.PrimitiveDifference` instance with a legal section where `DeltaCongruent` fails; `unit_crossing_algebra` shows that at `k = 1` the unpinned ordinary fan (`unitOrdinary`) has `fourPortResidual unitOrdinary = 2 ≠ 0` even though each pole-pinned diagram and `unitFermionic` have `fourPortResidual = 0`; `closed_cancellation` shows the fermionic crossing sends `1,250` ordinary completions to signed sum `0`; `disjoint_two_crossings_normalizations` shows two crossings on disjoint wire pairs yield `4` nonzero terms (`±390,625` totaling `1,562,500` unsigned under weight-5 `adjacent` closure; `±625` totaling `2,500` unsigned under unit `unitAdjacent` closure) rather than cancelling to `1`; `easy_chain_affine_cover_lower_bound` shows explicit binary affine-subspace covers require `≥ (3/2)^m` sectors even on a linearly decidable chain. obstructs: Claiming zero Pfaffian residual for the unpinned `fanOrdinary` sum from the zero residual of its two pinned summands (the Pfaffian constraint is quadratic); planar FKT determinant contraction for general planar graphs is cited as an external result (Kasteleyn 1967; Valiant 2002; Cai–Gorenstein 2014) and is not mechanized here; `universality_iff_pequalsnp` is conditional on its declared `CostModel` finite-test/recoding hypotheses; `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean) · [Lean receipt](evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/FanoRetractionAndMatchgates.lean` (34 public theorems, 13 with 0 axioms, 39 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Dual-interface Fano cover & fixed-target completeness (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`, `canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `present_line_count`, `three_rotations`, `fixed_readout_weight`, `total_rotated_count`).**
2. **Section vs. failed sign descent (`exchange_global_flip`, `section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`).**
3. **Walsh–Hadamard NAE table, Pfaffian repair, planar `O(k)` fan decomposition, and disjoint-crossing normalizations (`walsh_nae_table`, `wire_is_weighted_equality`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`, `unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`, `crossing_fan_two_terms`, `planarFanChords_length`, `planarFanChords_planar_noncrossing`, `phasedWire_parallel_pfaffian_zero`, `planar_fan_ordinary_and_fermionic`, `disjoint_crossings_closure`, `disjoint_two_crossings_normalizations`):** Separates the two-term pole-pinned decomposition (`crossing_fan_two_terms`, `planar_fan_ordinary_and_fermionic`) from explicit `k`-chord nested non-crossing geometry (`planarFanChords_length`, `planarFanChords_planar_noncrossing`), zero local `phasedWire` 4-terminal Pfaffian residual (`phasedWire_parallel_pfaffian_zero`, vs `fourPortResidual unitOrdinary = 2` on the unpinned ordinary sum at `k = 1`), and both weight-5 and unit-weight disjoint-crossing closure normalizations.
4. **Easy-chain exponential binary-affine-cover lower bound (`chainLinkTuples_length`, `chainRelReadouts_length`, `easy_chain_linear_witness`, `chainRelReadouts_legal`, `affine_subspace_chain_card_le`, `easy_chain_affine_cover_lower_bound`).**

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.FanoRetractionAndMatchgates` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json` (`39` theorems checked, `[propext, Quot.sound]`).
- **Independent Python replay:** `atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/check_gambit.py` matches `expected.json` verbatim.
- **Open:** General planar matchgate FKT contraction (`O(n^ω)`) is cited as external (`IMPORTED`); `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
