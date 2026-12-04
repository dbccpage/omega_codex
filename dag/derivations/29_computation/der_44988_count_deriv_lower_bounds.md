---
id: "DER-44988"
code: "COMP-COUNT-DERIV-LOWER-BOUNDS"
title: "count_deriv_lower_bounds"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44979"
  - "DER-44984"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.CountDerivLowerBounds"
lean_theorems:
  - "mem_mergePorts_left"
  - "mem_mergePorts_right"
  - "mem_mergePorts_iff"
  - "mem_removePort_iff"
  - "length_erase_of_mem"
  - "mem_erase_of_ne"
  - "nodup_subset_length"
  - "countDeriv_ports_le_peakArity"
  - "countDeriv_pow_ports_le_totalEntries"
  - "countDeriv_local"
  - "ContractionDeriv.ports_eq"
  - "ContractionDeriv.leaves_nodup"
  - "absorbedWeight_append"
  - "absorbedWeight_upd_unused"
  - "absorbedWeight_congr"
  - "updPort_comm"
  - "marginalSum_mul_const_left"
  - "marginalSum_congr"
  - "marginalSum_upd_unused"
  - "ContractionDeriv.port_origin"
  - "ContractionDeriv.elim_closed"
  - "ContractionDeriv.elimVars_nodup_and_disjoint"
  - "contractionDeriv_eval_eq_marginal"
  - "double_projection_guard_and_overcount_witness"
  - "shared_port_mem_ports"
  - "contraction_balanced_subtree"
  - "contraction_lower_bound_of_balanced_boundary"
  - "ag23InteriorSplitCheck_true"
  - "testBit_fin10MaskOf"
  - "ag23Ten_interior_connected"
  - "graphPortNat_injective"
  - "graphAssemblyNat_length"
  - "flatMap_const_get"
  - "graphAssemblyNat_get"
  - "edge_endpoints_in_block"
  - "fin_eq_of_beq"
  - "nat_beq_false"
  - "nat_beq_self"
  - "fin_beq_self"
  - "eq_false_of_not_eq_true"
  - "nodup_map_of_inj_on"
  - "filter_length_eq_finRange"
  - "graphAssembly_balanced_boundary_from_cut"
  - "liftCountDeriv_props"
  - "mergePorts_length_le_add"
  - "removePort_length_le"
  - "ports_subset_nine"
  - "mergePorts_nodup"
  - "removePort_nodup"
  - "countDeriv_ports_nodup_of_uniform"
  - "chainBlockReports_uniform"
  - "chainBlockCountDeriv_peak_le_9"
  - "updPort_ne"
  - "updPort_eq"
  - "chainBlockCountDeriv_eval"
  - "chain_countDeriv_bounded_arity"
  - "finSum_congr"
  - "finSum_zero"
  - "finSum_add"
  - "finSum_mul_left"
  - "finSum_mul_right"
  - "finSum_swap"
  - "finSum_delta"
  - "div_lt_of_lt_mul_right"
  - "lt_of_mul_zero_absurd"
  - "finSum_prod_index"
  - "hasFactorRank_mul"
  - "hasFactorRank_project_left"
  - "hasFactorRank_project_right"
  - "findNonzeroFin_some"
  - "findNonzeroFin_none"
  - "skipIdx_ne"
  - "finSum_extract"
  - "int_linear_dep_of_lt"
  - "identity_factor_rank_ge"
  - "bitsOfFin_finOfBits"
  - "bitsOfFin_injective"
  - "eqAssign_eq_true_iff"
  - "parallel_eq_factor_rank_ge_two_pow"
  - "mem_dedupNat_iff"
  - "dedupNat_nodup"
  - "findIdxNat_get_of_nodup"
  - "countDeriv_factorRank_le_left"
  - "countDeriv_factorRank_le_right"
  - "parallel_eq_countDeriv_ports_ge"
  - "sigmaNat_zero"
  - "sigmaNat_eq_false_iff"
  - "sigmaNat_add"
  - "sigmaNat_mul"
  - "shadow_ports"
  - "shadow_peakArity"
  - "shadow_totalEntries"
  - "shadow_supportToCountDeriv"
  - "supportToCountDeriv_costs"
  - "countDeriv_shadow_eval"
  - "countDeriv_zero_refutation_iff_support_refutation"
  - "signed_addition_breaks_shadow"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44988: Live-Port Exact `ContractionDeriv` Marginalization, Factor-Rank Lower Bounds, and the Boolean Shadow Theorem

- **Statement** Establishes exact marginalization semantics, treewidth/factor-rank lower bounds, and the positivity Boolean shadow equivalence on `CountDeriv` (`DER-44984`): (1) **Live-port-indexed `ContractionDeriv rs L P` & exact marginal invariant:** indexing `ContractionDeriv` by its current live port list `P : List Nat` and requiring `hlive : x ∈ P` in `ContractionDeriv.project` ensures `elimVars` is duplicate-free and disjoint from `P` (`ContractionDeriv.elimVars_nodup_and_disjoint`), so every node evaluates to the **exact marginal** of its absorbed report occurrences over precisely `d.elimVars` (`contractionDeriv_eval_eq_marginal`), blocking the unguarded double-projection overcount `(1,2,2,1) -> (2,4,4,2) -> 12 ≠ 6` on `NAE(0,1,2)` (`double_projection_guard_and_overcount_witness`), while preserving the `1/3–2/3` balanced-separator lower bound `peakArity ≥ b`, `totalEntries ≥ 2^b` (`contraction_lower_bound_of_balanced_boundary`); (2) **Graph-assembly boundary lifting & chain upper bound:** `graphAssembly_balanced_boundary_from_cut` lifts bounded-degree `[n/16, 15n/16]` cut expansion via `ag23Ten_interior_connected`, contrasting with `chain_countDeriv_bounded_arity` (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`); (3) **General `CountDeriv` factor-rank lower bound:** exact `Int` Gaussian elimination (`int_linear_dep_of_lt`, `identity_factor_rank_ge`) forces `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^(2k)` on `k`-wire parallel equality (`parallel_eq_countDeriv_ports_ge`); and (4) **Boolean Shadow Theorem (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`):** under the positivity semiring homomorphism `sigmaNat n := decide (0 < n)` (`Nat → Bool`), every general `CountDeriv` (even with arbitrary report reuse and repeated projections) maps node-for-node onto a `SupportDeriv` of **identical** `ports`, `peakArity`, and `totalEntries` satisfying `sigmaNat (d.eval ρ) = (shadowDeriv d).eval ρ`—so `0`-port `CountDeriv` zero-refutations have the **exact same** minimum `peakArity` and `totalEntries` as `0`-port `SupportDeriv` `false`-refutations (`signed_addition_breaks_shadow` shows `(Int, +)` breaks this shadow via `1 + (-1) = 0`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Strengthens `CountDeriv` (`DER-44984`) and `ag23TenPatch` (`DER-44979`) with live-port exact marginalization, factor-rank bounds, and the `CountDeriv ↔ SupportDeriv` zero-refutation equivalence, feeding into `DER-44989`, `DER-44990`, and `DER-44992`. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `double_projection_guard_and_overcount_witness` exhibits how projecting `x = 2` twice on `NAE(0, 1, 2)` in unrestricted `CountDeriv` doubles `(1,2,2,1)` to `(2,4,4,2)` and total `12 ≠ 6`, whereas `hlive : x ∈ P` in `ContractionDeriv` blocks the second projection; `countDeriv_zero_refutation_iff_support_refutation` shows positive `Nat` multiplicities give zero savings over `SupportDeriv` for `0`-port UNSAT refutations, whereas `signed_addition_breaks_shadow` cancels `1 + (-1) = 0` over `Int`; `chain_countDeriv_bounded_arity` runs in `peakArity ≤ 9`. obstructs: Claiming exact marginal counts without the live-port guard `x ∈ P`, or hoping that non-read-once positive `Nat` `CountDeriv` can refute UNSAT expanders at lower `peakArity` or `totalEntries` than Boolean `SupportDeriv` (without signed cancellation); `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/CountDerivLowerBounds.lean) · [Lean receipt](evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/CountDerivLowerBounds.lean` (54 public theorems, 4 with 0 axioms, 97 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Live-port exact marginalization & balanced-separator lower bound (`ContractionDeriv.ports_eq`, `ContractionDeriv.leaves_nodup`, `ContractionDeriv.elimVars_nodup_and_disjoint`, `contractionDeriv_eval_eq_marginal`, `double_projection_guard_and_overcount_witness`, `shared_port_mem_ports`, `contraction_balanced_subtree`, `contraction_lower_bound_of_balanced_boundary`).**
2. **Graph-assembly boundary lifting and chain upper bound (`ag23Ten_interior_connected`, `graphPortNat_injective`, `graphAssembly_balanced_boundary_from_cut`, `chain_countDeriv_bounded_arity`).**
3. **Exact `Int` factor-rank and general `CountDeriv` factor-rank lower bound (`int_linear_dep_of_lt`, `identity_factor_rank_ge`, `parallel_eq_factor_rank_ge_two_pow`, `parallel_eq_countDeriv_ports_ge`).**
4. **Positivity Boolean Shadow Theorem (`sigmaNat_add`, `sigmaNat_mul`, `shadow_peakArity`, `shadow_totalEntries`, `countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`, `signed_addition_breaks_shadow`):** Reduces non-read-once `0`-port `CountDeriv` refutation cost identically to `0`-port `SupportDeriv` refutation cost.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.CountDerivLowerBounds` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json` (`97` theorems checked, `[propext, Quot.sound]`).
- **Open:** By `countDeriv_zero_refutation_iff_support_refutation`, any super-polynomial `0`-port `SupportDeriv` (tree-like semantic quantifier-elimination) lower bound on UNSAT expanders transfers identically to unrestricted `0`-port `CountDeriv`; mechanizing that `SupportDeriv` width/size lower bound on UNSAT expanders (analogous to Ben-Sasson–Wigderson 1999) remains a natural next target, and `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
