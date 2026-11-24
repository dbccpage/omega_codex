---
id: "DER-44985"
code: "COMP-WITNESSED-OCCURRENCE-COST-AND-ERASURE"
title: "witnessed_occurrence_cost_and_second_end_erasure"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-191"
  - "DER-44977"
  - "DER-44981"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.WitnessedOccurrenceCost"
lean_theorems:
  - "accepted_pair_settles_first_end"
  - "eraseRelSecondEnd_in_NP"
  - "pequalsnp_iff_second_end_erasure"
  - "pequalsnp_iff_paired_second_end_erasure"
  - "fnModel_charge_eq_output_length"
  - "fnModel_inP_iff_decidablePred"
  - "fnModel_np_iff_decidablePred"
  - "fnModel_retains_distinct_occurrences_and_opposite_verdicts"
  - "oOutLenModel_charge_eq_output_length"
  - "querySameLen_single_query_on_supplied_second_end"
  - "searchLang_in_NP_outLen"
  - "no_oprog_decides_diag_outLen"
  - "searchLang_not_in_P_diag_outLen"
  - "diag_outLen_not_PEqualsNP"
  - "grammar_vs_output_length_charge_separation"
  - "section_exists_on_shared_first_end"
  - "no_section_on_two_fibre_respects_swap"
  - "no_section_respects_swap"
  - "no_section_fixed_by_swap"
  - "shared_first_end_two_targets"
  - "fano_two_witness_shared_first_end"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44985: Second-End Erasure Equivalence, Grammar vs Run-Charge Separation, and Shared-First-End Two-Target Symmetry

- **Statement** In `lean4/Computation/WitnessedOccurrenceCost.lean`, for any declared calculus `(M, pair)`, `PEqualsNP M pair` holds precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`, `0` axioms `[]`). Holding run charge fixed at exact output length on every run (`SameRunChargeAsOutputLength`), `fnModel` (`Word -> Word`) has `InP` and `NP` both equivalent to `Nonempty (DecidablePred L)` (`fnModel_inP_iff_decidablePred`, `fnModel_np_iff_decidablePred`, `0 Classical.choice`, retaining distinct occurrences and opposite verdicts) and satisfies `PEqualsNP`, whereas the bounded-query diagonal-oracle model `oOutLenModel diagOracle` satisfies all four `PolyTimeClasses` structures with the same output-length charge and same `tpair` yet places `searchLang diagOracle` in `NP` (`1` oracle query when `y` is supplied) and outside `P` (`grammar_vs_output_length_charge_separation`). On `SmallestSharedFirstEnd`, a section exists (`section_exists_on_shared_first_end`, `[]`) while no deterministic section respects record-exchange `swap` (`shared_first_end_two_targets`, `fano_two_witness_shared_first_end`, `[]`), separating lift recognition from symmetry-respecting lift selection.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-191`, `DER-44977`, and `DER-44981` feed this derivation. It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `oOutLenModel diagOracle` shares exact output-length run charge (`SameRunChargeAsOutputLength`), `tpair`, and all four `PolyTimeClasses` structures with `fnModel`, yet `¬ PEqualsNP (oOutLenModel diagOracle) tpair` while `PEqualsNP fnModel tpair`; on `minimalBoolSharedFirstEnd`, two sections exist while zero sections commute with `Bool.not`. obstructs: Attributing `fnModel_PEqualsNP` to output-length run charge alone rather than admitted program grammar, or conflating failure of a swap-respecting section with computational hardness of deciding lift existence after second-end erasure.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/WitnessedOccurrenceCost.lean) · [Lean receipt](evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/WitnessedOccurrenceCost.lean` (21 public theorems, all within `[propext, Quot.sound]`, 10 with `0` axioms `[]`, zero `Classical.choice`, zero `sorryAx`):

- **Axiom-free second-end erasure equivalence (`accepted_pair_settles_first_end`, `eraseRelSecondEnd_in_NP`, `pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`, all `[]`):** Unfolding `InP`, `NP`, and `PEqualsNP` directly gives `PEqualsNP M pair ↔ ∀ R, PolyCheckableRel M pair R → ∀ c k, InP M (EraseRelSecondEnd c k R)` with zero axioms.
- **Admitted grammar vs output-length run charge (`fnModel_inP_iff_decidablePred`, `fnModel_np_iff_decidablePred`, `fnModel_retains_distinct_occurrences_and_opposite_verdicts`, `oOutLenModel`, `querySameLen_single_query_on_supplied_second_end`, `searchLang_in_NP_outLen`, `no_oprog_decides_diag_outLen`, `diag_outLen_not_PEqualsNP`, `grammar_vs_output_length_charge_separation`):** Both `fnModel` and `oOutLenModel diagOracle` charge `(out e w).length` on every run over `tpair` and satisfy `CostModel`, `PairLen`, `Projection`, and `PairTransport`, yet `fnModel` collapses `InP` and `NP` to `Nonempty (DecidablePred L)` while `oOutLenModel diagOracle` keeps `searchLang diagOracle ∈ NP \ P`.
- **Shared-first-end two-target symmetry (`section_exists_on_shared_first_end`, `no_section_on_two_fibre_respects_swap`, `no_section_respects_swap`, `no_section_fixed_by_swap`, `shared_first_end_two_targets`, `fano_two_witness_shared_first_end`, all `[]`):** Two occurrences sharing `fst o0 = fst o1` (`o0 ≠ o1`) exchanged by `swap` fixing `fst` admit a section while admitting no `swap`-respecting section.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.WitnessedOccurrenceCost` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json` (21 theorems, 10 at `[]`, remaining 11 within `[propext, Quot.sound]`).
- **Open:** Identifying which concrete local maps preserve `InP` decidability after second-end erasure on `StandardTapeClasses` (`DER-16233`, discharging `OWE-54` and `OWE-62`), and unbounded-loop oracle tape relativization; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
