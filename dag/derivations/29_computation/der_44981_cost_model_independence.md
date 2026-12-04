---
id: "DER-44981"
code: "COMP-COST-MODEL-INDEPENDENCE-BOUNDED-ORACLE"
title: "cost_model_independence_bounded_oracle"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-191"
  - "DER-44980"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.CostModelIndependence"
lean_theorems:
  - "factor2_pairPos"
  - "fst_factor2_lt"
  - "snd_factor2_lt"
  - "decode_encodeWord"
  - "evalWithLog_size_law"
  - "queries_le_budget"
  - "evalWithLog_agree"
  - "searchLang_in_NP"
  - "pairPos_pos"
  - "decode_encodeOProg"
  - "allBitsHead_card"
  - "filter_beq_nil_of_not_mem"
  - "filter_beq_nodup_le_one"
  - "filter_contains_le"
  - "filter_compl_sum"
  - "firstUnqueried_some"
  - "maxQueryLen_ge_base"
  - "maxQueryLen_ge_mem"
  - "stage_succ"
  - "stage_len_lt_succ"
  - "stage_len_mono"
  - "stage_len_gt_index"
  - "stage_pos_subset"
  - "stage_pos_mono"
  - "stage_new_ge"
  - "stage_pos_lt_bound"
  - "stage_stable_below"
  - "diagOracle_eq_stage"
  - "no_oprog_decides_diag"
  - "searchLang_not_in_P_diag"
  - "diag_not_PEqualsNP"
  - "pequalsnp_independent_of_costmodel_laws"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44981: Cost-Model Independence of `PEqualsNP` via a Constructive Bounded-Query Oracle Algebra

- **Statement** Paired with `fnModel_PEqualsNP` (`DER-191`), the proposition `PEqualsNP M pair` is independent of the four declared `PolyTimeClasses` structures (`CostModel`, `PairLen`, `Projection`, `PairTransport`). A finite-AST adaptive bounded-query oracle algebra `OProg` with an explicit computable stage-diagonalizing oracle `diagOracle` instantiates all four structures while placing `searchLang diagOracle` in `NP` and outside `P` (`diag_not_PEqualsNP`, `pequalsnp_independent_of_costmodel_laws`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-191` and `DER-44980` feed this derivation. It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `oModel diagOracle` satisfies `CostModel`, `PairLen`, `Projection`, and `PairTransport` with `¬ PEqualsNP (oModel diagOracle) tpair`, opposing `fnModel_PEqualsNP` (`DER-191`). obstructs: Any argument using only the abstract `PolyTimeClasses` laws cannot decide `PEqualsNP`; this uses a bounded-query-per-program oracle algebra and is not a full unbounded-loop oracle Turing-machine Baker–Gill–Solovay theorem on `StandardTapeClasses`.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/CostModelIndependence.lean) · [Lean receipt](evidence/lean_receipts/computation_cost_model_independence_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/CostModelIndependence.lean` (23 public theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Adaptive bounded-query oracle algebra (`OProg`, `evalWithLog_size_law`, `queries_le_budget`, `evalWithLog_agree`):** Every `p : OProg` satisfies the `CostModel` size law, issues at most `queryBudget p` oracle queries, and depends only on oracle answers at queried strings. Every `oModel O` instantiates `CostModel`, `Projection`, and `PairTransport` over `tpair`.
- **NP membership (`searchLang_in_NP`):** `searchLang O x := ∃ y, y.length = x.length ∧ O y = true` lies in `NP (oModel O) tpair` via `.querySameLen` (1 oracle query, linear step cost).
- **Constructive diagonalization (`decode_encodeOProg`, `firstUnqueried_some`, `diagOracle_eq_stage`, `no_oprog_decides_diag`, `diag_not_PEqualsNP`, `pequalsnp_independent_of_costmodel_laws`):** Total coding/decoding and length-separated stage diagonalization construct a computable oracle `diagOracle` defeating every `p : OProg` at any cost, separating `P` from `NP` inside `oModel diagOracle`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.CostModelIndependence` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_cost_model_independence_verification.json` (23 theorems, `[propext, Quot.sound]`).
- **Open:** Full unbounded-loop oracle Turing-machine separation over `StandardTapeClasses` (`DER-16233`) remains a separate follow-up; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
