---
id: "DER-44987"
code: "COMP-ORACLE-TAPE-BGS"
title: "oracle_tape_bgs"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-16220"
  - "DER-16233"
  - "DER-44981"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.OracleTapeBGS"
lean_theorems:
  - "otmSeg_trans"
  - "otmSeg_to_run"
  - "otmTrace_steps_le"
  - "otmRun_trace"
  - "otmTrace_agree"
  - "embed_step_none"
  - "embed_step_some"
  - "embed_run"
  - "liftCfg_ready"
  - "standardP_subset_oracleP"
  - "standardNP_subset_oracleNP"
  - "eraseEmpty_step_none"
  - "eraseEmpty_step_some"
  - "eraseEmpty_run"
  - "dropOracle_otmInit"
  - "oracleP_empty_iff_standardP"
  - "oracleNP_empty_iff_standardNP"
  - "oraclePEqualsNP_empty_iff"
  - "headD_replicate_none"
  - "tail_replicate_none"
  - "headD_map_some_cons"
  - "tail_map_some_cons"
  - "rewindLeft_seg"
  - "scanRight_seg"
  - "copyY_seg"
  - "split_snoc"
  - "matchActiveFuel_eq"
  - "dropLast_append_singleton"
  - "matchActive_nil"
  - "matchActive_singleton"
  - "matchActive_tf"
  - "matchActive_ft"
  - "matchActive_ff"
  - "matchActive_tt"
  - "matchActive_tf_cons"
  - "matchActive_step_eq"
  - "phase2_run"
  - "allDoubledPairs_dbl_true"
  - "allDoubledPairs_dropLast"
  - "matchActive_of_allDoubledPairs"
  - "matchActive_tpair"
  - "scanX_run"
  - "searchVerifier_in_OracleP"
  - "searchLang_in_OracleNP"
  - "pairPos_pos"
  - "decode_encodeNatList"
  - "tabulate_length"
  - "getD_append_left"
  - "getD_append_right"
  - "tabulate_getD"
  - "decode_encodeInstr"
  - "decodeAccept_encodeAccept"
  - "decodeProg_encodeProg"
  - "decodeSpec_encodeSpec"
  - "prev_lt_diagLength"
  - "poly_lt_two_pow_diagLength"
  - "otmMaxQueryLen_ge_base"
  - "otmMaxQueryLen_ge_mem"
  - "bgsStep_fst"
  - "bgsStage_succ"
  - "bgsStage_len_lt_succ"
  - "bgsStage_len_mono"
  - "bgsStage_len_gt_index"
  - "bgsStage_pos_subset"
  - "bgsStage_new_ge"
  - "bgsStage_pos_lt_bound"
  - "bgsStage_stable_below"
  - "bgsOracle_eq_stage"
  - "no_otm_decides_bgs"
  - "bgs_separating_oracle"
  - "otmTrace_query_len_bound"
  - "otmTrace_init_query_len_lt"
  - "encode_decodeWord"
  - "mem_wordsOfLen_iff"
  - "mem_wordsUpTo_iff"
  - "decodeNPSpec_encodeNPSpec"
  - "verifier_budget_le_npStepBound"
  - "collapseQueryWord_len_gt"
  - "list_any_congr"
  - "bgsCollapseFuel_stabilize"
  - "bgsCollapseOracle_query"
  - "cleanQuery_sim_seg"
  - "cleanQuery_copy_seg"
  - "oracleP_of_cleanQuery"
  - "pushWord0_done"
  - "collapseQueryRoutine_done"
  - "collapseQueryClean_out"
  - "collapseQueryClean_poly"
  - "collapseQueryClean_out_len"
  - "polyBounded_pow_nat"
  - "npStepBound_poly"
  - "bgs_collapsing_oracle"
  - "bgs_full_relativization"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44987: Unbounded-Loop Oracle-Tape Extension of `StandardTapeClasses` and Full Two-Sided Baker–Gill–Solovay Relativization

- **Statement** Extends `Computation.StandardTapeClasses` (`DER-16233`) with an explicit write-and-query oracle tape (`OTMInstr`, `OTMProgram`, `OTMConfig`, `otmStep`, `OTMRun`, `OracleDecider`, `OracleP`, `OracleNP`, `OraclePEqualsNP`) permitting arbitrary unbounded loops and adaptive polynomial-time oracle queries, and mechanizes **both** directions of Baker–Gill–Solovay (1975): (1) conservative extension and exact equivalence at the empty oracle `O = fun _ => false` (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`); (2) an explicit 20-state one-head oracle Turing machine `searchVerifier` placing `oracleSearchLang O ∈ OracleNP O` for every `O` (`matchActive_tpair`, `searchVerifier_in_OracleP`, `searchLang_in_OracleNP`); (3) total Gödel coding `encodeSpec`/`decodeSpec` and computable stage-diagonalizing oracle `bgsOracle` establishing `¬ OraclePEqualsNP bgsOracle` (`no_otm_decides_bgs`, `bgs_separating_oracle`); and (4) strict query-length bound `q.length < T` (`otmTrace_init_query_len_lt`), fuel-stabilized length-padded bounded-halting oracle `bgsCollapseOracle` (`bgsCollapseFuel_stabilize`, `bgsCollapseOracle_query`), polynomial-time padded-query compiler `collapseQueryClean` via `UnaryWitnessBudget.prepare` (`DER-16220`) + `cleanQueryProg` (`oracleP_of_cleanQuery`), and `bgs_collapsing_oracle : OraclePEqualsNP bgsCollapseOracle`, yielding `bgs_full_relativization : (∃ B, ¬ OraclePEqualsNP B) ∧ (∃ A, OraclePEqualsNP A)`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Upgrades `DER-44981` directly onto `StandardTapeClasses` (`DER-16233`) and `UnaryWitnessBudget` (`DER-16220`) with full two-sided Baker–Gill–Solovay relativization on unbounded-loop single-tape oracle Turing machines, discharging `WDE-15` and its collapsing companion. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `bgsOracle` exhibits a computable oracle with `¬ OraclePEqualsNP bgsOracle`, while `bgsCollapseOracle` exhibits a computable oracle over the same machine model with `OraclePEqualsNP bgsCollapseOracle` (`bgs_full_relativization`), and `oraclePEqualsNP_empty_iff` binds `OraclePEqualsNP (fun _ => false)` to `StandardNP ⊆ StandardP`. obstructs: Any purely relativizing argument (one whose inference steps remain valid under arbitrary oracle-tape extension) for either `StandardP = StandardNP` (`refuted by bgsOracle`) or `StandardP ≠ StandardNP` (`refuted by bgsCollapseOracle`); unrelativized `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/OracleTapeBGS.lean) · [Lean receipt](evidence/lean_receipts/computation_oracle_tape_bgs_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/OracleTapeBGS.lean` (37 public theorems, 93 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Oracle-tape machine semantics and query locality (`otmSeg_trans`, `otmSeg_to_run`, `otmTrace_steps_le`, `otmRun_trace`, `otmTrace_agree`, `otmTrace_query_len_bound`, `otmTrace_init_query_len_lt`).**
2. **Exact conservative equivalence with `StandardTapeClasses` (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`).**
3. **20-state quadratic-time verifier & separating oracle (`matchActive_tpair`, `searchVerifier_in_OracleP`, `searchLang_in_OracleNP`, `decodeSpec_encodeSpec`, `poly_lt_two_pow_diagLength`, `bgsOracle_eq_stage`, `no_otm_decides_bgs`, `bgs_separating_oracle`).**
4. **Length-padded collapsing oracle & two-sided BGS theorem (`encode_decodeWord`, `mem_wordsUpTo_iff`, `decodeNPSpec_encodeNPSpec`, `bgsCollapseFuel_stabilize`, `bgsCollapseOracle_query`, `oracleP_of_cleanQuery`, `collapseQueryClean_out`, `collapseQueryClean_poly`, `collapseQueryClean_out_len`, `bgs_collapsing_oracle`, `bgs_full_relativization`):** Uses `q.length < T < |collapseQueryWord|` to make `bgsCollapseOracle` total by fuel recursion without `WellFounded` or `Classical.choice`, and constructs a single-query polynomial-time decider for every `OracleNP bgsCollapseOracle` language.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.OracleTapeBGS` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json` (`93` theorems checked, `[propext, Quot.sound]`).
- **Open:** Unrelativized `StandardP` vs `StandardNP` (`OWE-51`) requires non-relativizing (and non-algebrizing) structure and stays `OPEN_PROOF_OBLIGATION`.
