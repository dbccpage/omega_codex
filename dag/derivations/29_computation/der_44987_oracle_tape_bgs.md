---
id: "DER-44987"
code: "COMP-ORACLE-TAPE-BGS"
title: "oracle_tape_bgs"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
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
  - "standardP_subset_oracleP"
  - "standardNP_subset_oracleNP"
  - "oracleP_empty_iff_standardP"
  - "oracleNP_empty_iff_standardNP"
  - "oraclePEqualsNP_empty_iff"
  - "matchActive_tpair"
  - "searchVerifier_in_OracleP"
  - "searchLang_in_OracleNP"
  - "decode_encodeNatList"
  - "decode_encodeInstr"
  - "decodeSpec_encodeSpec"
  - "prev_lt_diagLength"
  - "poly_lt_two_pow_diagLength"
  - "bgsOracle_eq_stage"
  - "no_otm_decides_bgs"
  - "bgs_separating_oracle"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44987: Unbounded-Loop Oracle-Tape Extension of `StandardTapeClasses` and Baker–Gill–Solovay Separating Oracle

- **Statement** Extends `Computation.StandardTapeClasses` (`DER-16233`) with an explicit write-and-query oracle tape (`OTMInstr`, `OTMProgram`, `OTMConfig`, `otmStep`, `OTMRun`, `OracleDecider`, `OracleP`, `OracleNP`, `OraclePEqualsNP`) permitting arbitrary unbounded loops and adaptive polynomial-time oracle queries: (1) establishes conservative extension and exact equivalence at the empty oracle `O = fun _ => false` (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`); (2) constructs an explicit 20-state one-head oracle Turing machine `searchVerifier` deciding the `tpair`-encoded witness verification language for `oracleSearchLang O x := ∃ y, y.length = x.length ∧ O y = true` in quadratic time `≤ 5 * (|w| + 1)² + 4 * |w| + 4`, placing `oracleSearchLang O ∈ OracleNP O` for every oracle `O` (`matchActive_tpair`, `searchVerifier_in_OracleP`, `searchLang_in_OracleNP`); and (3) constructs an explicit total Gödel coding/decoding `encodeSpec`/`decodeSpec` of all oracle-TM decider specifications `(n, p, start, accept, c, d)` (`decode_encodeNatList`, `decode_encodeInstr`, `decodeSpec_encodeSpec`), chooses diagonalization lengths satisfying `c * (L + 1)^d < 2^L` (`prev_lt_diagLength`, `poly_lt_two_pow_diagLength`), and defines a computable stage-diagonalizing oracle `bgsOracle` (`bgsOracle_eq_stage`) such that no polynomial-time unbounded-loop oracle Turing machine decides `oracleSearchLang bgsOracle` (`no_otm_decides_bgs`), yielding the constructive relativized separation `∃ B, OracleNP B (oracleSearchLang B) ∧ ¬ OracleP B (oracleSearchLang B) ∧ ¬ OraclePEqualsNP B` (`bgs_separating_oracle`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Upgrades `DER-44981` (bounded-query static-budget AST `OProg` over abstract `PolyTimeClasses`) directly onto `StandardTapeClasses` (`DER-16233`) with full unbounded-loop single-tape oracle Turing machines, discharging claim `WDE-15`. Motivates a bridge to `OWE-51` by exhibiting an oracle that refutes any equality argument claiming to hold for every oracle. The converse obstruction to an oracle-independent separation would require a collapsing oracle. That construction remains open here.
- **Counterexamples / Excluded Scope** countermodel: `bgsOracle` exhibits a computable oracle relative to which `OracleP B ≠ OracleNP B`, whereas `oraclePEqualsNP_empty_iff` binds `OraclePEqualsNP (fun _ => false)` directly to `StandardNP ⊆ StandardP`. obstructs: The Baker–Gill–Solovay separation establishes the relativizing `≠` side (`¬ OraclePEqualsNP bgsOracle`) for unbounded-loop oracle Turing machines; it does not construct a collapsing PSPACE-complete oracle `A` with `OraclePEqualsNP A` inside this module and does not resolve unrelativized `StandardNP ⊆ StandardP` (`OWE-51`).
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/OracleTapeBGS.lean) · [Lean receipt](evidence/lean_receipts/computation_oracle_tape_bgs_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/OracleTapeBGS.lean` (21 public theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Oracle-tape machine semantics and query locality (`otmSeg_trans`, `otmSeg_to_run`, `otmTrace_steps_le`, `otmRun_trace`, `otmTrace_agree`):** Extends `StandardTapeClasses.Config n` with an explicit `oracle : Word` buffer (`writeOracle`, `clearOracle`, `query`), deterministic fuel-bounded trace `otmTrace` logging every queried word, and exact agreement under any two oracles matching on the logged queries.
2. **Exact conservative equivalence with `StandardTapeClasses` (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`):** Shows `OracleP (fun _ => false) ↔ StandardP`, `OracleNP (fun _ => false) ↔ StandardNP`, and `OraclePEqualsNP (fun _ => false) ↔ (∀ lang, StandardNP lang → StandardP lang)` by embedding `Program n` into `OTMProgram n` and erasing empty-oracle instructions.
3. **20-state quadratic-time verifier (`matchActive_tpair`, `searchVerifier_in_OracleP`, `searchLang_in_OracleNP`):** Explicitly checks `tpair x y = dbl x ++ [true, false] ++ y`, copies `y` onto the oracle tape, runs a ping-pong length-matching loop verified via fuel-driven `matchActiveFuel` (zero well-founded recursion, zero `Classical.choice`), and queries `O y`.
4. **Total specification coding and constructive BGS diagonalization (`decode_encodeNatList`, `decode_encodeInstr`, `decodeSpec_encodeSpec`, `prev_lt_diagLength`, `poly_lt_two_pow_diagLength`, `bgsOracle_eq_stage`, `no_otm_decides_bgs`, `bgs_separating_oracle`):** Encodes arbitrary `(n, p, start, accept, c, d)` specs via Cantor pairing, picks a fresh length `L` with `c * (L + 1)^d < 2^L`, simulates `otmTrace` for `c * (L + 1)^d` steps on `0^L`, and inserts the first unqueried length-`L` witness via `firstUnqueried_some` (`DER-44981`) whenever the decider rejects.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.OracleTapeBGS` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json` (21 theorems, `[propext, Quot.sound]`).
- **Open:** Mechanizing the companion collapsing oracle `A` (`OraclePEqualsNP A`, e.g., a clocked PSPACE-complete halting oracle) inside `OracleTapeBGS` remains a natural next check; unrelativized `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
