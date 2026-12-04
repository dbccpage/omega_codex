---
id: "DER-44986"
code: "COMP-LINEAR-MACHINE-COMPILER"
title: "linear_machine_compiler"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-16200"
  - "DER-44977"
  - "DER-44982"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.LinearMachineCompiler"
lean_theorems:
  - "mem_allFinLinVars"
  - "allFinLinVars_length"
  - "refEqClauses_distinct"
  - "refEqClauses_iff"
  - "chainDistinct_length"
  - "chainDistinct_distinct"
  - "topClauseDistinct_distinct"
  - "le_maxClauseLen"
  - "cnfToDistinctSigned_distinct"
  - "sum_finRange_clause_len"
  - "flatMap_length_sum"
  - "cnfToDistinctSigned_length"
  - "evalSignedLit_eq_val"
  - "mixedBit_or_gate"
  - "mixedBit_prop_bit"
  - "cnfToDistinctSigned_iff"
  - "compileLinear_length"
  - "cnfToLinearMonotone_strictlyLinear"
  - "cnfToLinearMonotone_iff"
  - "cnfToLinearMonotone_length"
  - "mem_allBoundedTableauVars"
  - "allBoundedTableauVars_length"
  - "append_models_local"
  - "flatMap_models_local"
  - "boundedFormula_iff"
  - "boundedFormula_size"
  - "local_machine_to_strictly_linear_monotone"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44986: Strictly 3-Uniform Linear Monotone Compiler Directly on `LocalTableau.Machine`

- **Statement** Closes the linearity gap left by `DER-44977` (whose pipeline via `SATGraphGadgets.cnf_to_nae` retained repeated-port clauses such as `(flag, bot, bot)`): (1) introduces a finite carrier `FinLinWire V C M` with three distinct constant reference wires `ref0`, `ref1`, `ref2` forced to agree by 4 distinct-variable signed NAE-3 clauses (`refEqClauses_distinct`, `refEqClauses_iff`) and splits every CNF clause of width `0, 1, 2, 3+` into distinct-variable signed NAE-3 clauses with no repeated variable in any triple (`chainDistinct_distinct`, `topClauseDistinct_distinct`, `cnfToDistinctSigned_distinct`, `cnfToDistinctSigned_length`, `cnfToDistinctSigned_iff`); (2) pipes the resulting distinct-variable signed system through `compileLinear` from `DER-44982` (`ag23TenPatch` variable-occurrence copy chains) to produce a pure monotone `AllMixed` hypergraph that is **strictly 3-uniform and strictly linear** (`StrictlyLinear`: 3 distinct ports per triple and at most 1 shared port between any two distinct triples), equisatisfiable with the input CNF, and of exact report count `10 * (|baseVars| + C * M + 3) * (4 + C + Σ|c|) + (4 + C + Σ|c|)` (`compileLinear_length`, `cnfToLinearMonotone_strictlyLinear`, `cnfToLinearMonotone_iff`, `cnfToLinearMonotone_length`); and (3) replaces `LocalTableau`'s unbounded `Nat` time index with the exact finite carrier `BoundedTableauVar w t` (`(t + 1) * w + t` base variables, `boundedFormula_iff`, `boundedFormula_size`) to compile EVERY clocked nondeterministic `LocalTableau.Machine w`, start state `s`, and clock `t` directly into a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph `compileMachineLinear m s t` (`local_machine_to_strictly_linear_monotone`), with clause count `≤ w + t * (w * 2^(k + 1)) + 1` and max clause width `≤ k + 2` for tap arity `≤ k`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Uses `LocalTableau.Machine` (`DER-16200`), `AllMixed` (`DER-44977`), and `StrictlyLinear` / `compileLinear` (`DER-44982`) to replace the repeated-port machine reduction of `DER-44977` with a strictly linear occurrence-copy reduction, and feeds `DER-44991`. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `DER-44977` via `SATGraphGadgets.cnf_to_nae` emitted repeated-port triples `(flag, bot, bot)`, which violated strict 3-uniformity; in `FinLinWire V C M`, allocating uniform max-width flags leaves `U = Σ_c (M - |c|)` unused flags that multiply satisfiable model counts by `2^U` (`finLinWire_unused_flag_doubles_witness` in `DER-44991`: `4 = 2^1 * 2` on `(y ∨ ¬x) ∧ x`). obstructs: Treating `cnfToLinearMonotone` as `#P`-parsimonious without removing both Tseitin split-gate slack and the `2^U` unused-flag factor (`DER-44991` supplies the `U = 0` sparse counting upgrade), or claiming minimum hypergraph size; `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/LinearMachineCompiler.lean) · [Lean receipt](evidence/lean_receipts/computation_linear_machine_compiler_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/LinearMachineCompiler.lean` (20 public theorems, 27 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Distinct-variable CNF-to-signed-NAE-3 compiler (`mem_allFinLinVars`, `allFinLinVars_length`, `refEqClauses_distinct`, `refEqClauses_iff`, `chainDistinct_length`, `chainDistinct_distinct`, `topClauseDistinct_distinct`, `le_maxClauseLen`, `cnfToDistinctSigned_distinct`, `cnfToDistinctSigned_length`, `cnfToDistinctSigned_iff`):** Replaces the single repeated reference wire `bot` of `SATGraphGadgets.cnf_to_nae` with three distinct reference wires `ref0, ref1, ref2` pinned together by 4 signed NAE-3 clauses, handling empty, unit, binary, and arbitrary-width clauses without repeating any variable inside any triple.
2. **Occurrence-copy linear monotone compilation (`compileLinear_length`, `cnfToLinearMonotone_strictlyLinear`, `cnfToLinearMonotone_iff`, `cnfToLinearMonotone_length`):** Composes `cnfToDistinctSigned` with `DER-44982`'s `compileLinear` (`ag23TenPatch` variable chains), certifying strict 3-uniform linearity (`StrictlyLinear`), equisatisfiability, and the exact closed-form report length.
3. **Finite-carrier `LocalTableau.Machine` compilation (`mem_allBoundedTableauVars`, `allBoundedTableauVars_length`, `boundedFormula_iff`, `boundedFormula_size`, `local_machine_to_strictly_linear_monotone`):** Bounds the tableau carrier to `BoundedTableauVar w t` (`(t + 1) * w + t` variables) and compiles any clocked `LocalTableau.Machine w` directly into `compileMachineLinear m s t` with explicit polynomial bounds in `(w, t)` at fixed tap arity `k`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.LinearMachineCompiler` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_linear_machine_compiler_verification.json` (`27` theorems checked, `[propext, Quot.sound]`).
- **Open:** Sparse `O(|V| + Σ|c|)` symmetry-normalized `#P` counting compilation (`U = 0`, `halfCount = #F`, `unpinned = 2 · #F`) is mechanized in `DER-44991`; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
