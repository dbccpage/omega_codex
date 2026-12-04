---
id: "DER-44991"
code: "COMP-SPARSE-COUNTING-COMPILER"
title: "sparse_counting_compiler"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-16200"
  - "DER-44980"
  - "DER-44982"
  - "DER-44986"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.SparseCountingCompiler"
lean_theorems:
  - "nodup_filter"
  - "updFn_self"
  - "updFn_ne"
  - "allAssigns_outside_false"
  - "mem_allAssigns_of_supp"
  - "mem_allAssigns_total"
  - "nodup_map_on"
  - "allAssigns_nodup"
  - "eraseFirstBy_spec"
  - "nodup_length_le_of_eqb"
  - "filter_length_eq_of_bij_eqb"
  - "filter_length_eq_two_mul_of_pole_bij"
  - "fnEqOn_iff_on_supp"
  - "checkMono_iff_allMixed"
  - "mixedBit_xor_pole"
  - "unpinned_count_even_on_nonempty"
  - "unpinned_count_empty_le_one"
  - "x_or_y_three_models_unpinned_impossible"
  - "finLinWire_unused_flag_doubles_witness"
  - "mem_allSparseWires"
  - "flatMap_length_sum_local"
  - "sum_finRange_clause_exact"
  - "allSparseWires_length"
  - "nodup_flatMap_disjoint"
  - "allSparseWires_nodup"
  - "sparseRefEqClauses_distinct"
  - "sparseRefEqClauses_iff"
  - "sparseClauseDetClauses_distinct"
  - "sparseClauseDetClauses_length"
  - "take_succ_any"
  - "evalSignedLit_input_eq_xor"
  - "relOr3_xor_pole"
  - "sparseClauseDetClauses_iff"
  - "cnfToSparseDetSigned_distinct"
  - "cnfToSparseDetSigned_length"
  - "cnfToSparseDetSigned_iff"
  - "occIndices_nodup"
  - "mem_occIndices_iff"
  - "findPos_get"
  - "occRank_inj"
  - "link_inj_same_var"
  - "mem_allSparseChainPorts"
  - "allSparseChainPorts_nodup"
  - "sparseChainPortMap_injective"
  - "clauseUses_v1"
  - "clauseUses_v2"
  - "clauseUses_v3"
  - "mem_sparseBlock_portVar"
  - "compileLinearSparse_strictlyLinear"
  - "occIndices_length_eq_count"
  - "compileLinearSparse_length"
  - "compileLinearSparse_allMixed_iff"
  - "sparse_counting_compiler_main"
  - "or2Formula_sparse_counts"
  - "allBoundedTableauVars_nodup"
  - "local_machine_sparse_counting"
  - "eth_linear_vs_quadratic_exponent_transfer"
  - "encodePosBin_length_le"
  - "encodeReportBin_length_le"
  - "encodeHypergraphBin_length_le"
  - "encodeReportBin_unit_example"
  - "verifyColoringLinear_spec"
  - "clock_value_vs_bitlength"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44991: Sparse Symmetry-Normalized `#P` Counting Compiler and Encoded Runtime Accounting

- **Statement** In `lean4/Computation/SparseCountingCompiler.lean`, establishes exact symmetry-normalized model-count compilation from arbitrary CNF formulas and clocked `LocalTableau.Machine` instances into sparse, strictly 3-uniform, strictly linear pure monotone witnessed-difference hypergraphs, paired with explicit obstruction countermodels and binary bit-length / linear-pass verification accounting: (1) **Parity and unused-flag obstructions to raw unpinned `×1` compilation:** on any nonempty finite port carrier, unpinned pure monotone model counts equal `2 * pinnedModelCountOn` (`unpinned_count_even_on_nonempty`), while the empty carrier has count `≤ 1` (`unpinned_count_empty_le_one`), ruling out raw unpinned count `3` for `x ∨ y` (`x_or_y_three_models_unpinned_impossible`); moreover, uniform max-width `FinLinWire` (`DER-44986`) allocates `U = Σ_c (M - |c|)` unused flags that multiply satisfiable counts by `2^U`, witnessed on `(y ∨ ¬x) ∧ x` (`#F = 1`, `FinLinWire` count `4 = 2^1 * 2` vs `SparseWire` count `2`, `finLinWire_unused_flag_doubles_witness`); (2) **Prefix-OR deterministic `SparseWire` (`U = 0`) & occurrence-sized `compileLinearSparse`:** allocating one deterministic prefix-OR flag `.flag cIdx s` per literal position `s < |c|` in every clause (`|W| = |V| + Σ_c |c| + 3`, `allSparseWires_length`, `U = 0` unused padding flags) via `cnfToSparseDetSigned` (`≤ 4 + |f| + 3 * Σ|c|` clauses) and chaining `ag23TenPatch` equality blocks only along actual wire occurrences (`compileLinearSparse` / `cnfToSparseLinearMonotone`) yields `31 * cs.length ≤ 31 * (4 + |f| + 3 * Σ|c|)` reports (`compileLinearSparse_length`, `O(|V| + Σ|c|)` rather than quadratic `O(|V| · |cs|)`), strict 3-uniform linearity (`compileLinearSparse_strictlyLinear`), exact `×1` pinned bijection `pinnedSparseModelCount vars f = cnfModelCount vars f`, and exact unpinned identity `unpinnedSparseModelCount vars f = 2 * cnfModelCount vars f` (`sparse_counting_compiler_main`, instantiated on `x ∨ y` as `3` and `6` in `or2Formula_sparse_counts` and lifted to `LocalTableau.Machine` branch witnesses in `local_machine_sparse_counting`); and (3) **Elementary size/exponent scaling & encoded runtime accounting:** `eth_linear_vs_quadratic_exponent_transfer` establishes the elementary arithmetic inequality `M ≤ C * n → 2 ^ (M / C) ≤ 2 ^ n` beside `(n * n) / n ≤ n` (illustrating linear vs quadratic size scaling without quantifying algorithms or ETH), bit-doubled port coding bounds each report by `≤ 6 * d + 6` bits whenever `port + 1 < 2 ^ d` (`encodeReportBin_length_le`) and `m` reports by `≤ m * (6 * d + 6)` bits (`encodeHypergraphBin_length_le`, `O(m log N)` at `d = ⌈log₂(N + 1)⌉`, verified at `16 ≤ 18` bits on `⟨0, 1, 2⟩` for `N = 3, d = 2` in `encodeReportBin_unit_example`), `verifyColoringLinear` checks any candidate coloring in `|rs|` report steps (`verifyColoringLinear_spec`), and `clock_value_vs_bitlength` separates unary clock magnitude `t` (`2^k`) from binary clock bit-length (`k + 1`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Upgrades `LinearMachineCompiler` (`DER-44986`) from quadratic-size equisatisfiability to linear-size (`O(|V| + Σ|c|)`) symmetry-normalized `#P`-parsimonious counting (`pinned = #F`, `unpinned = 2 · #F`), building on `ErasureCountingAndBarriers` (`DER-44980`), `ParsimoniousPatchAlgebra` (`DER-44982`), and `LocalTableau` (`DER-16200`). Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `x_or_y_three_models_unpinned_impossible` refutes raw unpinned `×1` monotone NAE realization of `x ∨ y` (`#F = 3`) because nonempty carriers have even model counts and empty carriers have `≤ 1`; `finLinWire_unused_flag_doubles_witness` exhibits pure `2^U` doubling (`4` vs `2`) from a single unused flag on `(y ∨ ¬x) ∧ x`; `encodeReportBin_unit_example` records `4 + 6 + 6 = 16` bits on `⟨0, 1, 2⟩` (`N = 3, d = 2`, bound `18`); `clock_value_vs_bitlength` exhibits `t = 2^k` (`k + 1` bits vs `2^k` steps). obstructs: Claiming raw unpinned `×1` `#P` compilation without reference-pole pinning or global-complement quotienting, claiming parsimony for uniform max-width `FinLinWire` without removing unused flags, treating `eth_linear_vs_quadratic_exponent_transfer` as a formalized complexity-theoretic ETH reduction theorem rather than arithmetic exponent scaling, or reading polynomial size in `t` as polynomial in `log t` when clocks are supplied in binary; `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/SparseCountingCompiler.lean) · [Lean receipt](evidence/lean_receipts/computation_sparse_counting_compiler_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/SparseCountingCompiler.lean` (`41` public theorems, `63` total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Choice-free finite bijection counting & parity/flag countermodels (`allAssigns_*`, `filter_length_eq_of_bij_eqb`, `filter_length_eq_two_mul_of_pole_bij`, `unpinned_count_even_on_nonempty`, `unpinned_count_empty_le_one`, `x_or_y_three_models_unpinned_impossible`, `finLinWire_unused_flag_doubles_witness`).**
2. **Prefix-OR deterministic CNF compiler & sparse occurrence chains (`SparseWire`, `allSparseWires_length`, `sparseRefEqClauses_iff`, `sparseClauseDetClauses_iff`, `cnfToSparseDetSigned_iff`, `SparseChainPort`, `compileLinearSparse_*`, `cnfToSparseLinearMonotone`, `sparse_counting_compiler_main`, `or2Formula_sparse_counts`, `local_machine_sparse_counting`):** Allocates one prefix-OR flag per literal position (`|W| = |V| + Σ|c| + 3`, `U = 0` unused padding flags), builds occurrence-indexed `ag23TenPatch` chains of exact length `31 * cs.length`, and establishes `pinnedSparseModelCount = #F` and `unpinnedSparseModelCount = 2 * #F`.
3. **Arithmetic exponent scaling & binary encoding / clock accounting (`eth_linear_vs_quadratic_exponent_transfer`, `encodePosBin_length_le`, `encodeReportBin_length_le`, `encodeHypergraphBin_length_le`, `encodeReportBin_unit_example`, `verifyColoringLinear_spec`, `clock_value_vs_bitlength`):** Establishes arithmetic size/exponent scaling (`2^(M/C) ≤ 2^n` for `M ≤ C * n`), `≤ m * (6 * d + 6)` binary hypergraph bit-length when all `port + 1 < 2 ^ d` (`m * (6 * ⌈log₂(N + 1)⌉ + 6)` for ports `< N`), `|rs|`-step array-backed coloring verification, and unary vs binary clock bit-length separation.

## §2. Verification and Open Scope

- **Lean 4.33.0 build & end-to-end Python check:** `lake build Computation.SparseCountingCompiler` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json` (`63` theorems checked, `[propext, Quot.sound]`); `review_bridges_check.py` compiles `x ∨ y` (`271` ports, `341` reports) and `(y ∨ ¬x) ∧ x` (`368` ports, `465` reports) end-to-end and verifies exact model counts (`3`/`6` and `1`/`2`) by independent raw NAE-3 backtracking.
- **Open:** Classical `#P`-hardness of `#SAT` / permanent and complexity-theoretic ETH reductions remain outside this arithmetic/combinatorial compiler slice; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
