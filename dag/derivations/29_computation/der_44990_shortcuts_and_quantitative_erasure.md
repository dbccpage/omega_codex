---
id: "DER-44990"
code: "COMP-SHORTCUTS-AND-QUANTITATIVE-ERASURE"
title: "shortcuts_and_quantitative_erasure"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-192"
  - "DER-44982"
  - "DER-44988"
  - "DER-44989"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.ShortcutsAndQuantitativeErasure"
lean_theorems:
  - "compRep_idem"
  - "compRep_edge_eq"
  - "compRep_universal"
  - "nodup_filter_fin"
  - "compRoots_nodup"
  - "compRep_mem_compRoots"
  - "allMixed_edgeBlockReports_iff"
  - "allMixed_graphAssembly_iff"
  - "getD_rootIdx_of_mem"
  - "allBoolLists_length"
  - "allBoolLists_elem_len"
  - "mem_allBoolLists"
  - "allBoolLists_nodup"
  - "graphAssembly_models_count_eq_two_pow_components"
  - "numComponents_eq_one_of_positive_cuts"
  - "connected_graphAssembly_two_models"
  - "expanderG_shortcut_beside_contraction"
  - "ten_port4_neg"
  - "triangleParityConflict_unsat"
  - "parallel_eq_compact_and_bit_flip_sensitive"
  - "marked_iff_edge_neq"
  - "partiallyMarkedSat_iff_exists_completion"
  - "buildAdjLists_work"
  - "mem_buildAdjLists_iff"
  - "sum_adj_lengths_eq"
  - "uncolored_sum_remove"
  - "not_xor_of_ne"
  - "xor_ne_of_ne"
  - "scanAdjNeighbors_spec"
  - "bfsQueueLoop_spec"
  - "scanAdjNeighbors_witness"
  - "bfsQueueLoop_witness"
  - "bfsSweepVertices_spec"
  - "bipartiteAdjCheck_spec"
  - "solvePartialErasure_spec"
  - "quantitative_erasure_regimes"
  - "functional_closure_lookup_depth_counterexample"
  - "SizedArr.replicate_toFn"
  - "SizedArr.set_toFn"
  - "buildAdjArr_spec"
  - "scanAdjNeighborsArr_refines"
  - "bfsQueueLoopArr_refines"
  - "bfsSweepVerticesArr_refines"
  - "checkEdgesArr_spec"
  - "bipartiteAdjCheckArr_spec"
  - "buildSuppliedEdges_spec"
  - "dfsPartialErasureArr_spec"
  - "solvePartialErasureArr_spec"
  - "quantitative_erasure_regimes_arr"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44990: Connected-Component Equality-Assembly Shortcut, Factored Parallel Equality, and Quantitative Partial-Erasure Solver

- **Statement** In `lean4/Computation/ShortcutsAndQuantitativeErasure.lean`, establishes three explicit algorithmic shortcuts and quantitative erasure bounds alongside the `CountDeriv` and reversal lower bounds of `DER-44984`, `DER-44988`, and `DER-44989`: (1) **Equality-assembly connected-component shortcut:** for any graph `edges : List (Fin n × Fin n)` assembled from disjoint `ag23TenPatch` equality blocks, the duplicate-free satisfying-model list `allGraphAssemblyModels edges` has exact cardinality `2 ^ numComponents n edges` (`graphAssembly_models_count_eq_two_pow_components`); on every expander `expanderG t` (`N_t = 37^{6 + 8t}`), `numComponents = 1` gives exact model count `2` alongside `ContractionDeriv`'s `totalEntries ≥ 2 ^ (N_t / 43)` lower bound (`expanderG_shortcut_beside_contraction`), whereas replacing one block on `K_3` by negated port `(0, 4)` produces the unsatisfiable parity-frustrated assembly `triangleParityConflict_unsat`; (2) **Factored parallel equality beside full-table `CountDeriv`:** `evalParallelEq` decides `k`-wire equality in `k` coordinate comparisons while single-bit flips on any of the `2k` wires falsify `evalParallelEq α α` (`parallel_eq_compact_and_bit_flip_sensitive`), contrasting factored `O(k)` circuit representations with full-table `CountDeriv` output size `≥ 2^{2k}`; and (3) **Quantitative `r`-erased-mark indexed-array solver (`solvePartialErasureArr`):** separates the pure functional graph-visit reference counter (`solvePartialErasure_spec`, paired with `functional_closure_lookup_depth_counterexample`) from the linearly-threaded `SizedArr` `Array`-store solver (`bipartiteAdjCheckArr_spec`, `solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`), which charges every `Array.replicate` cell initialization, indexed `Array` read, `Array.set` write, frontier stack push/pop, edge check, and DFS `cons` step in `≤ 2^r * (13 * n + 21 * m + 7)` store operations under unit-cost indexed-array access.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Extends `TagColouring` (`DER-192`), `ParsimoniousPatchAlgebra` (`DER-44982`), `CountDerivLowerBounds` (`DER-44988`), and `ExplicitExpanderFamily` (`DER-44989`) by pairing structural lower bounds in restricted representations with polynomial-time connected-component and factored shortcuts on the same instance families, and quantifying the indexed-array store cost of `r` erased witness bits across constant, logarithmic, and linear regimes. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `expanderG_shortcut_beside_contraction` shows that `graphAssembly (edgesOfRot (expanderG t))` has exact satisfying count `2` computed from `numComponents = 1`, while every complete read-once `ContractionDeriv` over the same assembly requires `≥ 2 ^ (N_t / 43)` table entries; `functional_closure_lookup_depth_counterexample` shows that an `8`-vertex edgeless sweep performs `28` equality comparisons in a nested-closure store against `17` abstract visits (`34` vs `22` with one edge `(6, 7)`). obstructs: Treating an exponential lower bound on read-once table contraction or explicit full-table output size as an intrinsic Turing-machine hardness statement for the underlying relation, reading an abstract visit counter over nested function closures as operational lookup cost without an indexed store (`SizedArr`), or transferring unit-cost indexed-array bounds directly to single-tape Turing-machine step counts without tape-scan overhead (`OWE-51`).
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/ShortcutsAndQuantitativeErasure.lean) · [Lean receipt](evidence/lean_receipts/computation_shortcuts_and_quantitative_erasure_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ShortcutsAndQuantitativeErasure.lean` (`36` public theorems, `3` with `0` axioms `[]`, `49` total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Equality-assembly component coequalizer (`compRep_idem`, `compRep_edge_eq`, `compRep_universal`, `graphAssembly_models_count_eq_two_pow_components`, `numComponents_eq_one_of_positive_cuts`, `connected_graphAssembly_two_models`, `expanderG_shortcut_beside_contraction`, `triangleParityConflict_unsat`):** Computes component representatives iteratively over `edges`, establishes `#Models(graphAssembly G) = 2^{c(G)}` constructively, deduces `numComponents = 1` and exact count `2` on `expanderG t` via `cheeger_cutSize_ge`, and contrasts pure equality assemblies with the frustrated 3-cycle `triangleParityConflict` (24 ports, 30 reports, UNSAT).
2. **Factored parallel equality (`parallel_eq_compact_and_bit_flip_sensitive`):** Pairwise coordinate testing decides `α = β` in `k` operations while maintaining full `2k`-bit single-flip sensitivity.
3. **Quantitative partial-erasure indexed-array solver (`SizedArr.replicate_toFn`, `SizedArr.set_toFn`, `buildAdjArr_spec`, `bipartiteAdjCheckArr_spec`, `solvePartialErasureArr_spec`, `quantitative_erasure_regimes_arr`, `functional_closure_lookup_depth_counterexample`):** Refines the pure functional visit-count reference model (`solvePartialErasure_spec`) onto contiguous length-`n` `Array` stores (`SizedArr n α`) with DFS `O(1)` `List.cons` branching (`dfsPartialErasureArr`), establishing `solvePartialErasureArr_spec` (`≤ 2^r * (13n + 21m + 7)` indexed-array store and list operations) alongside constant (`r ≤ c`) and logarithmic (`2^r ≤ (n + m + 1)^k`) specializations.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ShortcutsAndQuantitativeErasure` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_shortcuts_and_quantitative_erasure_verification.json` (`49` theorems checked, `[propext, Quot.sound]`).
- **Open:** On `StandardTapeClasses` single-tape Turing machines without random-access addressing, indexed-array accesses incur polynomial tape-scan overhead; whether subexponential algorithms exist in the linear-erasure regime `r = Θ(m)` on general signed/frustrated assemblies remains open, and `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
