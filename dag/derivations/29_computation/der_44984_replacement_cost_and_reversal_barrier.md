---
id: "DER-44984"
code: "COMP-REPLACEMENT-COST-AND-REVERSAL-BARRIER"
title: "replacement_cost_and_reversal_barrier"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44979"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.ReplacementCostAndReversalBarrier"
lean_theorems:
  - "singleEdge_support_vs_count"
  - "supportDeriv_sound"
  - "supportDeriv_refutation_sound"
  - "countDeriv_sound"
  - "countDeriv_refutation_sound"
  - "supportDeriv_local"
  - "singleEdge_two_system_fixture"
  - "supportDeriv_hyperforest_le3_trivial"
  - "fano_support_refutation"
  - "empty_context_counts"
  - "chain_route"
  - "hub_flip_cost"
  - "hub_sum"
  - "star_peak"
  - "totalDefect_append"
  - "chainAssembly_length"
  - "chainPoleVal_complement"
  - "cbp0"
  - "cbp1"
  - "cbp2"
  - "cbp3"
  - "cbp4"
  - "cbp5"
  - "cbp6"
  - "cbp7"
  - "cbp8"
  - "length_filter_cons"
  - "blockDefect_eq_bits"
  - "chainBlockPort_mod"
  - "blockBits_chainPoleVal"
  - "flipWalk_trans"
  - "flipOnePort_blockLocalState"
  - "blockLocalState_zero_eq"
  - "blockLocalState_full_eq"
  - "blockBits_blockLocalState_other"
  - "blockBits_blockLocalState_self"
  - "chainDefect_of_blockLocalState"
  - "chainStageState_defect_le_two"
  - "chainStageState_sweep"
  - "chain_reversal_peak_le_two"
  - "cross_edge_has_defect"
  - "list_filter_len_finRange"
  - "graphDefect_ge_cutSize"
  - "vertexCount_step_le_one"
  - "graph_discrete_ivt"
  - "graph_expander_reversal_barrier"
  - "petersen_3regular"
  - "petersenBisectionCheck_true"
  - "maskToFin10_fin10ToMask"
  - "petersen_bisection_ge_five"
  - "petersen_reversal_barrier"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44984: Local-Replacement Cost Systems (`SupportDeriv` vs. `CountDeriv`) and Bounded-Degree Graph Reversal Defect Barrier

- **Statement** Formalizes two explicit local-replacement proof/table systems with declared cost measures (`peakArity` and `totalEntries`) alongside the single-occurrence-flip reversal defect barrier on chains, stars, and bounded-degree graphs: (1) Boolean-support replacement (`SupportDeriv`) and natural-number replacement (`CountDeriv`) are both sound for refutation (`supportDeriv_sound`, `countDeriv_sound`), already separate on the single-edge fixture `NAE(0, 1, 2)` projected onto `{0, 1}` (flat all-`true` vs. `(1, 2, 2, 1)` at identical `peakArity = 3` and `totalEntries = 12`, `singleEdge_two_system_fixture`), and `SupportDeriv` evaluates identically to `true` on every 3-port non-edge boundary over any finite 3-uniform hyperforest (`supportDeriv_hyperforest_le3_trivial`), while explicitly refuting `fanoComplete` at `peakArity = 7` and `totalEntries = 599` (`fano_support_refutation`); (2) for `ag23TenPatch` assemblies implementing exact `×1` equality `EQ_2`, the `t`-copy chain reverses between complementary satisfying assignments with simultaneous violated reports `≤ 2` for EVERY `t : Nat` (`chain_reversal_peak_le_two`), whereas the `t`-copy star forces peak defect `≥ t` (`hub_flip_cost`, `hub_sum`, `star_peak`); and (3) on any graph assembly placing one disjoint `ag23TenPatch` block per edge with shared vertex ports (keeping max occurrence degree `≤ max(4, 3d)` for any `d`-regular graph, counting each edge end in the degree), every single-port reversal path hits a balanced cut `S` and suffers at least `|∂S|` simultaneous defects (`cross_edge_has_defect`, `graphDefect_ge_cutSize`, `graph_discrete_ivt`, `graph_expander_reversal_barrier`), instantiated on the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`, exhaustive bisection `≥ 5` over all `1,024` cuts, forcing `≥ 5` simultaneous defects vs. the 15-block chain's `≤ 2`, `petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44979` feeds this derivation (`ag23TenPatch`, `ten_forces_agreement`, `Hyperforest`, `hyperforest_three_boundary_transparent`). It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: On a single graph edge, private port `4` occurs in four reports although the graph has degree one. Projecting port `2` twice on the single-edge NAE fixture gives weight `2` at `00`, whose true extension count is `1`. These examples obstruct a global `3d` degree bound and an exact model-count interpretation for unrestricted `CountDeriv` trees. `empty_context_counts` confirms `countModels 3 [] = 8`, `countModels 7 fanoPatch = 10`, `countModels 9 ag23TenPatch = 2`; `singleEdge_support_vs_count` shows exact multiplicity detects binary structure on a single report (`(1, 2, 2, 1)`) where Boolean-support replacement is flat; `star_peak` and `petersen_reversal_barrier` separate equal-size assemblies implementing the exact same two-port `×1` equality table (`peak ≤ 2` on the chain vs. `≥ t` on the star and `≥ 5` on the 3-regular Petersen graph). obstructs: The reversal defect barrier charges simultaneous violated reports along single-occurrence-flip paths (a local-search / reconfiguration cost measure), and `SupportDeriv`/`CountDeriv` measure local table-combination derivations; neither yields a super-polynomial lower bound on arbitrary deterministic Turing machines, and `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/ReplacementCostAndReversalBarrier.lean) · [Lean receipt](evidence/lean_receipts/computation_replacement_cost_and_reversal_barrier_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ReplacementCostAndReversalBarrier.lean` (26 public theorems, 3 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Two local-replacement systems and explicit costs (`singleEdge_support_vs_count`, `supportDeriv_sound`, `supportDeriv_refutation_sound`, `countDeriv_sound`, `countDeriv_refutation_sound`, `supportDeriv_local`, `singleEdge_two_system_fixture`, `supportDeriv_hyperforest_le3_trivial`, `fano_support_refutation`):** Formalizes Track C's Boolean-support vs. exact-multiplicity replacement systems with declared `peakArity` and `totalEntries` cost measures, lifts `DER-44979`'s hyperforest 3-boundary transparency into a soundness/blindness theorem for `SupportDeriv`, and gives a concrete machine-checked Fano refutation tree (`peakArity = 7`, `totalEntries = 599`).
2. **PR #526 companion witnesses + all-length chain gluing (`empty_context_counts`, `chain_route`, `hub_flip_cost`, `hub_sum`, `star_peak`, `totalDefect_append`, `chainAssembly_length`, `chainPoleVal_complement`, `flipWalk_trans`, `chain_reversal_peak_le_two`):** Mechanizes all 5 `Review526.lean` theorems and upgrades the prose chain-gluing argument to a full inductive Lean proof over every `t : Nat`, constructing an explicit single-port `FlipWalk` from `chainPoleVal false` to `chainStageState t` whose total defect never exceeds `2`.
3. **Bounded-degree graph / expander reversal barrier (`cross_edge_has_defect`, `graphDefect_ge_cutSize`, `graph_discrete_ivt`, `graph_expander_reversal_barrier`, `petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`):** Resolves the bounded-degree reversal conjecture: for ANY graph `G` whose `target`-vertex cuts all have size `≥ h`, placing one disjoint `ag23TenPatch` block on every edge forces every single-port reversal path between the two satisfying pole states to cross a state with `≥ h` simultaneous violated reports while maintaining uniform occurrence degree `≤ max(4, 3 · Δ(G))`. Instantiated directly on the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`, bisection `≥ 5`).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ReplacementCostAndReversalBarrier` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_replacement_cost_and_reversal_barrier_verification.json` (26 theorems, `[propext, Quot.sound]`).
- **Companion finite check:** Reproduces all 5 theorems of `atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/Review526.lean` and the chain/star checks in `check_526.py`.
- **Open:** Infinite explicit bounded-degree expander families (e.g., Margulis / Ramanujan graphs mechanized in Lean) and super-polynomial lower bounds for `CountDeriv` on high-treewidth instances remain open follow-up targets; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
