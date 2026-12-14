---
id: "DER-44979"
code: "COMP-LOCAL-REPLACEMENT-OBSTRUCTIONS"
title: "local_replacement_obstructions"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44977"
  - "DER-44978"
children:
  - "DER-44980"
  - "DER-44982"
  - "DER-44984"
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.LocalReplacementObstructions"
lean_theorems:
  - "k5Check_false"
  - "k5_unsat"
  - "ag23_uniform_and_linear"
  - "ag23_no_7v_6e_subpatch"
  - "ten_forces_agreement"
  - "ten_realizes_agreement"
  - "ten_boundary_iff"
  - "ten_interior_unique"
  - "ten_extension_count"
  - "ag23_eleven_impossible"
  - "ag23_unsat"
  - "flatMap_filter_len"
  - "allBits_add_six"
  - "allBits_len"
  - "getD_left"
  - "getD_six"
  - "checkAllMixed_ext_lt"
  - "ten_block_count_eq"
  - "sum_if_one"
  - "filter_len_of_map_eq"
  - "countModels_ten_parsimonious"
  - "hyperforest_distinct_ports"
  - "nodup_filter_keep"
  - "filter_drop_one"
  - "nodup_filter_drop_two"
  - "distinct_not_subset_len_le_two"
  - "allMixed_congr_fresh"
  - "hyperforest_three_boundary_transparent"
  - "hyperforest_sat"
  - "hyperforest_forces_no_binary_relation"
  - "hyperforest_forces_no_nonedge_ternary_relation"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44979: Local Replacement Obstructions, Parsimonious Double-Punctured `AG(2,3)`, and Hyperforest 3-Boundary Transparency

- **Statement** Punctured-Fano replacement is incomplete: both non-linear $K_5^{(3)}$ and the strictly linear affine plane `AG(2,3)` ($\mathrm{STS}(9)$, 9 vertices, 12 lines) are unsatisfiable while containing no 7-vertex, 6-triple subpatch. Deleting two intersecting lines from `AG(2,3)` yields a 10-line linear Fano-free patch forcing `a = b = c` with unique interior assignment `(a, !a, !a, a, !a, !a)` (exact `×1` parsimonious context compression on boundary-agreeing ambient assignments, `countModels_ten_parsimonious`). On **Boolean support** (excluding a boundary assignment when the boundary contains no whole hyperedge), every finite 3-uniform hyperforest is satisfiable and 3-boundary transparent on any three distinct non-edge ports, fixing `|B| = 4` as the exact arity threshold for acyclic Boolean-support forcing.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44977` and `DER-44978` feed this derivation. It feeds `DER-44980`, `DER-44982`, and `DER-44984`, and motivates a bridge to `OWE-51`.
- **Counterexamples / Excluded Scope** countermodel: `ag23_unsat` and `ag23_no_7v_6e_subpatch` exhibit a 9-vertex, 12-line linear unsatisfiable diagram where every 7-vertex subset spans at most 5 lines; `ag23_eleven_impossible` remains unsatisfiable after any single line deletion; `hyperforest_three_boundary_transparent` shows acyclic patches of any size exclude zero assignments on 2 or 3 non-edge boundary ports, whereas on exact multiplicity even a single report `NAE(a, b, x)` already yields non-flat extension counts `(1, 2, 2, 1)` on `(00, 01, 10, 11)` (`DER-44984`). On an empty context (`countModels 3 [] = 8`), `countModels 9 ag23TenPatch = 2 = 1 × 2`, confirming the equality filter is required in the context counting identity. obstructs: A Boolean-support rewrite engine limited to punctured-Fano contractions or acyclic non-edge rules of arity `|B| ≤ 3` cannot decide arbitrary linear 3-uniform difference hypergraphs; lower bounds for weighted/exact-multiplicity replacement require their own analysis (`DER-44984`).
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/LocalReplacementObstructions.lean) · [Lean receipt](evidence/lean_receipts/computation_local_replacement_obstructions_verification.json) · [Working paper](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/LocalReplacementObstructions.lean` (17 public theorems, 7 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Fano-free unsatisfiable cores (`k5_unsat`, `ag23_uniform_and_linear`, `ag23_no_7v_6e_subpatch`, `ag23_eleven_impossible`, `ag23_unsat`):** Both $K_5^{(3)}$ and the 12-line linear affine plane `AG(2,3)` have zero satisfying 2-colourings, and every 7-vertex subset of `AG(2,3)` spans at most 5 lines.
- **Parsimonious (`×1`) linear forced-equality patch (`ten_forces_agreement`, `ten_realizes_agreement`, `ten_boundary_iff`, `ten_interior_unique`, `ten_extension_count`, `countModels_ten_parsimonious`):** Removing lines `(0,1,2)` and `(0,3,6)` from `AG(2,3)` yields 10 linear triples forcing `a = b = c` with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact `×1` counting compression on boundary-agreeing ambient assignments (`countModelsFiltered` with `ρ a = ρ b ∧ ρ b = ρ c`; on an empty context, `countModels 9 ag23TenPatch = 2`).
- **Hyperforest 3-Boundary Transparency (`hyperforest_distinct_ports`, `hyperforest_three_boundary_transparent`, `hyperforest_sat`, `hyperforest_forces_no_binary_relation`, `hyperforest_forces_no_nonedge_ternary_relation`):** Every finite 3-uniform hyperforest extends every assignment on any 3 distinct non-edge ports to a full `AllMixed` realization. Paired with `twoEdgeTree_boundary_iff` (`DER-44978`), `|B| = 4` is the exact threshold for **Boolean-support** exclusion on non-edge boundaries (whereas exact multiplicity already detects structure at `|B| = 2`, e.g., `(1, 2, 2, 1)` on a single report `NAE(a, b, x)`).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.LocalReplacementObstructions` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json` (17 theorems, `[propext, Quot.sound]`).
- **Exact integer census:** All 12 single-deletions (UNSAT), all 54 intersecting double-deletions (`×1` `EQ_3`), and all 12 parallel double-deletions (`×6` `EQ_3`) of `AG(2,3)` verified in `atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md (`evidence/erasure_census.json`)`.
- **Open:** Existence of 3-chromatic hypergraphs of arbitrarily high girth (Erdős–Hajnal 1966) is cited as imported combinatorics, not mechanized in Lean here; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
