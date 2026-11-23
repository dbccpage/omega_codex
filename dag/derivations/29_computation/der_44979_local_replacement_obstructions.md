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
  - "countModels_ten_parsimonious"
  - "hyperforest_distinct_ports"
  - "hyperforest_three_boundary_transparent"
  - "hyperforest_sat"
  - "hyperforest_forces_no_binary_relation"
  - "hyperforest_forces_no_nonedge_ternary_relation"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44979: Local Replacement Obstructions, Parsimonious Double-Punctured `AG(2,3)`, and Hyperforest 3-Boundary Transparency

- **Statement** Punctured-Fano replacement is incomplete: both non-linear $K_5^{(3)}$ and the strictly linear affine plane `AG(2,3)` ($\mathrm{STS}(9)$, 9 vertices, 12 lines) are unsatisfiable while containing no 7-vertex, 6-triple subpatch. Deleting two intersecting lines from `AG(2,3)` yields a 10-line linear Fano-free patch forcing `a = b = c` with unique interior assignment `(a, !a, !a, a, !a, !a)` (exact `×1` parsimonious context compression). For arbitrary acyclic patches, every finite 3-uniform hyperforest is satisfiable and 3-boundary transparent on any three distinct non-edge ports, fixing `|B| = 4` as the exact arity threshold for acyclic constraint forcing.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44977` and `DER-44978` feed this derivation. It feeds `DER-44980` and motivates a bridge to `OWE-51`.
- **Counterexamples / Excluded Scope** countermodel: `ag23_unsat` and `ag23_no_7v_6e_subpatch` exhibit a 9-vertex, 12-line linear unsatisfiable diagram where every 7-vertex subset spans at most 5 lines; `ag23_eleven_impossible` remains unsatisfiable after any single line deletion; `hyperforest_three_boundary_transparent` shows acyclic patches of any size force zero binary or non-edge ternary relations. obstructs: A rewrite engine limited to punctured-Fano contractions or bounded-arity (`|B| ≤ 3`) acyclic local rules cannot decide arbitrary linear 3-uniform difference hypergraphs.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/LocalReplacementObstructions.lean) · [Lean receipt](evidence/lean_receipts/computation_local_replacement_obstructions_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/LocalReplacementObstructions.lean` (17 public theorems, 7 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Fano-free unsatisfiable cores (`k5_unsat`, `ag23_uniform_and_linear`, `ag23_no_7v_6e_subpatch`, `ag23_eleven_impossible`, `ag23_unsat`):** Both $K_5^{(3)}$ and the 12-line linear affine plane `AG(2,3)` have zero satisfying 2-colourings, and every 7-vertex subset of `AG(2,3)` spans at most 5 lines.
- **Parsimonious (`×1`) linear forced-equality patch (`ten_forces_agreement`, `ten_realizes_agreement`, `ten_boundary_iff`, `ten_interior_unique`, `ten_extension_count`, `countModels_ten_parsimonious`):** Removing lines `(0,1,2)` and `(0,3,6)` from `AG(2,3)` yields 10 linear triples forcing `a = b = c` with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact `×1` counting compression in arbitrary contexts.
- **Hyperforest 3-Boundary Transparency (`hyperforest_distinct_ports`, `hyperforest_three_boundary_transparent`, `hyperforest_sat`, `hyperforest_forces_no_binary_relation`, `hyperforest_forces_no_nonedge_ternary_relation`):** Every finite 3-uniform hyperforest extends every assignment on any 3 distinct non-edge ports to a full `AllMixed` realization. Paired with `twoEdgeTree_boundary_iff` (`DER-44978`), `|B| = 4` is the exact threshold.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.LocalReplacementObstructions` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json` (17 theorems, `[propext, Quot.sound]`).
- **Exact integer census:** All 12 single-deletions (UNSAT), all 54 intersecting double-deletions (`×1` `EQ_3`), and all 12 parallel double-deletions (`×6` `EQ_3`) of `AG(2,3)` verified in `experiments/computation/witnessed_difference_erasure/evidence/erasure_census.json`.
- **Open:** Existence of 3-chromatic hypergraphs of arbitrarily high girth (Erdős–Hajnal 1966) is cited as imported combinatorics, not mechanized in Lean here; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
