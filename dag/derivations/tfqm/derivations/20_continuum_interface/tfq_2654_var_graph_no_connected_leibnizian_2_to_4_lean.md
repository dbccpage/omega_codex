# [TFQ-2654] In Lean: no connected graph on 2, 3 or 4 points is Leibnizian (the one-point graph is, trivially)

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN`
> **Parent record**: `TFQ-2640`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

With the definitions of VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN: no connected graph on 2, 3 or 4 points is Leibnizian (no_connected_leibnizian_2, _3, _4). The proof runs a Boolean search checkAll N over every Boolean adjacency table on N points, keeping the symmetric, irreflexive ones that pass a cut test (every nonempty proper point set has an edge leaving it), and looks for an automorphism table that moves a point; checkAll_sound states that checkAll N = true gives every connected graph on N points a nontrivial automorphism, and checkAll 2, 3, 4 = true are evaluated by the kernel (decide +kernel, no native_decide). Witnesses that the definitions are not vacuous: K_01 = 1 on the path on three points (path3_K01); the six-point graph with edges 02 03 05 12 14 23 (mask 694 of the check script) is connected and Leibnizian from the definitions, with K_02 = 2, K_13 = 1 and R_0 = 2 (gk2_connected, gk2_leibnizian, gk2_K02, gk2_K13, gk2_R0).

## Evidence

fm/lean/Math/Combinatorics/VarietyGraph.lean compiled with Lean 4.35.0 (Lean core only); no_connected_leibnizian_2, _3, _4, checkAll_sound, gk2_leibnizian and gk2_R0 report only propext, Classical.choice and Quot.sound; the decided cases use decide +kernel. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

Lean:

- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.no_connected_leibnizian_2`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.no_connected_leibnizian_3`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.no_connected_leibnizian_4`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.checkAll_sound`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.gk2_connected`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.gk2_leibnizian`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.gk2_K02`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.gk2_K13`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.gk2_R0`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.path3_K01`

Rust:

- none

Files:

- `fm/lean/Math/Combinatorics/VarietyGraph.lean` (theorems `no_connected_leibnizian_2`, `_3`, `_4`, `checkAll_sound`, `gk2_leibnizian`, `gk2_K02`, `gk2_K13`, `gk2_R0`, `path3_K01`)
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

## Limits

B-N5 (open, finite): N = 5 is not decided in Lean. B-N6-COUNT and B-N6-MAXV (open, finite): the N = 6 count (8 unlabelled, 5760 labelled) and the largest V' = 6 are not proved in Lean; they rest on the exact enumerations (Python for N <= 6, Rust for N <= 7 in VAR-GRAPH-CENSUS-N7-RUST). Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2640_var_graph_leibniz_iff_asymmetric.md](tfq_2640_var_graph_leibniz_iff_asymmetric.md).
