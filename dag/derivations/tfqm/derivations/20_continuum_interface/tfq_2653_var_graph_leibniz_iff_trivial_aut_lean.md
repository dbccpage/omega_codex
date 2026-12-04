# [TFQ-2653] In Lean: a connected graph is Leibnizian if and only if its only automorphism is the identity, for every N

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN`
> **Parent record**: `TFQ-2640`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In Lean core, a graph on N points is a symmetric irreflexive Boolean adjacency on Fin N. Within g m i v says v is reached from i in at most m steps; Indiff g m i j says the radius-m neighbourhoods of i and j, marked at i and j, are isomorphic (a map f with f i = j, an inverse h on those point sets, adjacency preserved both ways); Leibnizian g says every two distinct points fail Indiff at some radius; IsAut g s t says s is a bijection with inverse t preserving adjacency both ways. For every N and every connected graph g: Leibnizian g holds if and only if every automorphism s fixes every point (leibnizian_iff_trivial_automorphisms). On the way: Indiff g 0 i j always holds, so every K_ij and every R_i is at least 1 (indiff_zero, k_ge_one, r_ge_one); an automorphism sending i to j gives Indiff at every radius (automorphism_indiff); on a connected graph, Indiff at every radius gives an automorphism sending i to j (aut_of_indiff_all). This is the equivalence of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC, kernel-checked for every N where the enumeration covered N <= 6.

## Evidence

fm/lean/Math/Combinatorics/VarietyGraph.lean compiled with Lean 4.35.0 (Lean core only); leibnizian_iff_trivial_automorphisms, aut_of_indiff_all, automorphism_indiff, indiff_zero, k_ge_one and r_ge_one report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

Lean:

- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.leibnizian_iff_trivial_automorphisms`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.aut_of_indiff_all`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.automorphism_indiff`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.indiff_zero`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.k_ge_one`
- `fm/lean/Math/Combinatorics/VarietyGraph.lean::VarietyGraph.r_ge_one`

Rust:

- none

Files:

- `fm/lean/Math/Combinatorics/VarietyGraph.lean` (theorems `leibnizian_iff_trivial_automorphisms`, `aut_of_indiff_all`, `automorphism_indiff`, `indiff_zero`, `k_ge_one`, `r_ge_one`)
- claim table `dag/derivations/evidence/least_action/variety_graph_lean/claims.md`
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`
- mutants `dag/derivations/evidence/least_action/variety_graph_lean/mutations/m1.lean` to `m7.lean`

## Limits

B-FIN (open, finite): that indiscernibility at every radius is the same as at radius N - 1 (K_ij <= N - 1 or undefined) is not proved; the Lean equivalence uses an unbounded radius. VARIETY-SUM (open, finite): V' = sum_i 1/R_i <= N as a rational sum is not stated; only R_i >= 1. The definitions follow the check script (dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py); the neighbourhood is the adjacency of g restricted to the Within set, not a separately built graph. Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2640_var_graph_leibniz_iff_asymmetric.md](tfq_2640_var_graph_leibniz_iff_asymmetric.md).
