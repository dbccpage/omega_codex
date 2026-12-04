# Claim table: Python check claims against Lean names (fm/lean/Math/Combinatorics/VarietyGraph.lean)

| Claim | Lean name | Verdict |
|---|---|---|
| Marked neighbourhoods at radius 0 are isomorphic, so K_ij >= 1 | `indiff_zero`, `k_ge_one` | FULL |
| R_i >= 1 (what V' <= N needs); R_i defined only when every K_ij is | `r_ge_one`, `RLeast` | FULL |
| V' = sum 1/R_i <= N as a rational sum | none | NARROWED to R_i >= 1 |
| An automorphism sending i to j gives Indiff at every radius | `automorphism_indiff` | FULL |
| Connected: Indiff at every radius gives an automorphism sending i to j | `aut_of_indiff_all` | FULL (all radii, not only n - 1) |
| Indiscernible at every radius iff at radius n - 1 (B-FIN) | none | NOT PROVED (OPEN) |
| Connected graph Leibnizian iff automorphism group trivial (Python: N <= 6) | `leibnizian_iff_trivial_automorphisms` | FULL, every n |
| No connected Leibnizian graph for N = 2, 3, 4 | `no_connected_leibnizian_2`, `_3`, `_4` | FULL |
| No connected Leibnizian graph for N = 5 (B-N5) | none | NOT PROVED (OPEN) |
| 8 unlabelled connected Leibnizian graphs for N = 6 | none (one example: `gk2_leibnizian`) | NOT PROVED |
| max V' = 6 for N = 6 | none (R_0 = 2 on mask 694: `gk2_R0`) | NOT PROVED |
| K = 1 occurs; K = 2 occurs; the definitions are not vacuous | `path3_K01`, `gk2_K13`, `gk2_K02`, `gk2_leibnizian`, `gk2_connected`, `gk2_not_R0_one`, `gk2_not_vertex_transitive` | FULL |
