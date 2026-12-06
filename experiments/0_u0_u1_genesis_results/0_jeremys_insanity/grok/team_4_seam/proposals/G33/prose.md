# G33 — coboundary sum apart from loop excess 1

AuthorityEffect: None. This packet does not supersede a DAG row.

The parties share an integer table on the vertices `{0, 1, 2}` and the shape of an integer repair. A coboundary is a table of the form `e(x, y) = g(x) − g(y)` for one integer-valued `g`. On that shape the sum around every triple is zero, and every diagonal entry is zero. Separately, the loop table that stores `1` at `(0, 0)` and `0` at every other ordered pair has sum zero around every triple of distinct vertices, and it is not an integer repair of coboundary shape.

The parties can check three arithmetic facts. For any integers `g(0)`, `g(1)`, and `g(2)`, each telescoping sum `(g(x) − g(y)) + (g(y) − g(z)) + (g(z) − g(x))` is zero, including on repeated vertices. Every coboundary diagonal `g(x) − g(x)` is zero. Every distinct-vertex sum of the loop table is zero, in both orientations, while its `(0, 0)` entry is `1`.

This check does not support a label `H1`, a repair quotient presented as cohomology, or the claim that a vanishing triangle sum is an integer repair. It does not support dynamic carrier transport, temporal memory, permission, or a face-filling rank. The fixed-carrier note refuses those extensions at `atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_ongoing_fixed_carrier_bridge.md:36-44`. The same note defines `(d0 g)(x, y) = g(x) − g(y)` and `(D_F e)(x, y, z) = e(x, y) + e(y, z) + e(z, x)` at lines 16–18, records the vanishing sum at lines 28–30, and states that `e(0, 0) = 1` is not an integer repair because the diagonal of `d0` is zero, at line 40. The inventory sentence is `documentation/grok_passes/grok_passes_5_plus_results.md:27` and `:45`.
