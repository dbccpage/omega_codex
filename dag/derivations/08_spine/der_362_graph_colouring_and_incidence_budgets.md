# DER-362. Graph colouring and occupant budgets

## §1. Statement

A graph supplies a vertex type, an edge type and two endpoints of
each edge. Endpoints may coincide and vertices need not have any incident
edge. The encoding is an incidence per original edge and one private
incidence per original vertex. Two poles are linked when they refer to
the same tagged vertex.

| Target | Lean declaration | Result |
| --- | --- | --- |
| 9. Graphs as incidence budget problems | `graph_coloring_iff_incidence_budget` | For every palette `Fin k` with `k ≥ 2`, the graph is properly colourable exactly when this incidence system has a locally distinct filling respecting its links. |
| 10. Exact clique budgets | `clique_budget_iff` | For every `n ≥ 2` and every budget `k`, the complete graph on `Fin n` has a filling in the encoding exactly when `n ≤ k`. |

The minimum in target 10 is for the task of filling this encoded clique
while respecting the declared links and keeping both poles of every
incidence distinct. The comparison class is fillings with palettes
`Fin k`. The cost is the palette size `k`.

## §2. Derivation

An original edge has the two original vertex tags at its poles. Each
private incidence has its vertex tag at one pole and a private neighbour
tag at the other. A colouring extends to the private neighbours by
assigning colour 1 if the original colour is 0, and colour 0 otherwise.
Conversely, the filling restricted to the original vertex tags is a
colouring. A loop would identify two poles of one incidence and makes
both constraints unsatisfiable.

The complete graph forces every pair of distinct original vertices
to have different colours. The resulting map from `Fin n` to `Fin k`
is injective, so the existing finite pigeonhole theorem gives
`n ≤ k`. When this inequality holds the inclusion into the palette
supplies a colouring and therefore a filling. Thus arbitrarily large
finite occupant budgets can be forced by declared links despite
two poles per incidence. This is stronger than the realizability of
large budgets on unlinked incidences in DER-346.

## §3. Evidence

[IncidenceGraphBudgets.lean](../../../lean4/IncidenceGraphBudgets.lean) and
its [source-bound receipt](../../../dag/derivations/08_spine/lean_receipts/incidence_graph_budgets_verification.json)
record two constructive Lean theorems. The
[Rust distinction suite](../../../code/rust/tests/spine/distinction.rs)
compares direct graph-colouring search with independent colouring of the
quotient computed from the encoded links. It covers all 1,099 labelled
undirected graphs with loops allowed on up to four vertices and budgets
2 to 4. Clique controls include the empty and one-colour palettes.

## §4. Provenance and scope

The construction follows [DER-346](../../../docs/incidence_budgets.md) at
`368ce91b501b69ef8a09bab567e964514fc33a51`. It uses the existing
[incidence model](../../../docs/incidence_identity.md) and the
pigeonhole theorem in `WitnessedDifference.ObserverResolution` (TFQ-0553).
The graph and its encoding are supplied data. This correspondence makes
no complexity claim and gives witness no access to these inputs.
