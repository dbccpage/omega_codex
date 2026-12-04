# Telling vertices apart by marked neighbourhoods (third slice of the three-principles study)

Module: `fm/lean/Math/WitnessedDifference/LeibnizianGraph.lean`, DAG node DER-332.
Receipt: `dag/derivations/integration/evidence/lean_receipts/wdp_leibnizian_graph_verification.json` (34 theorems; 22 use no axiom, 5 use
`propext` only, 7 use `propext` and `Quot.sound`; none uses `Classical.choice`).
Finite check: `code/rust/src/checks/checks_g07/src/bin/check_leibnizian_graph.rs`, label FINITE_COMPUTATION.
Original obligations (discharged in [DER-16041](../marked_graph_obligations.md)): OWE-111 (source text), OWE-112 (bound n − 1, faster decision), OWE-113 (graphs that
are not connected), OWE-114 (behavioural quotient), OWE-115 (large n).
Registration: `operations/cicd/archive/registration_history/leibnizian_graph/leibnizian_register.py`.

This is the third slice of the study "Three action principles, one witness?" (2026-11-11).
It rebuilds, from a graph given as a finite adjacency table and nothing else, the graph
model of Barbour and Smolin. It imports no other module. The statement of the same claim in
theory_of_finite_quantum_mechanics was not read before this slice was written; the two are
to be compared afterwards.

Nothing here is about a physical system, a continuum equation or an experiment. The module
states no action and no variation.

## Source comparison

J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum
theory", arXiv:hep-th/9203041, version 1 (17 March 1992; the only version listed),
Section 4, and Section 5.1 footnote 7 for the word "Leibnizian".

The original DER-332 used a paraphrase. The comparison below uses the printed pages 13–14 of §4 in Barbour and Smolin v1. Their graph is a connected simple graph. The extension to disconnected graphs is proved separately. [Primary source](https://arxiv.org/pdf/hep-th/9203041)

| Definition | Source text or formula | Meaning in DER-332 |
| --- | --- | --- |
| Radius-m neighborhood | §4, “the connections between them” | Retain every edge of the graph between the vertices within m steps of the mark. |
| Marked isomorphism | §4, “marked point to the marked point” | The adjacency-preserving bijection sends one root to the other. |
| Relative indifference | §4, “smallest m” | First radius whose two marked graphs differ. |
| Absolute indifference | §4, “maximum value” | For vertex i, maximize Kᵢⱼ over j distinct from i. The code requires each Kᵢⱼ to exist. |
| Second variety | §4, equation (5), V′ = ∑ᵢ 1/Rᵢ | Add the reciprocal absolute indifferences. |

Section 5.1, footnote 7 uses “Leibnizian configurations” in the ring example. Applying the term to graphs is the reconstruction's convention. The source leaves infinite indifference to a separate convention. DER-332 represents an undistinguished pair by absence of a finite K.

A separate finite control retains an edge only if a walk from the root can traverse it within the radius budget. In the triangle with tail 2–3–4, roots 0 and 3 distinguish at radius one under the source reading and at two under the control. Both tables were evaluated by Lean in `two_edge_readings`. The adjacency-power variety and the new graph theorems are documented in [DER-16041](../marked_graph_obligations.md).

## Statements

1. `aut_gives_nbhdIso`: a symmetry `σ` gives a marked isomorphism of the m-step
   neighbourhoods of `i` and `σ i`, for every m. No connectedness.
2. `nbhdIso_gives_aut`: if every vertex is within m steps of `i` and within m steps of `j`,
   a marked isomorphism at m is a symmetry sending `i` to `j`.
3. `leibnizian_asymmetric`: if every two distinct vertices are told apart, the only
   symmetry is the identity. No connectedness.
4. `asymmetric_leibnizian`: in a connected graph whose only symmetry is the identity,
   every two distinct vertices are told apart.
5. `leibnizian_iff_asymmetric`: the two together, for a connected graph.
6. `isK_pos`, `isK_unique`, `isR_pos`: a relative indifference is at least 1 and a pair has
   at most one; an absolute indifference is at least 1. `IsR G i r` requires every other
   vertex to have a relative indifference with `i`, and `r` to be the largest.
7. `harm_le`, `variety_le`: with `harm` the sum of the `1 / r` kept as (numerator,
   denominator), numerator ≤ n × denominator and the denominator is positive. This is
   V' ≤ n.
8. `isK_exists`, `leibnizian_isK`: two vertices told apart at some m have a relative
   indifference. `isR_exists`, `leibnizian_isR`: in a graph on at least two vertices with
   every pair told apart, every vertex has an absolute indifference.
   `leibnizian_variety_le`: such a graph has absolute indifferences r with V' ≤ n. These
   rest on `decNbhdIso`: the maps `Fin n → Fin n` are listed (`funs`, `mem_funs`), so a
   marked isomorphism is decided by searching the list (`nbhdIso_iff_listed`), and
   `least_failure` takes the first m that fails. No `Classical.choice`.
9. Regression, the path 0 − 1 − 2 (`path3`): its ends are exchanged by a symmetry
   (`path3Flip_aut`) and never told apart (`path3_ends_iso`); neither end has an absolute
   indifference (`path3_end_no_R`); it is not a graph with every pair told apart
   (`path3_not_leibnizian`); and K_01 = 1 (`path3_K01`).

Supporting: `within_zero`, `within_succ`, `within_add`, `IsAut.inv`, `IsAut.within`,
`nbhdIso_zero`, `bound_all`, `connected_covers`, `isNbhdIso_iff`, `exists_other`,
`fin_choice`.

## Review of 2026-11-12

An external review of PR #61 found:

1. The id DER-331 was taken by PR #60 (pointing floor) on main. PR #61 registered the graph as DER-332 on main. This extension keeps that ID.
2. The first `IsR` took the largest of the relative indifferences that exist, without
   asking every other vertex to have one. On the path 0 − 1 − 2, K_01 = K_10 = K_12 =
   K_21 = 1 and K_02, K_20 do not exist, but that definition gave R_0 = R_1 = R_2 = 1, so
   `variety_le` applied to a graph that is not Leibnizian. `IsR` now has the clause
   `∀ j, j ≠ i → ∃ k, IsK G i j k`; `path3_end_no_R` is the regression theorem, mutant
   M10 drops the clause and is refuted with `path3_K01`, and the finite check reports
   both readings on the path. The existence of R asked for by the review is
   `leibnizian_isR`.
3. OWE-111 combined five obligations with different discharge criteria. They are now
   OWE-111 to OWE-115, each with its own admission and edge from DER-332.
4. The full unittest run reported 1 failure and 2 errors: those are
   `test_verify_genesis_record`, which needs git history and fails in a shallow clone.
   On a full clone they pass (see the PR text).

The review proposed extending a marked isomorphism to an automorphism, within a component
or by exchanging two components. OWE-113 recorded that proposal. DER-16041 proves the
extension in Lean as `component_iso_extends`.

Task, comparison class and cost measure of the one minimum (K_ij). Task: tell vertex i
from vertex j. Comparison class: all pairs of maps that are inverse to each other on the
two m-step neighbourhoods, send i to j and keep adjacency. Cost measure: the least m at
which no such pair exists.

## What DER-332 established in the original proposal

- DER-332 obtained a symmetry at any radius covering the graph from both vertices and
  proved that a connected graph has such a radius (`connected_covers`). DER-16041
  supplies the bound n − 1 requested in OWE-112.
- Proposed as an assumption: "without connectedness the equivalence is false". That
  sentence was wrong. Two copies of a graph with no symmetry can be swapped, and the
  swapped vertices are also not told apart, so both sides fail together. The finite check
  finds no disagreement on any graph with up to 6 vertices, connected or not. Statement 4
  used connectedness. DER-16041 extended the equivalence to all finite simple graphs.
- DER-332 computed the two readings below for the proposed implication from a discrete
  behavioural quotient (DER-39) to "told apart". DER-16041 proved the implication for a
  readout that counts vertices within the current radius. The current readout and its
  twelve-vertex converse counterexample are described in [DER-16041](../marked_graph_obligations.md).
- Not proposed, added: `isK_unique`.

## Finite check

`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_leibnizian_graph --`, exact integers and fractions.

| n | graphs | connected | connected, no symmetry | connected, all pairs told apart | disagreements (connected / all) |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 | 1 | 1 | 1 | 0 / 0 |
| 2 | 2 | 1 | 0 | 0 | 0 / 0 |
| 3 | 4 | 2 | 0 | 0 | 0 / 0 |
| 4 | 11 | 6 | 0 | 0 | 0 / 0 |
| 5 | 34 | 21 | 0 | 0 | 0 / 0 |
| 6 | 156 | 112 | 8 | 8 | 0 / 0 |

Graphs are counted up to relabelling. At n = 6 the largest V' is 6, reached by one of the
8 graphs; V' never exceeds n.

Regression on the path 0 − 1 − 2: K_01 = K_10 = K_12 = K_21 = 1, K_02 and K_20 do not
exist. The total reading of R (the Lean `IsR`) gives (none, 1, none); the partial reading
(the definition before the review) gives (1, 1, 1). The negative case "an end of the path
has an absolute indifference" is refused.

Two step-by-step readings of a vertex, compared with "told apart":

- Reading A (neighbour counts): the coarsest partition in which two vertices of one part
  have the same number of neighbours in every part.
- Reading B (reach sizes): the sizes of the sets reached by exactly k steps, k = 0..2n.

At n = 6, reading A separates all vertices on all 8 graphs and reading B on 7 of them.
Neither reading ever separates all vertices of a graph that has a symmetry. On a 12-vertex
graph with 3 neighbours at every vertex and no symmetry, every pair is told apart by
marked neighbourhoods (the largest K_ij is 3), reading A gives 1 part and reading B gives
5 parts. So under either reading, "every vertex has its own record" is strictly stronger
than "told apart by marked neighbourhoods": it implies it on every graph checked and the
12-vertex graph shows it is not implied by it. This is a finite check and a written
argument, not a Lean statement.

## Mutations

`code/rust/src/checks/checks_g08/tests/test_leibnizian_graph_mutations.rs`, 12 mutants, each fails to compile; 5 of them
are also refuted inside the mutant by a concrete counterexample (the path on 3 vertices,
the graph with no vertices, the graph with one vertex, the list `[2, 2]`). M10 drops the
totality clause of `IsR`, M11 drops "at least two vertices" from `leibnizian_isR`, M12
empties the list of maps from `Fin 0`. The docstring of the test lists the variants
left out because the changed statement is still true or not known to be false.
