# Telling vertices apart by marked neighbourhoods (third slice of the three-principles study)

Module: `lean4/WitnessedDifference/LeibnizianGraph.lean`, DAG node DER-332.
Receipt: `docs/wdp_leibnizian_graph_verification.json` (18 theorems; 16 use no axiom, 2 use
`propext` only).
Finite check: `scripts/check_leibnizian_graph.py`, label FINITE_COMPUTATION.
Owed: OWE-111.

This is the third slice of the study "Three action principles, one witness?" (2026-11-11).
It rebuilds, from a graph given as a finite adjacency table and nothing else, the graph
model of Barbour and Smolin. It imports no other module. The statement of the same claim in
theory_of_finite_quantum_mechanics was not read before this slice was written; the two are
to be compared afterwards.

Nothing here is about a physical system, a continuum equation or an experiment. The module
states no action and no variation.

## Source, and what is Supplied

J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum
theory", arXiv:hep-th/9203041, version 1 (17 March 1992; the only version listed),
Section 4, and Section 5.1 footnote 7 for the word "Leibnizian".

The paper could not be downloaded by this slice. A reader that had the full text returned a
paraphrase and three short quoted fragments. All definitions below are therefore Supplied
and not checked against the text word for word. This is an open item of the slice.

| Symbol | Paraphrase used | Fragment returned as a quote |
| --- | --- | --- |
| m-step neighbourhood of i | the vertices within m steps of i, with i marked | "the subgraph N_i^m of G that consists of only the vertices within m steps of i" |
| marked isomorphism | one-to-one, onto, keeps lines, sends mark to mark | none |
| K_ij, relative indifference | least m at which the m-step neighbourhoods of i and j are not isomorphic | "relative indifference of i and j" |
| R_i, absolute indifference | largest K_ij over j other than i | "absolute indifference, R_i, to be the maximum value of K_ij" |
| V' (eq. 5) | sum over i of 1 / R_i | none |

Readings chosen here, each a declared assumption:

1. The neighbourhood is the induced table on the vertices within m steps: every line of
   the graph between two such vertices belongs to it. The other reading, keeping only the
   lines that lie on a path of at most m steps from i, is not treated.
2. "Leibnizian" is the paper's word for its ring model. Using it for graphs (every two
   distinct vertices are told apart at some m) is this slice's extension.
3. When no m tells i and j apart, K_ij has no value. The paper's alternative for the ring
   model, a large constant, is not used.
4. The other variety of the paper (eqs. 1 to 4, a sum of distances between rows of powers
   of the adjacency table) is not treated.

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
   at most one; an absolute indifference is at least 1. `IsR` holds at a vertex only when
   that vertex has a relative indifference with every other vertex.
7. `harm_le`, `variety_le`: with `harm` the sum of the `1 / r` kept as (numerator,
   denominator), numerator ≤ n × denominator and the denominator is positive. This is
   V' ≤ n.

Supporting: `within_zero`, `within_succ`, `within_add`, `IsAut.inv`, `IsAut.within`,
`nbhdIso_zero`, `bound_all`, `connected_covers`.

Task, comparison class and cost measure of the one minimum (K_ij). Task: tell vertex i
from vertex j. Comparison class: all pairs of maps that are inverse to each other on the
two m-step neighbourhoods, send i to j and keep adjacency. Cost measure: the least m at
which no such pair exists.

## Differences from the proposal

- Proposed: a marked isomorphism at n − 1 steps gives a symmetry. Stated: at any m that
  covers the graph from both vertices, and a connected graph has such an m
  (`connected_covers`). The bound n − 1 is not stated.
- Proposed as an assumption: "without connectedness the equivalence is false". That
  sentence was wrong. Two copies of a graph with no symmetry can be swapped, and the
  swapped vertices are also not told apart, so both sides fail together. The finite check
  finds no disagreement on any graph with up to 6 vertices, connected or not. Statement 4
  uses connectedness in its proof; the statement without it is owed (OWE-111).
- Proposed: the one-way implication from a discrete behavioural quotient (DER-39) to
  "told apart", in Lean. Not stated. DER-39 needs one next state per context and a vertex
  has several neighbours, so a reading must be chosen first. Two readings were computed
  instead (below). The Lean statement is owed (OWE-111).
- Not proposed, added: `isK_unique`.

## Finite check

`python3 scripts/check_leibnizian_graph.py`, exact integers and fractions.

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

`tests/test_leibnizian_graph_mutations.py`, 9 mutants, each fails to compile; 3 of them are
also refuted inside the mutant by a concrete counterexample (the path on 3 vertices, the
graph with no vertices, the list `[2, 2]`). The docstring of the test lists the variants
left out because the changed statement is still true or not known to be false.
