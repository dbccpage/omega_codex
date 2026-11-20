# [TFQ-2640] Graph variety: Leibnizian graphs are the asymmetric graphs

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC`
> **Parent record**: `TFQ-2639`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

For the graph model of Barbour and Smolin (Sec. 4): the m-th neighbourhood of a point i of a connected graph on N points is the graph induced on the points within m steps of i, with i marked; K_ij is the least m at which the marked neighbourhoods of i and j are not isomorphic; R_i = max over j != i of K_ij; V' = sum_i 1/R_i. Everything here is finite: the graphs on N points form a set of 2^(N(N-1)/2) elements, each K_ij is an integer at most N - 1 or undefined, and V' is an exact fraction. A connected graph is Leibnizian (every K_ij defined) if and only if its automorphism group is trivial. Proof: an automorphism sending i to j restricts to a marked isomorphism of the m-th neighbourhoods for every m, so K_ij is undefined; if no automorphism sends i to j, the (N - 1)-th neighbourhoods are the whole graph marked at i and at j and are not isomorphic, so K_ij <= N - 1. Exhaustive check for N <= 6: no connected Leibnizian graph for 2 <= N <= 5; for N = 6, 5760 labelled graphs, which is 8 unlabelled graphs; over these 8 graphs V' takes the value 4 once, 5 six times and 6 once, so the largest variety V' = 6, the bound V' <= N, is attained by exactly one graph up to isomorphism (720 labelled copies): at N = 6 maximal variety selects a unique graph.

## Evidence

Exact enumeration of every labelled graph on N <= 6 points (integers and fractions, no floating point); the number of unlabelled graphs at each value of V' for N = 6 is asserted by the check (labelled count divided by 6!, exact because the automorphism group is trivial); the proof in the statement is prose (Derived), checked against the enumeration for N <= 6.

Lean:

- none

Exact checks:

- `dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py`

Rust:

- `code/rust/src/variety_graph/lib.rs::six_points_variety_distribution_has_a_unique_maximizer`

## Limits

This Python check covers N <= 6 only; N = 7 (2^21 labelled graphs) is enumerated in Rust by VAR-GRAPH-CENSUS-N7-RUST, and the equivalence for every N is in Lean in VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN, with an unbounded radius (that K_ij <= N - 1 suffices is not proved in Lean, B-FIN). The count 8 agrees with the published count of asymmetric connected graphs on six points (OEIS A124059, Supplied). Uniqueness of the maximizer is shown for N = 6 only; whether maximal variety selects a unique graph for larger N is not decided here. Corrected 2026-11-11 after review: an earlier version of this record stated that the maximum was not unique, from a check that found the largest value without counting the graphs that attain it. Barbour and Smolin count K from their own indexing; a shift of one changes the numbers, not the equivalence. The N = 6 distribution {4: 1, 5: 6, 6: 1} over 8 unlabelled graphs, with one graph at the maximum, is also asserted by a Rust test (six_points_variety_distribution_has_a_unique_maximizer, crate tfqm_variety_graph), recorded with its crate in dag/derivations/evidence/least_action/verification.json.

The full record of the source, with what is finite, what is shown and what each continuum step costs, is in [tfq_2639_variety_barbour_smolin_1992.md](tfq_2639_variety_barbour_smolin_1992.md).
