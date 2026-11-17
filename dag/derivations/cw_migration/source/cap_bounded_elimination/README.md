# Exact elimination subject to a bag-size cap

Let \(V\) be the distinct measurement IDs occurring in the observed scopes. For each order \(\pi\) of \(V\), run [elimination with fill](../elimination_bags_probabilistic_repair/README.md) and let \(B_i(\pi)\) be its bags. The test for a cap \(k\) is
\[
\operatorname{fits}_k(\pi) \iff \max_i |B_i(\pi)| \le k,
\]
where an empty family has maximum zero.

The Lean enumeration inserts the first input element at every position in each recursively enumerated suffix permutation. For completeness, take any permutation, remove one occurrence of the first input element, and use induction on the remaining order. Soundness follows because insertion at every position preserves the permutation relation. The proof then covers search with any Boolean acceptance predicate. A returned order passes the predicate, and a completed search has no answer exactly when every permutation fails it.

The Rust search visits the same set of orders in lexicographic order, starting from sorted distinct IDs. A nonincreasing suffix is already maximal for its prefix. The rightmost possible pivot and smallest larger suffix element make the least possible increase, and reversing the remaining suffix gives the least completion. The implementation evaluates each order with the existing bag constructor. It returns the first accepted order and its bags. An invalid scope is reported before searching. The search considers only observed IDs, so unobserved ambient measurements do not enlarge the search. Empty scopes admit an empty order at cap zero.

The search is exact and intended for small graphs. In the worst case it checks \(|V|!\) orders and keeps one candidate at a time. Lean verifies the enumeration and acceptance logic. Rust fixtures exercise the lexicographic traversal and the concrete fill-based cap check. The four-cycle requires a bag of size three, and a star with its center first in ID order exercises advancement past rejected orders.

[Lean proof](../../../lean4/CapBoundedElimination.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/elimination.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs)
