# Exact probabilistic repair for two contexts

The archive defines the probabilistic repair cost as the entrywise \(L_1\) distance from observed context tables to the marginals of a nonnegative normalized joint law. This derivation evaluates that objective for a two-context cover. [Archived objective, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

The global word splits into \((s,a,b)\), with \(s\) shared, \(a\) left-only and \(b\) right-only. For observed tables \(P(s,a)\), \(R(s,b)\), write their separator marginals as \(p(s)\) and \(r(s)\). A candidate joint law has projections \(U,V\) and a common separator marginal \(m\), since either order of summation over \(a,b\) gives the same total. In each fiber, the absolute value of the sum of residuals is at most the sum of their absolute values. Consequently
\[
\sum_s|p(s)-r(s)| \le \sum_{s,a}|P(s,a)-U(s,a)|+\sum_{s,b}|V(s,b)-R(s,b)|.
\]

Define the conditional law \(K_s\) by \(K_s(b)=R(s,b)/r(s)\) for \(r(s)>0\). For a zero fiber choose a point mass at a fixed private word \(b_0\). The private-word set always has an all-zero word, including the empty word for a wholly shared right scope. Nonnegativity implies every cell of a zero fiber is zero, so \(R(s,b)=r(s)K_s(b)\) in both cases. The law
\[
J(s,a,b)=P(s,a)K_s(b)
\]
is nonnegative and normalized. Its left marginal is \(P\) and its right marginal is \(p(s)K_s(b)\). The right repair cost in fiber \(s\) is \(\sum_b |(p(s)-r(s))K_s(b)|=|p(s)-r(s)|\), giving equality in the lower bound. A disjoint pair has a unit separator mass on the empty word and costs zero.

Lean uses finite lists of shared and private words, with a designated member of the duplicate-free right list. The exact theorem gives an attaining normalized joint and bounds every candidate joint table. Rust validates both normalized input tables, projects in the right table's shared-coordinate order, and places zero-fiber mass in the lexicographically first compatible cell. The joint uses the original left table and the right conditional factors. Ambient measurements outside either context take value zero.

The tests independently replay the marginals and compare the positive optimum to the full rational LP. They also cover reordered separators, redistribution on positive fibers, a newly populated zero fiber, empty and fully shared separators, and exact queries with 130 ambient measurements.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/running_intersection.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [General repair LP](../probabilistic_gluing/README.md) · [Running-intersection gluing](../probabilistic_running_intersection/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
