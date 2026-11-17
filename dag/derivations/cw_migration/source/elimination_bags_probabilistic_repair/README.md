# Constructing probabilistic repair bags by elimination

The archived probabilistic repair objective can be evaluated exactly on a running-intersection decomposition that contains every observed scope. This derivation constructs such a decomposition from an elimination order. [Archived objective, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Number the ordered measurements by their elimination rank. Form the initial graph by adding an edge between every pair that occurs in an observed scope. At rank \(i\), write \(N_i\) for all neighbors with rank greater than \(i\). Emit \(B_i=\{i\}\cup N_i\), add all missing edges among \(N_i\), and eliminate \(i\). If \(N_i\ne\varnothing\), use \(p(i)=\min N_i\) as the parent. Otherwise use a root. All emitted parents precede their children when the bags are listed in reverse elimination order.

To verify the running-intersection condition, every \(B_j\) contains only vertices of rank at least \(j\). Consequently \(i\) is absent from the bags already emitted in reverse order. Any shared variable of \(B_i\) lies in \(N_i\). Every member of \(N_i\) other than \(p(i)\) survives until \(p(i)\) because its rank is greater than \(p(i)\). The fill at \(i\) made it adjacent to \(p(i)\), and that edge persists between surviving vertices. Thus all shared variables lie in \(B_{p(i)}\). If \(N_i\) is empty there are no shared variables.

For each nonempty observed scope use the bag at its least rank. The original clique edges to the other members survive to that rank, proving containment. An empty observation can be assigned to any bag. If the order is empty and every observation has empty scope, a single empty bag suffices. Lean checks the persistence, parent-containment, forest, and assignment results. The containing-bag budget equivalence then applies to the generated scopes.

Rust validates that the order consists of distinct valid measurements and covers all observations. It allows extra isolated measurements and rejects a bag that exceeds the supplied size cap before filling its neighbors. The order determines both the filled graph and the cap check. On a star with four leaves, eliminating the leaves first yields maximum bag size two, while eliminating the center first yields size five.

The bounded regression checks all 64 simple graphs on four vertices under all 24 elimination orders. A CHSH integration fixture infers its bags from four variables, solves the resulting LP in a 130-measurement ambient space, and replays the \(94/125\) certificate and all observed marginals. Other fixtures cover invalid orders, disconnected roots and empty scopes.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/elimination.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Exact bag LP](../bag_decomposed_probabilistic_repair/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
