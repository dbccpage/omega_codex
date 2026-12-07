# Exact joint feasibility on binary cycles with arbitrary singleton marginals

The archived empirical model asks for a joint law reproducing the compatible local rows. For an ordered binary cycle, let \(T_i(a,b)\) be its normalized nonnegative probability table on edge \(i\to i+1\), with the final endpoint identified with vertex zero. Require the incident tables to agree on each vertex marginal. The derivation allows unequal probabilities at the two endpoints and arbitrary rational singleton biases. [Archived empirical-model definitions, lines 36–41](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Open the cycle into a path with a final copy of vertex zero. Let \(m=\Pr(X_0=1)\) and \(x_i=\Pr(X_0=1,X_i=1)\). On edge \(i\), the part of the table with anchor bit one is a subflow \(F_i\) with \(0\le F_i(a,b)\le T_i(a,b)\), row masses \(m-x_i,x_i\), and column-one mass \(x_{i+1}\). The rest of the table is \(T_i-F_i\). If the old mass is reachable in \([L,H]\), the exact next interval, for \(t_{ab}=T_i(a,b)\), is
\[
\begin{aligned}
L'&=\max(0,m-t_{00}-t_{10},m-H-t_{00},L-t_{10}),\\
H'&=\min(m,t_{01}+t_{11},H+t_{01},m-L+t_{11}).
\end{aligned}
\]
The initial interval is \([m,m]\). A cycle joint law exists exactly when the final interval contains \(m\).

For a fixed old mass \(x\), each row of \(F_i\) independently assigns its mass to the two destination columns within their capacities. The lower endpoint for the sum of the column-one allocations is \(\max(0,m-x-t_{00})+\max(0,x-t_{10})\). Its upper endpoint is \(\min(m-x,t_{01})+\min(x,t_{11})\). Eliminating \(x\in[L,H]\) gives the projected interval above. For any admitted \(y\), a predecessor is \(x=\max(L,m-t_{00}-y,y-t_{01})\). Assign \(F_i(0,1)=\max(0,m-x-t_{00},y-\min(x,t_{11}))\), use \(F_i(1,1)=y-F_i(0,1)\), and fill the other column from the row masses. This supplies the interval witnesses for backward reconstruction.

The reconstructed tables \(F_i,T_i-F_i\) on anchor, edge-left, and edge-right form a path of triple contexts. Neighboring triples agree on their common pair of anchor and current vertex. Conditional coupling glues them while preserving all earlier marginals. In the opened path the anchor and first vertex agree by construction, and the final copy has the same marginal \(m\) as the anchor. At closing mass \(m\), their two off-diagonal cells are zero. The joint law therefore identifies the final copy with vertex zero in every positive atom. Conversely any cycle joint law gives valid subflows by restricting each edge to the event \(X_0=1\).

Rust reconstructs the triples and reuses the checked running-intersection implementation. It returns a factored joint law or the separating final interval. The solver uses a linear number of rational operations and a linear number of stored table entries. Tests compare with the general exact LP on all 40 half-grid triangle families whose singleton marginals match, replay a heterogeneous biased four-cycle, and query a joint atom on a 130-vertex cycle. In the biased obstruction fixture all singleton probabilities of one are \(1/3\). Two edges enforce equality and the third has zero \(11\) probability, so the final interval is \([0,0]\).

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/biased_cycle.rs) · [Rust tests](../../../code/rust/tests/biased_cycle.rs) · [Running-intersection coupling](../probabilistic_running_intersection/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test biased_cycle
~~~
