# Edge-disagreement criterion for binary cycles

An empirical cycle has normalized nonnegative binary tables on its successive edges, with matching singleton marginals at every vertex. The archived setting asks whether such locally compatible tables have a single joint law. For binary cycles, the edge disagreement probabilities decide this question once the singleton consistency check passes. This holds even when the shared marginals are biased. [Archived empirical-model definitions, lines 36–41](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(m=\Pr(X_0=1)\), \(p_i=\Pr(X_i=1)\), and \(b_i=\Pr(X_i\ne X_{i+1})\). Open the cycle by duplicating vertex zero. If \(x_i=\Pr(X_0=1,X_i=1)\), then the disagreement mass between the anchor and current vertex is \(m+p_i-2x_i\). The possible disagreement masses for a two-bit table with means \(m,p\) are restricted by the Fréchet bounds
\[
F(m,p)=[\max(m-p,p-m),\ \min(m+p,2-m-p)].
\]

Independently of the singleton means, start a parity interval at \([l,h]=[0,0]\) and update on edge disagreement \(b\) by
\[
l'=\max(0,l-b,b-h),\qquad h'=\min(1,h+b,2-l-b).
\]
The actual anchor-to-current disagreement interval at each vertex is exactly the intersection of this parity interval with \(F(m,p_i)\).

To see this, reflect the two endpoint bounds in the anchor-subflow recursion by \(x_i\mapsto m+p_i-2x_i\). With an actual disagreement interval \([a,c]\) at vertex \(i\), the next lower bound is \(\max(F_{\rm lo}(m,p_{i+1}),a-b,b-c)\) and the next upper bound is \(\min(F_{\rm hi}(m,p_{i+1}),c+b,2-a-b)\). Substituting \(a=\max(F_{\rm lo}(m,p_i),l)\) and \(c=\min(F_{\rm hi}(m,p_i),h)\) gives the projected parity interval clipped at the new vertex. The four inequalities \(p_{i+1}-p_i\le b\), \(p_i-p_{i+1}\le b\), \(b\le p_i+p_{i+1}\), and \(b\le 2-p_i-p_{i+1}\) follow from the four nonnegative edge cells. They make the clipping at the old vertex redundant in the update. [Anchor-subflow proof](../biased_cycle_feasibility/README.md).

At the final copy, \(p_n=m\), so \(F_{\rm lo}(m,m)=0\). The minimum attainable endpoint disagreement is therefore the final parity lower bound. It vanishes exactly when the cycle has a joint law. The interval construction attains the minimum. Any two locally consistent tables with the same edge disagreements thus have the same cycle feasibility, including a table and its symmetrization with uniform singletons.

Rust validates the original tables and computes the exact minimum using only their disagreement rates and two interval endpoints. The tests compare this scalar against the anchor-subflow obstruction for all 40 consistent half-grid triangle families, compare each with its uniform-singleton symmetrization, and reproduce a biased obstruction with minimum endpoint disagreement \(2/3\).

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust solver](../../../code/rust/src/deficiency_lp/probabilistic_gluing/biased_cycle.rs) · [Rust tests](../../../code/rust/tests/biased_cycle.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test biased_cycle
~~~
