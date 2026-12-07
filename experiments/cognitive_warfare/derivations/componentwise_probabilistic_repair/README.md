# Exact probabilistic repair by cover components

The archived probabilistic defect is the entrywise \(L_1\) distance from the observed context tables to the marginals of a nonnegative normalized joint law. Separate the measurements into connected components of the cover: two measurements are linked whenever they occur in a common context. Every nonempty context belongs to one component. Each empty context has one cell of mass one. [Archived objective, lines 65–67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(q_j\) be the restriction of a candidate joint law \(q\) to component \(j\), and let \(L_j\) sum the absolute discrepancies over that component's cells. Projection preserves normalization and nonnegativity. Each context marginal depends only on its component's projected law, so
\[
L(q)=\sum_j L_j(q_j)\ \ge\ \sum_j\min_{\nu_j} L_j(\nu_j).
\]
For attaining laws \(q_j^*\), the product \(\bigotimes_j q_j^*\) realizes each projection because all other factors sum to one. Its cost is the displayed lower bound. Thus the component minima add. The same identity shows that any global law is optimal exactly when all its component projections are optimal. A product witness is available whenever each component has an optimum.

Lean checks the projection and product identities, both directions of the optimality criterion, and optimum additivity over any finite binary tree of component problems. The cell types of different components can differ. Rational normalized input tables use the existing exact marginal LP to attain the minima at the leaves. [Exact marginal LP](../probabilistic_gluing/README.md) · [Conditional coupling used for products](../probabilistic_running_intersection/README.md).

Rust finds components by following shared measurements and solves the existing exact LP for each one. It exposes each component's measurement order, context order, and primal-dual certificate. Repaired cells are returned in input order. The largest tableau is bounded per component, and pivot usage is bounded across the entire solve. The joint witness stores one table per component and obtains a full-word probability by multiplying the corresponding masses. Measurements absent from the cover are assigned outcome zero.

Tests compare the componentwise optimum with a full exact LP on interleaved contexts, replay every component certificate, and independently recompute the marginals of the factored law. A cover of 130 independent binary measurements has an exact joint-word probability \(2^{-130}\) while keeping each tableau small. The tests also check exhaustion of the shared pivot budget and the fixed marginal of an empty context.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/componentwise.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
