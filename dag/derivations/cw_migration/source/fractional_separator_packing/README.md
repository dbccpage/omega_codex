# Fractional separator bounds for a finite cover

The archived repair objective is the sum of the entrywise absolute differences between observed context tables and the marginals of a joint distribution. We allow a nonnegative coefficient \(c_i\) for each context's total cost. Taking every \(c_i=1\) recovers the archived objective. [Archived definition, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

For a chosen pair \(e=(i,j)\), write \(d_e\) for the distance between the observed marginals on the full shared scope. Let \(r_i\) be the cost at context \(i\) for a candidate joint repair. The two repaired tables come from the same joint law, so their shared marginal agrees. The two-context contraction and triangle bound gives \(d_e\le r_i+r_j\). Summing the scaled inequalities and collecting terms gives
\[
\sum_e \lambda_e d_e \le \sum_e \lambda_e(r_i+r_j)
=\sum_i r_i\sum_{e\ni i}\lambda_e
\le \sum_i c_i r_i
\]
whenever \(\lambda_e\ge0\) and the total incident weight is at most \(c_i\) at each context. This holds on arbitrary finite covers and for every candidate joint law.

The best bound for the supplied pairs is a fractional packing LP. A nonnegative price vector \(y\) covers the pairs when \(y_i+y_j\ge d_e\) on every pair. The same incidence inequality gives \(\sum_e\lambda_e d_e\le\sum_i c_i y_i\). A feasible packing and feasible prices with equal objective values certify optimality within this family. Rust minimizes the price objective, obtains the packing weights from the dual, and checks feasibility and equality in the original rational units.

For three one-measurement contexts concentrated on distinct ternary outcomes, the three discrepancies are all two. Packing weights \(1/2\) and covering prices \(1\) give matching objectives of three with unit capacities. Every integral matching can choose at most one edge and gives at most two. The full joint optimum is four because \(\sum_i 2(1-q_i)=4\) for any normalized law on three outcomes. On an inconsistent binary parity cycle the overlaps all agree, the packing bound is zero, and the exact joint optimum is positive. The Rust tests replay both examples, check rational coefficients and malformed certificates, and exercise a cover with 130 ambient measurements without constructing global words.

Lean checks the incidence identity, the weighted inequality, its probabilistic specialization using pair projections, and the price upper bound. Saturating the price bound certifies the packing optimum. Establishing the global repair optimum requires additional evidence.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/separator_packing.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Two-context lower bound](../two_context_probabilistic_repair/README.md) · [Full exact LP](../probabilistic_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
