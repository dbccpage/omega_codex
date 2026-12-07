# Exact recovery by pricing omitted kernel columns

For common-mass fine rows \(p_t(x)\) and deterministic report rows \(r_{tj}\), the unrestricted overlap LP uses stochastic kernel entries \(k_{jx}\), a common error allowance, and overlap variables capped by \(p_t(x)\) and \(\sum_jr_{tj}k_{jx}\). The two caps give the actual overlap at their minimum. By the [overlap allowance argument](../minimax_fiber_recovery/README.md), minimizing the allowance and dividing by the common row mass gives uniform deficiency. Zero target cells have zero overlap for every kernel and need no overlap variables.

Begin with the recovery columns where \(x\) is in report \(j\)'s fiber. Keep all overlap, slack, allowance, and equality rows, including every report's normalization row. At each solve, the master primal with omitted entries set to zero is feasible for the full LP and has the same cost. Every larger master also remains feasible by extending the previous solution with zero entries.

For a verified master dual, let \(\lambda_j\) price report normalization and \(-a_{tx}\) price the recovery cap on overlap at \((t,x)\). The transpose entry of a recovery column \((j,x)\) is

\[
\lambda_j+\sum_t r_{tj}a_{tx}.
\]

The cost of that column is zero. If the score is positive, the column is absent because every included column has already passed dual feasibility. Add the most violated column for each report with a violation, choosing the smallest fine index on ties. Every nonterminal solve adds at least one new column, so there are at most \(1+(m-1)n\) solves when the number of reports is \(m\) and the fine alphabet size is \(n\). Degeneracy may prevent an individual addition from strictly decreasing the optimum.

When no positive score remains, the master dual is feasible for the full LP. The unchanged primal and dual objectives match, so the reconstructed kernel is unrestricted-optimal. This strengthens the [one-step price repair](../cross_fiber_dual_bound/README.md) by adding columns and reoptimizing until there is no repair penalty.

[Lean](../../../lean4/BoundedLoss.lean) checks zero-extension for a sum, that a violation on a zero-cost kernel column excludes it from the current master, the combined full dual feasibility, and the signed integer comparison with every full primal under a matching certificate. The construction and finite iteration argument are given above.

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) shares the overlap LP builder and pricing logic with the fiber-restricted solver. It verifies each master certificate and replays the final kernel on the original rows. It checks tableau limits before allocating solver tableaus and charges all pivots to one budget. Each master is solved from scratch. The [tests](../../../code/rust/tests/task_compression.rs) compare exact results with the general LP on all 31 subfamilies of five rows, require a strict improvement with omitted columns still absent on some instances, and test the cumulative pivot limit.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
