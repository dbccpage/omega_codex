# Zed feasibility for Omega Boolean problems

`omega_zed_solver::solve_binary(&problem)` takes the same validated [`BooleanProblem`](../solver_sat_dpll.rs) that Omega sends to DPLL. A successful call returns `Some(bits)` for SAT and `None` for UNSAT. Errors distinguish an unsupported source constraint, an upstream refusal and a model that fails Omega’s original clauses.

Each variable is an integer between zero and one. An exclusion becomes `x + y ≤ 1`. A two-member exact-one context adds `x + y ≥ 1`, and a singleton forces `x = 1`. The adapter uses the MIT-licensed [Zed integer solver at the pinned revision](https://github.com/zedlanguage/zed/blob/d6d5d044d63629aa0ecc4795536b8d0aa196f0dc/crates/zed-domains/src/utvpi.rs). Its workspace shares a lockfile with the [witnessed-pair experiment](../../../../experiments/computation/sat_solver/zed_witnessed_pairs/). The core workspace can resolve and build offline without a Zed checkout.

| Existing operation | Use of Zed |
| --- | --- |
| Boolean feasibility with exclusions, singletons and pairs | The adapter can replace the DPLL feasibility call when any valid assignment suffices. Model choice can differ. |
| Wider exact-one contexts, DPLL node budgets, deletion-minimal cores | Use `BooleanProblem::solve` or `deletion_minimal_unsat_core` for these contracts. Zed reports the source ID when an input is too wide. |
| [DIMACS core localization](../solver_sat_unsat_core.rs) | The current localizer is a stub. Arbitrary clause widths, clause labels and core extraction need a separate implementation. |
| [Rational graph potentials](../solver_graph_potentials.rs) and [exact simplex](../solver_lp_exact_simplex.rs) | The graph solver transports positive rational ratios. The LP solver optimizes a rational objective. Both require operations beyond integer pair feasibility. |

Run from the repository root. The initial fetch populates Cargo's cache for the adapter.

```sh
cargo fetch --locked --manifest-path code/rust/solvers/zed/Cargo.toml
cargo test --offline --locked --manifest-path code/rust/solvers/zed/Cargo.toml -p omega_zed_solver
cargo run --offline --locked --manifest-path experiments/computation/sat_solver/zed_witnessed_pairs/Cargo.toml
```

The differential test checks every combination of three singletons, three exclusions and three two-member exact-one contexts on three variables against both enumeration and DPLL. The experiment checks all 1,024 simple labelled graphs on five vertices. These are correctness checks. A speed comparison needs a separate workload and measurements.
