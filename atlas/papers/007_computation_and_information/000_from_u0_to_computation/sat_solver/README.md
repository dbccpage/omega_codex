# Frobenius and the “world’s fastest SAT solver” claim

On November 21, 2026, Luke Hutchison announced Frobenius. He said Neon helped him turn earlier Boolean-circuit solver work into a hybrid SAT solver, and claimed an average speed advantage of thousands of times over leading solvers. By November 30 he had published inputs, baseline versions and per-instance results. The timings below are his. [Original announcement](https://x.com/LH/status/2124247270824812710) · [Benchmark repository at the reviewed revision](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/README.md#highlighted-solver-summary)

## What we could check

We checked the 22 published Hamiltonian-cycle (HAMD) rows. Hutchison reports running five solvers on the same flat CNF inputs, on one core of a Ryzen 9 5950X, with a 15-second limit. Frobenius has the lowest reported time on all 22. Summing the rows under the stated PAR-2 rule gives the following comparison. [Per-instance timings and verification column](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/benchmarks/combinatorial/hamd-hamiltonian-cycle/README.md#benchmark-results)

| Solver | Solved | Timeouts | Total PAR-2 |
| --- | ---: | ---: | ---: |
| Frobenius | 22 | 0 | 140.19 ms |
| Kissat 4.0.4 | 18 | 4 | 140,869.50 ms |

The resulting ratio is about **1,005×**. Four Kissat timeouts contribute 120,000 ms because PAR-2 charges twice the limit for each timeout. The score rewards solving within the budget. How long Kissat would have taken on those four instances remains unknown. On one instance both finished, `hamd_snark_j5_unsat`, the reported times were 1.75 ms and 32.2 ms, about **18.4×**. [Published rows and scoring rule](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/README.md#highlighted-solver-summary) · [HAMD table](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/benchmarks/combinatorial/hamd-hamiltonian-cycle/README.md#benchmark-results)

We also decompressed `hamd_broken_crown_n8_v31_k1_sat.cnf.xz`, solved it independently with Z3 4.13.3, and evaluated every original DIMACS clause against its assignment. All **1,162 clauses** were satisfied by the returned **505-variable** model. The decompressed input’s SHA-256 was `5ed66939ce4438679942c09345bc7fb8d841d6809efe04125d279f2473966ee3`. This checks one published SAT verdict. [Pinned input](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/benchmarks/combinatorial/hamd-hamiltonian-cycle/cnf-orig/hamd_broken_crown_n8_v31_k1_sat.cnf.xz) · [Expected verdicts](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/benchmarks/combinatorial/hamd-hamiltonian-cycle/expected.tsv)

## What remains open

The published runner expects a separate Frobenius checkout. We did not independently time it. The next informative test would freeze the solver builds before an independent evaluator selects held-out instances, then run identical inputs under the same resource limits, publish per-instance logs, and check SAT assignments and UNSAT proofs. That would show how much of the reported advantage carries beyond these families. A finite benchmark also leaves the worst-case complexity of SAT open. [Runner instructions](https://github.com/lukehutch/SAT-benchmarks/blob/b40ea6e233ce894555433c3052c1a5fa943c6bc3/src/BENCHMARK_RUNNER.md) · [Computation experiment on formula encodings](../dag/derivations/network_encodings.md)

## Using Zed in Omega Codex

Hutchison also publishes the MIT-licensed Zed language and its Rust integer constraint solver. We pinned both to `d6d5d044d63629aa0ecc4795536b8d0aa196f0dc` for a replay of the [witnessed-difference experiment](../witnessed_difference_erasure/README.md). The benchmark runner still requires a separate Frobenius executable or checkout. [Zed license](https://github.com/zedlanguage/zed/blob/d6d5d044d63629aa0ecc4795536b8d0aa196f0dc/LICENSE) · [Integer solver](https://github.com/zedlanguage/zed/blob/d6d5d044d63629aa0ecc4795536b8d0aa196f0dc/crates/zed-domains/src/utvpi.rs)

The [Zed source](zed_witnessed_pairs/difference.zed) expresses two rules. A named pair must have different Boolean values. An erased triple accepts any assignment containing both values. The [Rust replay](zed_witnessed_pairs/src/main.rs) executes all four pair inputs and all eight triple inputs through the Zed reference kernel. For named pairs it also encodes each graph edge as `x + y = 1` on integer variables bounded to zero or one, then calls the [Omega Zed adapter](../../../../../code/rust/solvers/zed/). On all 1,024 simple labelled graphs on five vertices it agreed with independent Boolean enumeration. It returned 376 satisfying assignments, one per satisfiable graph. Each assignment passed a direct check on every vertex and edge. The other 648 graphs had no colouring. The triple check covers the truth table of one report. Solving a conjunction of erased triples is a further experiment.

Run the [example](zed_witnessed_pairs/Cargo.toml) from the repository root with Rust and Cargo. The first run fetches the pinned dependencies.

```sh
cargo run --locked --manifest-path experiments/computation/sat_solver/zed_witnessed_pairs/Cargo.toml
```
