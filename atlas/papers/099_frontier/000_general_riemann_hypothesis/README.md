# Riemann hypothesis experiments

| Start here | What it contains |
| --- | --- |
| [Modulus-one corollary](../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md#7-a-signed-prime-sum-at-modulus-one) | Paper §7 and its analytic appendix derive the bounded Gaussian prime sum and its unit-window consequences from the checked critical-line theorem. |
| [Dirichlet GRH replay](docs/grh-replay.md) | The five theorem statements, local Rust kernel comparison, exact arithmetic tests, and terms for further compression. |
| [Primitive differences, quotient height, and auxiliary primes](docs/grh-projection/) | Three studies of the compact GRH estimate, with a Lean counterexample and exact rational checks. |
| [Compact Lean source](lean4/grh-compact/) and [comparison of editions](docs/grh-compression.md) | The accepted 49,372-point entry and a reproducible comparison with three other editions. |
| [Laboratory status](docs/CURRENT_STATUS.md) | The laboratory's open RH claim, reviewed findings, and links to its evidence. |
| [Reviews](docs/reviews) and [arithmetic research notes](docs/mssn_tower_arithmetic_research/README.md) | The review history and the separate exploratory notes. |
| [Python laboratory](code/python) | The reference implementations, 48 experiment entry points, tests, and the inputs and receipts they resolve by relative path. |
| [Rust kernels](code/rust/src/lib.rs) and [integration tests](code/rust/tests) | Primitive-character descent, the exact Schoenfeld interval checker, and the original panel and spline kernels. |
| [Upstream Lean project](lean4/riemann-hypothesis/README.md) | The GRH source snapshot, build configuration, and its own attribution. |
| [Borrowed code, Lean and MIT verification](docs/grh-sources.md) | Reproduce the Schoenfeld finite certificate and trace the original GRH proof, shorter editions, and community tools to their sources. |
| [Laboratory Lean project](lean4/rh-main/lakefile.lean) | The elementary and Sobolev-cutoff modules with their original Lake configuration. |

## Run the checks

Run these commands from this experiment directory.

```sh
python -m pytest code/python/tests
cargo test --locked --manifest-path code/rust/Cargo.toml
```

Cargo pins the Rust dependencies in the lockfile. After fetching them, the same tests can run with `--offline`. The cross-language panel and spline tests use the Python 3 standard library. Set `PYTHON` to select an interpreter. The first two ports are the least feasible panel count on a monotone integer grid and the centered cubic B-spline. The panel search accepts counts representable as `u64`. The spline uses binary64 arithmetic. [Python panel search](code/python/src/panel_search.py) · [Python spline](code/python/src/bspline_basis.py)

For the laboratory's read-only status report, run `python code/python/rh_program.py --json`. Run Lake from the chosen project's directory so Elan selects its own pin. The compact entry specifies `v4.35.0`, the community snapshot specifies `v4.37.0-rc1`, and the laboratory specifies `v4.33.1`. [Upstream toolchain](lean4/riemann-hypothesis/lean-toolchain) · [Laboratory toolchain](lean4/rh-main/lean-toolchain)

## Source records

All 856 upstream files at `911eecbf3d94d59345d2fbe809df5cd652c37239` are now accounted for. The original import supplied 839, including all 807 Lean files. The 17 Python tools and tests are under the experiment's Python tree. [Recovered scripts](code/python/community/scripts) · [Source manifest](lean4/riemann-hypothesis/genesis-import.json) · [Upstream revision](https://github.com/leanprover-community/riemann-hypothesis/tree/911eecbf3d94d59345d2fbe809df5cd652c37239)

The Python laboratory keeps its experiment scripts, outputs, claim ledger, and reviewed replay bindings together so the recorded paths and hashes can still be checked. The Rust tests compare numerical and scheduling behavior. The laboratory tracks its mathematical obligations in the claim ledger. [Replay bindings](code/python/evidence/reviewed_replay_bindings.json) · [Claim ledger](code/python/rh_claim_ledger.md)

The Rust translations use the Apache 2.0 license of the laboratory. The community source, the contest entry and the finite Schoenfeld checker retain their upstream notices. [Laboratory license](code/python/LICENSE) · [Community notice](lean4/riemann-hypothesis/NOTICE) · [Contest attribution](lean4/grh-compact/ATTRIBUTION.md) · [Schoenfeld notice](lean4/schoenfeld-finite/NOTICE)
