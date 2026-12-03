# Riemann hypothesis experiments

| Start here | What it contains |
| --- | --- |
| [Laboratory status](docs/CURRENT_STATUS.md) | The laboratory's open RH claim, reviewed findings, and links to its evidence. |
| [Reviews](docs/reviews) and [arithmetic research notes](docs/mssn_tower_arithmetic_research/README.md) | The review history and the separate exploratory notes. |
| [Python laboratory](code/python) | The reference implementations, 48 experiment entry points, tests, and the inputs and receipts they resolve by relative path. |
| [Rust kernels](code/rust/src/lib.rs) and [integration tests](code/rust/tests) | The first translations from the Python library, with direct comparisons against its outputs. |
| [Upstream Lean project](lean4/riemann-hypothesis/README.md) | The GRH source snapshot, build configuration, and its own attribution. |
| [Laboratory Lean project](lean4/rh-main/lakefile.lean) | The elementary and Sobolev-cutoff modules with their original Lake configuration. |

## Run the checks

Run these commands from this experiment directory.

```sh
python -m pytest code/python/tests
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
```

The Rust library uses only the Rust standard library. Its cross-language test runs Python 3 using only the standard library. Set `PYTHON` to select an interpreter. The first two ports are the least feasible panel count on a monotone integer grid and the centered cubic B-spline. The panel search accepts counts representable as `u64`. The spline uses binary64 arithmetic. [Python panel search](code/python/src/panel_search.py) · [Python spline](code/python/src/bspline_basis.py)

For the laboratory's read-only status report, run `python code/python/rh_program.py --json`. Run Lake from the chosen project's directory so Elan selects its own pin. The upstream project specifies `v4.37.0-rc1` and the laboratory specifies `v4.33.1`. [Upstream toolchain](lean4/riemann-hypothesis/lean-toolchain) · [Laboratory toolchain](lean4/rh-main/lean-toolchain)

## Source records

The upstream snapshot contains all 807 Lean files listed at revision `911eecbf3d94d59345d2fbe809df5cd652c37239`. The source folder supplied 839 of the 856 upstream files in its manifest. The 17 absent paths are Python tools and tests under `scripts/`. [Source manifest](lean4/riemann-hypothesis/genesis-import.json) · [Upstream revision](https://github.com/leanprover-community/riemann-hypothesis/tree/911eecbf3d94d59345d2fbe809df5cd652c37239)

The Python laboratory keeps its experiment scripts, outputs, claim ledger, and reviewed replay bindings together so the recorded paths and hashes can still be checked. The Rust tests compare numerical and scheduling behavior. The laboratory tracks its mathematical obligations in the claim ledger. [Replay bindings](code/python/evidence/reviewed_replay_bindings.json) · [Claim ledger](code/python/rh_claim_ledger.md)

The Rust translations use the Apache 2.0 license of the laboratory. The GRH package retains its own attribution. [Laboratory license](code/python/LICENSE) · [Upstream notice](lean4/riemann-hypothesis/NOTICE)
