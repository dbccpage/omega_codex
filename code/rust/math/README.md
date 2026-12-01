# Rust math crates

Use this directory to plan the first crate move. The existing [math ownership ledger](../../../governance/rust/math_ownership/README.md) identifies the provider for an operation and records where applications duplicate it. Cargo package names are the public interface for a directory move.

## First move candidate

Start with [`engine_lie_theory`](../lie_theory/Cargo.toml). All 36 tracked Rust files have a pure-math classification in the ledger. Six other package manifests name this directory as a direct path dependency. Four belong to physics packages (quantum physics, QED, Majorana and GR). Two belong to the separate TFQM test packages. A successful move must still build consumers outside the main workspace. The six files marked dirty in the ledger carry ownership findings that a directory rename cannot resolve.

| Current crate | Reviewed Rust files (math / other) | Manifests with a direct path to the crate | Implication |
| --- | ---: | ---: | --- |
| [Lie theory](../lie_theory/) | 36 / 0 | 6 | First candidate for a path-only move. |
| [Number theory](../number_theory/) | 40 / 0 | 30 | Second candidate. More consumers need verification. |
| [Linear algebra](../linear_algebra/) | 77 / 3 | 31 | Review the three other files and the Regge-specific modules before moving the whole crate. |
| [Higher category theory](../higher_category_theory/) | 18 / 4 | 1 | A low dependency count alone does not establish that a crate contains only mathematics. |
| [Operad theory](../operad_theory/) | 20 / 15 | 2 | Inspect the applications and Python bridge separately from the mathematical kernel. |

File counts come from [the ownership records](../../../governance/rust/math_ownership/ownership.jsonl) at Omega revision `54c06b5fb1`. Dependency counts count distinct package manifests under `code/rust` with explicit relative paths in normal, build or dev dependencies. The workspace manifest’s member and dependency declarations must also follow a move.

For a Lie theory move, preserve its package name, public modules, tests and license. Update its relative dependencies, the workspace declarations, the six incoming paths and current runnable references. Verify the crate and its consumers from their own manifests. Retain historical path receipts at their recorded Git revisions. The [solver adapter](../solvers/zed/) belongs with the solvers because it translates a feasibility problem and checks the returned assignment.
