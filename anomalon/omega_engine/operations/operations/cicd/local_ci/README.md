# Local CI

## Per-PR gates: local-gate

Per-PR checks now run through [local-gate](https://github.com/dbccpage/local-gate), which
reads `anomalon/omega_engine/operations/operations/cicd/gates.toml`. It runs natively on this machine, with no Docker, WSL or Actions minutes.

| Gate | Disposition | Runs when | Command |
|---|---|---|---|
| `rust_build` | REQUIRED | `code/rust/**` changes | `cargo build --offline --manifest-path code/rust/Cargo.toml --workspace` |
| `rust_fisher_check_tests_build` | REQUIRED | Fisher and shared check paths declared in `anomalon/omega_engine/operations/operations/cicd/gates.toml` | Compile the two Fisher integration test targets offline with `--no-run` |
| `zed_adapter_tests` | REQUIRED | Zed adapter, DPLL interface, or witnessed-pair manifest | Run the standalone adapter tests offline against their lockfile. |
| `zed_witnessed_pairs_replay` | REQUIRED | Zed adapter, DPLL interface, or witnessed-pair experiment | Run the predicate and five-vertex graph replay offline. |
| `lean_build` | REQUIRED | `lean4/**`, `lakefile.toml`, `lean-toolchain` or `lake-manifest.json` changes | `lake build` (pinned toolchain, incremental) |
| `cosmos_lean_build` | REQUIRED | Flat Lean package changes | Build CosmosCheckpoint and SpineReplays. The Mathlib reference projects have separate hosts. |
| `cosmos_source_audit` | REQUIRED | Flat package, audit script or reciprocal-witness review changes | Verify module reachability, hashes and review pointers. |
| `autop_s1` | REQUIRED | AutoP S1, its Lean dependencies, or circuit artifacts declared in `anomalon/omega_engine/operations/operations/cicd/gates.toml` | `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 -- --include-ignored` |
| `autop_s2` | REQUIRED | AutoP S2 and its S1/workspace dependencies | `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2` |
| `autop_s3` | REQUIRED | AutoP S1/S2, selected core, proof receipt and dependencies declared in `anomalon/omega_engine/operations/operations/cicd/gates.toml` | `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --test s3_conformance -- --include-ignored --test-threads=1` |
| `atpu_s4` | REQUIRED | S4 circuit, protocol, firmware, evidence and AutoP dependencies | `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 -- --include-ignored --test-threads=1` |
| `atpu_s4_firmware` | REQUIRED | S4 firmware, shared protocol and workspace manifests | Locked offline release cross-build with `--features device --target thumbv8m.main-none-eabihf` |
| `suggest_checks` | ADVISORY | every run | `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin select_checks --` (lists deeper checks; runs nothing) |

The required checks are selected by the changed paths in `anomalon/omega_engine/operations/operations/cicd/gates.toml`. Populate the standalone Zed cache once using the fetch command in the [adapter guide](../../../../../../code/rust/solvers/zed/README.md).
The S1 gate includes its Lean comparison, which builds its scoped target first.
The S3 gate likewise builds its core before the Rust/Lean comparison, current
theorem/axiom receipt check, and semantic definition mutations. The full Lean
build watches the relocated AutoP and ATPU modules under `lean4/**`. The focused gates
also watch their own Lean sources and current receipts.
S4 runs a real Lean netlist comparison and synthetic host/firmware-state tests;
the separate firmware gate links the actual Arm binary. Neither flashes a
device. The S4 setup installs the Arm target and fills the pinned Cargo cache
once. The gates read the [S3 and S4 Lean receipts](../receipts/u0_decision_memory/).
S4 also checks the [firmware bundle and its build inputs](../receipts/u0_decision_memory/firmware/).
Other execution of mutation suites, receipt replays, and Rust check suites is opt-in.

```powershell
local-gate run        # gates this change triggers
local-gate run --all  # every gate
local-gate list       # the catalog, as trusted from the base commit
```

## Retired: the Docker runner

`run.ps1` and `Dockerfile` below describe the container runner. That runner is retired,
because Docker Desktop and WSL were too heavy for this laptop and have been uninstalled. Its
Python entry points were replaced by the Rust binaries `ci_entry` (crate checks_g06) and
`select_checks` (crate checks_g07); the `Dockerfile` names them and no longer installs Python,
but it has not been rebuilt since. The selector still works on its own and backs
`suggest_checks`. The description below was written for the Python selector; the Rust port
reads Rust module references in place of Python imports (see
`code/rust/src/checks/checks_g07/src/select_checks.rs`).

---


Runs the repository's checks on this machine in Linux containers. It uses no GitHub Actions
minutes and never talks to Actions.

By default only the checks a change reaches are run, and each one says why it was selected.
A full sweep happens only with `-All`.

```powershell
anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -PlanOnly   # what would run and why; runs nothing
anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1             # HEAD vs origin/main, affected checks only
anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -Ref BRANCH # another branch, without checking it out
anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -All        # every check
anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -DiskReport # image and volume sizes
```

## Selection rule

A check is selected when its **watch set** meets the change's **reach**.

- **Reach** is the changed files plus every Lean file that transitively imports a changed Lean file.
- **Watch set** is the transitive closure, starting from the check file, of four kinds of dependency:
  - Python imports: absolute, relative, package `__init__` chains, and `from pkg import submodule`.
  - Repository paths the code builds from string literals or `ROOT / "a" / "b.py"` chains,
    including module-level names bound to such paths. This catches `importlib`, `runpy` and
    `subprocess` targets, and `research/` is included. A named subdirectory watches everything
    under it. Top-level and import-root directories are treated as bases for building paths,
    not as dependencies.
  - Lean imports of watched Lean files, read by `check_primitive_difference.lean_imported_modules`.
    That covers every import form (`public`, `meta`, `all`, several modules on one line).
  - Entries in `declared_deps.json`, for dependencies no static reading can recover.
- **DAG edge.** A node in `dag/derivation_dag.json` whose `lean_file`, `receipt_json` or
  `rust_module` is reached selects that node's `rust_checks`.
- A check is a Lean item only if its code actually reads `OMEGA_TEST_LEAN_MUTATIONS` or
  `OMEGA_REQUIRE_LEAN_ARTIFACTS`, or launches `lake` or `lean`. A mention inside a string literal
  does not count.
- `code/rust/src/checks/checks_g03/src/bin/validate_derivation_dag.rs` always runs. It takes under a second.

## Verdicts

`RESULT` is one of three verdicts:

| Verdict | Meaning | Exit code |
|---|---|---|
| `PASS` | Every planned check ran and passed, no test was skipped, and every changed code or data file is watched | 0 |
| `FAIL` | A check failed or timed out, or could not run because `lake build` failed | 1 |
| `INCOMPLETE` | Everything that ran passed, but something is missing: an unwatched change, a skipped test, or a planned check with no result | 2 |

`-Waive GLOB` accepts named unwatched paths, and `-AllowSkip CHECK` accepts skips for a named
check. Both are printed in the run output.

Lean items run with `OMEGA_REQUIRE_LEAN_ARTIFACTS=1`, the same strictness as the hosted Lean job.
Rust runs `cargo test` twice, once in debug and once with `--release`.

This is a selection rule only. A selected check passing is what the check itself states,
nothing more. An unselected check has not been run.

## Isolation and resources

- Only one run at a time. `run.ps1` holds an exclusive lock on a host file, and the container
  holds a lock on the work volume. A second run is refused, never interleaved.
- Each run writes its plan and results to its own directory, `%TEMP%\omega-ci-out\<run id>`.
  The plan, the results and the checkout must all name the same commit.
- `/src` is the repository's common git directory, so runs work from linked worktrees too.
- Each container is limited by `-Cpus` (default 4, applied with `--cpuset-cpus` so that `lake`
  starts only that many jobs) and by `-Memory` (default `3g`, no swap).
- A run refuses to start when C: has less than `-MinFreeGB` free (default 3).

## Images and disk

| Target | Contents |
|---|---|
| `omega-ci:py` | `debian:bookworm-slim` (not yet pinned by digest) and git; the Rust binaries `ci_entry` and `select_checks` are expected under `/opt/omega-ci/bin` |
| `omega-ci:lean` | `py` plus the complete pinned Lean 4.33.0 distribution, including the libraries used by verification scripts |
| `omega-ci:rust` | `py` plus Rust 1.99.0, minimal profile |

Each image is built on first use and rebuilt when the Dockerfile changes.

The Docker volume `omega-ci-work` holds a clean LF checkout plus the `.lake` and cargo
caches. It borrows git objects from your repository through `git clone --shared`.
The repository itself is mounted read-only.

The volume is needed partly because of line endings. On a Windows checkout with
`core.autocrlf=true`, the files are CRLF, so the SHA-256 receipt checks fail even though
the committed bytes match.
