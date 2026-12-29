---
name: techne-run-tests
description: "Use to run project tests with coverage, check tests pass, or validate changes."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-run-tests`

**AuthorityEffect:** `None`. Disciplined, cross-platform test execution and mutation verification across Python, Rust, Web, and DB targets.

## 1. Execution Commands by Target

| Target | Canonical Command | Notes |
| --- | --- | --- |
| **Fast PR Scope** | `python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base origin/main` | Runs only affected lanes |
| **Python (Windows)** | `python -m pytest <file1> <file2> --basetemp=scratch/pytest_tmp -v` | Small batches (`1-3` files); always pass `--basetemp` |
| **Rust (Workspace)** | `cargo test --locked -j 1 --manifest-path omega_engine/crates_rs/Cargo.toml -p <crate>` | `-j 1` prevents LLVM OOM |
| **Rust (Render PFP)** | `cargo test --locked -j 1 --manifest-path omega_engine_pfp/engine_rs/Cargo.toml` | Verifies Render engine binary |
| **Web / Vercel (P1)** | `python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base origin/main --web-only` | Runs typegen, `tsc`, `eslint`, `node --test`, hub parity |
| **Web E2E (P3)** | `python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base HEAD --web-only --release-candidate` | Production build + Playwright |
| **Anti-Slop Scan** | `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --diff-base origin/main` | Catches tautologies, skips, `.unwrap()`, `as any`, missing RLS |

## 2. Python Test Hygiene Rules

- **No `sys.path.insert`:** Run `python -m pytest` from repo root so package resolution matches CI.
- **No module-level `sys.modules` mutation:** Isolate mocks inside fixtures/context managers; never let `MagicMock` leak `pytest_plugins`.
- **Async tests:** Apply `@pytest.mark.asyncio` directly to `async def test_*` functions (not sync methods).
- **Windows UTF-8:** Always pass `encoding="utf-8"` when reading/writing text fixtures.
- **Patch consumer namespace:** Patch where an imported symbol is used, not where it is defined (for lazy local imports, patch the source module).

## 3. Python 3.14 Coverage Reality & Mutation Testing

On this repository's Python 3.14.2 + `numpy` 2.4.2 interpreter, `pytest --cov` aborts at collection (`ImportError: cannot load module more than once per process`) and `coverage run` collects zero data. Never fabricate or report an unmeasured coverage percentage; record coverage as `DECLARED_UNVERIFIED` and run **mutation testing** (`techne-mutation-evidence-custody`) instead:

1. Back up the target module and inject one concrete fault (invert a guard or force a branch).
2. Run the targeted test suite and record which named tests fail.
3. Restore the file cleanly, verify zero mutation residue, and re-run green.
