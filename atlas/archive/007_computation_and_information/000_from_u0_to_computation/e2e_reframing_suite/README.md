# Computation Monograph Opaque-Box 5-Tier E2E Test Suite (`e2e_reframing_suite`)

**AuthorityEffect:** None.

Requirement-driven end-to-end test suite (`FI-17`) covering features `FI-01` through `FI-16` for the Computation Monograph signed tensor reframing, resource geometry, and `DER-193` finite kernel integration.

## Suite Architecture and Tiers

| Module | Role | Test Count |
|---|---|---:|
| [`__init__.py`](__init__.py) | Package marker with zero import side effects | - |
| [`e2e_common.py`](e2e_common.py) | `E2EContext`, `TestSpec`, `TestResult`, `require` checks, AST/Claim Hygiene/Terms scanners, single-build lock, isolated scratch `omega_memory.py check-card` (`result_cards.jsonl`) runner, scoped JSON extractors | - |
| [`e2e_oracles.py`](e2e_oracles.py) | Five independent exact-rational and integer reference oracles (Oracles A through E) | - |
| [`tier1_feature_coverage.py`](tier1_feature_coverage.py) | Tier 1 isolated happy-path coverage (`5` per feature across `FI-01..FI-16`) | `80` |
| [`tier2_boundary_corner.py`](tier2_boundary_corner.py) | Tier 2 boundary, corner-case, and negative-control checks (`5` per feature across `FI-01..FI-16`) | `80` |
| [`tier3_cross_feature.py`](tier3_cross_feature.py) | Tier 3 pairwise cross-feature interaction tests (`T3-CF-01..28`) | `28` |
| [`tier4_real_world_scenarios.py`](tier4_real_world_scenarios.py) | Tier 4 multi-step end-to-end workload scenarios (`T4-RW-01..10`) | `10` |
| [`e2e_selftest_mocks.py`](e2e_selftest_mocks.py) | Hermetic `--self-test` 3-gate verifier: dual empty-repo `0/198` gate, `198/198 PASS` on `mock_pass` and `mock_alt_compliant`, untouched `origin/main` PR `#611` check, and `45/45` corruption kills | - |
| [`tier5_adversarial_hardening.py`](tier5_adversarial_hardening.py) | Applies one change at a time to the actual replay receipt and requires the expected diagnostic | `6` |
| [`run_e2e.py`](run_e2e.py) | Primary CLI runner (`--tier`, `--json`, `--dry-run`, `--self-test`, `--scratch-dir`, `--enforce-build-lock`) | **`204`** |

## Exactness, Terminology, and Scratch Invariants

1. **Zero floats and zero `ast.Div`**: Every `.py` module in this directory uses exact `int` and `fractions.Fraction` arithmetic, `Path.joinpath(...)`, `//`, and `>>` with zero float/complex/Decimal literals or calls and zero `/` operators.
2. **Zero `assert` statements**: All runtime checks use `require(...)` and `require_eq(...)` raising `E2EFailure(AssertionError)`, remaining active under `python3 -O`.
3. **Zero banned imports**: Standard library modules only, excluding `cmath`, `decimal`, `math`, `numpy`, `pandas`, `random`, `scipy`, and `statistics`.
4. **Claim Hygiene, `terms` wording, and PR `#611` path fence**: Complies with the 21 + 9 Claim Hygiene rules, uses `"terms"` wording throughout, and enforces zero uninherited touches, gitignored entries, staged changes, or branch diffs relative to `origin/main` (or `--base-commit`) across PR `#611`'s 9 fenced paths.
5. **Child-scratch isolation**: Temporary staging during `--self-test` and negative tamper checks validates `--scratch-dir` inside `OMEGA_E2E_SCRATCH_ROOT` (default `~/.cache/omega-codex/reframing`), allocates a fresh child run directory `e2e_{mode}_{pid}_{ns}`, and removes only that child directory in `finally:` blocks (never touching `/tmp`, caller sibling files, or tracked repository files).
6. **Zombie-aware single-heavy-build lock**: Live mode checks active `cargo`, `rustc`, `lake`, `lean`, and `leanc` processes via `tasklist` on Windows and `ps -eo pid=,state=,comm=` on POSIX (ignoring defunct `Z`, `X`, and `<defunct>` zombie entries) before invoking live Lake or Cargo builds, while bypassing global polling for hermetic scratch shims unless `--enforce-build-lock` or `--lock-timeout-sec 0` is specified.

The self-test uses two synthetic repositories and compiler shims. Its 198 checks and 45 corruption cases validate the harness. A live run uses the checkout, installed Lean and Cargo, and the committed receipt. The six tier-5 controls check their unmodified input before changing one field and require a specific diagnostic.

## CLI Usage

Live replay checks that HEAD descends from the pinned base on a branch or at a detached commit. Pass `--expected-branch NAME` to require a particular branch as well.

```bash
# 1. Print full 204-test inventory and per-feature coverage without invoking compilers
PYTHONDONTWRITEBYTECODE=1 python3 -B atlas/archive/007_computation_and_information/000_from_u0_to_computation/e2e_reframing_suite/run_e2e.py --dry-run

# 2. Run hermetic 3-gate self-test (AST/hygiene audit, Oracles A-E, 0/198 empty, 198/198 pass+alt, 45/45 kills)
PYTHONDONTWRITEBYTECODE=1 python3 -B atlas/archive/007_computation_and_information/000_from_u0_to_computation/e2e_reframing_suite/run_e2e.py --self-test

# 3. Run hermetic self-test under optimized bytecode (-O) with deterministic LF JSON output
PYTHONDONTWRITEBYTECODE=1 python3 -B -O atlas/archive/007_computation_and_information/000_from_u0_to_computation/e2e_reframing_suite/run_e2e.py --self-test --json

# 4. Run live E2E suite (M6 Phase 1: tiers 1–5, including six real-receipt controls)
PYTHONDONTWRITEBYTECODE=1 python3 -B atlas/archive/007_computation_and_information/000_from_u0_to_computation/e2e_reframing_suite/run_e2e.py
PYTHONDONTWRITEBYTECODE=1 python3 -B atlas/archive/007_computation_and_information/000_from_u0_to_computation/e2e_reframing_suite/run_e2e.py --tier 1 --json
```
