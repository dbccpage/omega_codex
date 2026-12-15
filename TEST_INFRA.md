# `TEST_INFRA.md` — E2E Verification Infrastructure for `code/rust` 8-Tier Architecture & MUB Consolidation

> **AuthorityEffect:** None. This specification describes the opaque-box E2E verification infrastructure; executable checks and receipts live in [`tests/e2e_rust_architecture/`](tests/e2e_rust_architecture/README.md).

---

## 1. Purpose & Scope

This infrastructure verifies the hierarchical class-based inheritance architecture and MUB consolidation specified in [`PROJECT.md`](PROJECT.md) and [`code/rust/ARCHITECTURE.md`](code/rust/ARCHITECTURE.md) across Features **F01–F13** and **Interface Contracts 1–4**:

1. **8-Tier Inheritance & Strict Inward DAG (Contract 1):** Crates under `code/rust/` belong deterministically to Tiers `0..7` (with Tier `1a` foundational math base crates, Tier `1b` derived math + `math/mub/{n6_cover, math, systems}`, Tier `5` leaf bridge `math/mub/runtime_bridge`, and strict science ordering `chemistry -> physics`, `biology -> chemistry/physics`). Zero upward `[dependencies]` / `[dev-dependencies]`, zero loose `code/rust/*.rs` root files, zero cross-crate or out-of-tree `#[path]` / `include!` escapes, zero out-of-tree Cargo targets, and 100% `[lints] workspace = true`.
2. **Exclusive MUB Containment & Apache-2.0 Parity (Contract 2):** 100% of MUB implementation modules reside under lowercase `code/rust/math/mub/` (`n6_cover/`, `math/`, `systems/`, `runtime_bridge/`), with zero uppercase `MUB` case collisions, intact `mub_n6_cover` zero-float/zero-Unix guards, updated `check_dual_home_parity.py`, and valid `mub_domain_ownership.rs`. Shared non-MUB algebraic prerequisites (`math/lie_theory/{heisenberg,weyl_operators}.rs`, `math/number_theory/cyclotomic*.rs`), non-implementation claim/ownership ledgers (`core/contracts/mub_domain_ownership.rs`, `{core,compute}/certifiers/mathematical_claim.rs`), and Lean receipt-closure verification (`checks_g02/tests/test_lean_receipts.rs`) remain allowlisted in `MUB_SHARED_PREREQ_ALLOWLIST`; partial-extraction M3 targets (`finite_field_gauss_norm.rs::verify_complete_mub_suite`, `checks_g07/tests/test_finite_field_gauss_norm.rs`) are explicitly enforced rather than allowlisted.
3. **Single-Owner Canonical Primitives & Twin Retirement (Contract 3):** Single canonical implementations for `ExactRat`, `Rational`, `Interval` / `RationalInterval`, `Cyc*` / `Cyclotomic*`, `GaussianRat`, `EisensteinRat`, `GF(2)` / `F2Matrix` / `Gf2*`, `gcd_*`, `BasicMatrix`, `ExactMatrix` / `RationalMatrix`, `rref` / `row_reduce`, `Bareiss`, `SmithNormalForm`, `dot`, `SimplicialComplex` / `ChainComplex` / `CochainComplex`, and `pyjson`; retirement of all twin crates and misplaced domains.
4. **Relocation Integrity & Pinned Preservation (Contract 4):** 1-hop non-overlapping `code/rust/math/directory_moves.tsv`, synchronized consumers (`anomalon/omega_engine/operations/operations/cicd/gates.toml`, `reviewed_language_pairs.json`, `governance/rust/records/`, `omega_engine_applications/omega_codex_apps/codex_{reader,search}/`, `atlas/papers/007.../zed_witnessed_pairs`, `tests/e2e_campaign/`, `checks_g03`, `checks_g07`), and byte-identical preservation of all 9 pinned historical trees.

All tests are **pure Python 3.12 stdlib** (`unittest`, `tomllib`, `json`, `re`, `ast`, `subprocess`, `tempfile`, `hashlib`, `pathlib`) with zero external Python dependencies (`PyYAML`, `jsonschema`, and `tree_sitter` are NOT required), and execute identically under both `PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B -m unittest` and `PYTHONDONTWRITEBYTECODE=1 /opt/pipx/bin/pytest -p no:cacheprovider -c tests/e2e_rust_architecture/pyproject.toml`.

---

## 2. Suite Layout & File Ownership (`E2E-M1` through `E2E-M4`)

| File | Milestone | Responsibility |
|---|---|---|
| `TEST_INFRA.md` | `E2E-M1` | Infrastructure, runner, isolation, and feature-matrix specification |
| `tests/e2e_rust_architecture/__init__.py` | `E2E-M1` | Minimal stdlib package marker |
| `tests/e2e_rust_architecture/pyproject.toml` | `E2E-M1` | Pytest cache-free config (`-p no:cacheprovider`) & Ruff `py312` config |
| `tests/e2e_rust_architecture/README.md` | `E2E-M1` | Developer usage and test-authoring guide |
| `tests/e2e_rust_architecture/harness.py` | `E2E-M1` | Opaque-box TOML/Cargo/Rust/consumer/preservation analyzers |
| `tests/e2e_rust_architecture/fixtures.py` | `E2E-M1` | Clean zero-external-dep offline 8-tier repo generator + F01–F13 fault injectors |
| `tests/e2e_rust_architecture/run_e2e.py` | `E2E-M1` | Canonical CLI orchestrator (`--mode self-test\|fixture\|live`) |
| `tests/e2e_rust_architecture/test_harness_self_check.py` | `E2E-M1` | 27 falsifying self-checks validating harness & fault injectors |
| `tests/e2e_rust_architecture/test_tier1_f01_f06.py` | `E2E-M2` | Tier 1 happy-path tests for F01–F06 |
| `tests/e2e_rust_architecture/test_tier1_f07_f13.py` | `E2E-M2` | Tier 1 happy-path tests for F07–F13 |
| `tests/e2e_rust_architecture/test_tier2_f01_f06.py` | `E2E-M3` | Tier 2 boundary/negative-fixture tests for F01–F06 |
| `tests/e2e_rust_architecture/test_tier2_f07_f13.py` | `E2E-M3` | Tier 2 boundary/negative-fixture tests for F07–F13 |
| `tests/e2e_rust_architecture/test_tier3_combinations.py` | `E2E-M4` | Tier 3 cross-feature pairwise integration tests |
| `tests/e2e_rust_architecture/test_tier4_scenarios.py` | `E2E-M4` | Tier 4 full end-to-end scenarios (incl. live preservation) |
| `tests/e2e_rust_architecture/preservation_baseline.json` | `E2E-M4` | Pinned SHA-256 baseline manifest for Contract 4 |
| `TEST_READY.md` | `E2E-M4` | Final readiness gate & canonical M6 verification command |

---

## 3. Execution Modes (`live` vs `fixture` vs `self-test`)

Controlled via `run_e2e.py --mode` or environment variables:

- **`OMEGA_E2E_MODE=live` (default in standalone `unittest`/`pytest` and `run_e2e.py --mode live`):**
  - `harness.target_repo_context()` targets the repository root (resolved dynamically, or `OMEGA_E2E_TARGET_ROOT` if set).
  - Tier 1, Tier 3, and Tier 4 assertions enforce the **strict target specification** and MUST NEVER be weakened to pass pre-M5 repository state.
  - Fails closed with exit code `2` if `0` tests execute in `live` mode.
- **`OMEGA_E2E_MODE=fixture` (`run_e2e.py --mode fixture`):**
  - `harness.target_repo_context()` builds an isolated, compliant 8-tier synthetic repository inside `tempfile.TemporaryDirectory` via `fixtures.build_clean_target_repo()` and cleans up automatically on exit.
  - During `E2E-M1` (before `E2E-M2..M4` test files land), empty tiers are reported explicitly with status `"EMPTY"` (never fake `"PASS"`).
- **`run_e2e.py --mode self-test`:**
  - Executes `test_harness_self_check.py` (requires `>= 12` passing self-checks), plus any landed Tier 1–4 tests under `OMEGA_E2E_MODE=fixture`.
  - Runs the fast live preservation check (`verify_preservation_baseline(..., fast_only=True)`) on the real repository (fails if any pinned preservation bytes changed).
  - Runs a non-blocking live diagnostic probe summarizing pre-M5 vs post-M5 findings without breaking once M5 reaches zero findings.

*(Note: Tier 2 boundary/adversarial tests always construct isolated temporary fixtures via `fixtures.py` regardless of `OMEGA_E2E_MODE`, never mutating the repository.)*

---

## 4. Canonical Commands & Exit Codes

```bash
# 1. M1/continuous self-test (self-checks + fixture tiers + live preservation + live diagnostic)
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode self-test -v

# 2. Clean synthetic fixture run (specific tier or all)
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode fixture --tier all -v

# 3. Live repository strict verification (M6 gate once M1-M5 complete)
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode live --tier all -v

# 4. Standard unittest discovery
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B -m unittest discover -s tests/e2e_rust_architecture -v

# 5. Pytest execution (1-3 explicit targets, zero .pytest_cache / __pycache__ creation)
PYTHONDONTWRITEBYTECODE=1 /opt/pipx/bin/pytest -p no:cacheprovider -c tests/e2e_rust_architecture/pyproject.toml tests/e2e_rust_architecture/test_harness_self_check.py -v

# 6. Ruff lint verification (both configured and isolated default rules; use --no-cache or RUFF_NO_CACHE=true, never RUFF_NO_CACHE=1)
/opt/pipx/bin/ruff check --no-cache --no-fix tests/e2e_rust_architecture
/opt/pipx/bin/ruff check --no-cache --isolated --no-fix tests/e2e_rust_architecture
```

`run_e2e.py` exit codes:
- `0`: All executed checks passed (`--mode self-test` also verified `>= 12` self-tests and live preservation).
- `1`: Test failure, error, or live preservation mismatch.
- `2`: CLI usage error, invalid `--feature`, missing prerequisites, or `live` mode with `0` tests discovered.

---

## 5. Repo Isolation, Hooks & CI Non-Collision Contract

1. **Zero Repo Cache or Scratch Clutter:** `governance/e2e_yaml_audit/tests_e2e/test_e2e_t5_adversarial.py::test_t5_f7_f8_05` explicitly forbids `.pytest_cache/` and `scratch/` in `.`, `code`, `lean4`, `dag`, and `governance/e2e_yaml_audit`, and suite cleanliness forbids `.pytest_cache/`, `.ruff_cache/`, `scratch/`, and `__pycache__/` in repo root and `tests/e2e_rust_architecture/`.
   - NEVER create `repo_root/scratch`, `repo_root/.pytest_cache`, `repo_root/.ruff_cache`, or `tests/e2e_rust_architecture/__pycache__/`.
   - Always pass `-p no:cacheprovider -c tests/e2e_rust_architecture/pyproject.toml` to `pytest`, always pass `--no-cache` (or `RUFF_NO_CACHE=true`, NOT `RUFF_NO_CACHE=1`) to `ruff` (note that `[tool.ruff]` inside `tests/e2e_rust_architecture/pyproject.toml` cannot suppress repo-root `.ruff_cache/` creation), and always combine `PYTHONDONTWRITEBYTECODE=1` with `-B` (`PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B ...`, `PYTHONDONTWRITEBYTECODE=1 /opt/pipx/bin/pytest ...`).
   - **Bytecode Rule:** Only direct script execution (`python3 tests/e2e_rust_architecture/run_e2e.py ...`) suppresses `__pycache__` without `-B`; `-m tests.e2e_rust_architecture.run_e2e`, `unittest`, `pytest`, and any external cross-track `import tests.e2e_rust_architecture...` **MUST** pass `PYTHONDONTWRITEBYTECODE=1` + `-B` so CPython does not pre-compile `__pycache__/__init__.cpython-312.pyc` before `__init__.py` executes.
   - All synthetic test workspaces and temporary JSON reports belong in `/tmp` (`tempfile.TemporaryDirectory()`).
2. **Command Guard (`RULE_PYTEST_TARGETED_RUNS_001`):** `.agents/hooks/hook_core/command_guard.py` forbids bare `pytest`, `pytest .`, `pytest /`, and `> 3` positional targets; use `<= 3` explicit target paths and `--flag=value` for non-listed flags (such as `--junitxml=/tmp/...`).
3. **File & Format Hooks:** All files must be UTF-8 without BOM, LF (`\n`) line endings, Ruff-clean (`--no-fix`), valid TOML/JSON, and free of Markdown control characters (`[\x00-\x08\x0b\x0c\x0e-\x1f]`).
4. **CI / Rust Check Compatibility:**
   - `checks_g07::select_checks` marks `.md` docs (`TEST_INFRA.md`, `TEST_READY.md`, `README.md`) as non-blocking `unwatched_prose`, while non-prose files under `tests/e2e_rust_architecture/` are listed as `UNWATCHED` (advisory exit `0`) unless `--waive "tests/e2e_rust_architecture/**"` is supplied.
   - `checks_g03::test_snf_retirement_m11` (and `m7/m8/m10/m12`) already fails on shallow clones missing `UPSTREAM 2d0b4ca3...` and forbids `tests/*.py` (`git ls-files -- "tests/*.py"`); it is not listed among `anomalon/omega_engine/operations/operations/cicd/gates.toml` `REQUIRED` gates.
5. **Stdlib-Only Constraint:** Neither `/opt/pyenv/shims/python3` nor `/opt/pipx/bin/pytest` ships `PyYAML`. Any verification involving `anomalon/omega_engine/operations/operations/dag/taxonomy/contract_bindings.py` must run `PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 -B` via isolated subprocess if needed, while `tests/e2e_rust_architecture/` itself uses pure Python 3.12 stdlib only.

---

## 6. Offline Rust & Cargo Behavior Summary

- In environments where `/opt/cargo/registry` contains only `CACHEDIR.TAG` (pre-F01), `cargo metadata --offline --locked --no-deps --format-version 1` succeeds immediately (`packages = 95`), while full resolution (`cargo check` / `cargo test` on live `code/rust/`) fails (`exit 101`) until F01 runs `cargo fetch --locked --manifest-path code/rust/Cargo.toml`.
- Synthetic repositories created by `fixtures.build_clean_target_repo()` use **zero external crates.io dependencies** (pure Rust `std`), `[profile.dev] debug = 0`, `incremental = false`, and `cargo generate-lockfile --offline`, enabling full `cargo metadata --offline --locked`, `cargo check --offline --locked --workspace`, `cargo test --offline --locked --workspace`, and `cargo clippy --offline --locked --workspace --all-targets -- -D warnings` in seconds.
- When a Tier 2 mutation test modifies `Cargo.toml` dependencies inside an isolated fixture, it uses `locked=False` (`no_deps=True`) or calls `fixtures.refresh_lockfile()` to test dependency/DAG behavior without triggering spurious `--locked` lockfile-sync errors.

---

## 7. Feature Matrix (`F01–F13`) & Test Naming Contract

Every test method follows deterministic naming for `unittest`, `pytest`, and `run_e2e.py --tier/--feature` selection:

| Tag Prefix | Tier | Target Scope |
|---|---|---|
| `test_self_NN_*` | Self-Check | Harness, lexer, fixture workspace, injectors, and CLI invariants (`>= 12` tests) |
| `test_t1_fNN_*` | Tier 1 | Feature `FNN` (`F01..F13`) strict target-state opaque-box invariants (`>= 5` per feature) |
| `test_t2_fNN_*` | Tier 2 | Feature `FNN` (`F01..F13`) boundary, corner, and fault-injection negative controls (`>= 5` per feature) |
| `test_t3_pairNN_*` | Tier 3 | Cross-feature pairwise integration interactions (`>= 13` tests) |
| `test_t4_sNN_*` | Tier 4 | Multi-step end-to-end architecture & preservation scenarios (`>= 7` tests) |

Feature mapping (`F01..F13`): `F01` Cargo cache/baseline; `F02` Architecture/inventory docs; `F03` `arch-gate` & `validate_architecture`; `F04` Tier 0 `core/` purification; `F05` root `lib.rs` dissolution & root cleanup; `F06` Tier 1 `math/` base consolidation; `F07` Exclusive MUB consolidation (`code/rust/math/mub/`); `F08` Tier 2 `compute/`; `F09` Tier 3 `sciences/`; `F10` Tier 4 `domains/` & Tier 5 `platform/`; `F11` Tier 6–7 `checks/`, `tests/` & workspace hygiene; `F12` Repo consumers, governance records & `directory_moves.tsv`; `F13` Master E2E verification readiness & Tier 5 hardening.
