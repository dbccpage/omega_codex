# TFQM_TESTS consolidation ledger

Commission (Jeremy, 2026-12-27): consolidate all TFQM tests into one `TFQM_TESTS`
folder at `code/rust/tests`, then move it to `atlas/ANA-300-TFQM/code/rust/tests`.
Final home delivered by this PR: `atlas/ANA-300-TFQM/code/rust/tests/TFQM_TESTS/`.
The intermediate folder was a step, not a retained copy: no `TFQM_TESTS` remains
under `code/rust/tests`. Base: `e4f11898d130b06f56e41c29e60125c4e6be399b` (live main).

## Scope census — `code/rust/tests` at base

200 files total. TFQM identified by path/name (`tfqm*` subtrees) or by TFQM
content (case-insensitive `tfqm` in the file): **49 files**.

- **Moved: 47 files, 139 `#[test]` functions** (mechanical count in the final tree).
- **Duplicate-removed: 2 files** — root `foliated_fracton_lineon_test.rs` (13 tests)
  and root `fsp_euler_paths.rs` (2 tests) were byte-identical (md5
  `9ddb99719979c0862401f46d2238d35e` / `793c69fd9a65e4d55d5e2d8fc5033bb8`) to the
  copies inside `tfqm_fsp/`; the `tfqm_fsp` copies are the retained partners and
  moved with this PR. Git's rename detection pairs the root copies as the rename
  sources; the net tree effect is identical because the pairs were byte-identical.
- **Identified but left in place, with reasons:**
  - `port/po/finite_signature.rs` — single TFQM mention; `port/` is the WDP/PO tree
    under active repair in EPIC000 A5 (Jeremy's directive, Epics chat, 2026-12-27).
    Not moved.
  - Root host-crate manifests `Cargo.toml`, `fixture_register.Cargo.toml`,
    `rust_metrics.Cargo.toml` mention TFQM but are the manifests of the remaining
    `code/rust/tests` crate (`tfqm_fixture_register_review`) whose non-TFQM files
    stay in place; moving them would dismantle the remaining crate.
  - The other 148 files in `code/rust/tests` are not TFQM tests (cw_*, lggr/, mub/,
    normal_forms_*, port/, e2e*, spine/, presentation/, unit/, integration/, and
    the remaining root test hosts) and are untouched.
- Repo-wide TFQM-named material outside `code/rust/tests` (4,767 paths, mostly
  Lean under `atlas/ANA-310-MUB6` and `code/rust/math/homology/tfqm`) is not Rust
  tests in the commissioned tree; it belongs to its own owners/tracks and is out
  of scope here.
- `atlas/ANA-300-TFQM/code/rust/` already held 148 flat files before this PR.
  Checked by hash: only 5 are byte-identical to a `code/rust/tests` namesake and
  46 share a name with different content — they are an earlier, divergent snapshot,
  **not** duplicates of the moved tests, and are untouched by this PR.

## Moved files (old path `code/rust/tests/…` → `TFQM_TESTS/…`, structure preserved)

Subtrees: `tfqm/` (1 file, 7 tests), `tfqm_dynamics_review/` (3 files, 3),
`tfqm_engine/` (5 files, 18), `tfqm_everett/` (3 files, 6),
`tfqm_finite_hilbert/` (9 files, 14), `tfqm_fqm_archive/` (2 files, 4),
`tfqm_fsp/` (2 files, 15), `tfqm_genesis_tm/` (3 files, 1),
`tfqm_l1_emergence/` (3 files, 5), `tfqm_qc_viability/` (2 files, 0),
`tfqm_tensor_entanglement/` (7 files, 19).
Root files: `fqcd_strong_coupling_area_law_test.rs` (12),
`genesis_tm_census.rs` (1), `stage08_sector_laws.rs` (3),
`stage08_transition.rs` (3), `suite_report.rs` (4), `test_fsp.rs` (9),
`validator_tests.rs` (15).
All `.rs` bodies are byte-identical to their sources (git renames); the only
content edits anywhere are the manifest path adjustments below.

## Manifest path adjustments (move-forced; each verified to resolve after the move)

- `tfqm_genesis_tm/Cargo.toml`: lib path → `../../../../../../ANA-000-ALEPH/code/rust/genesis_tm/genesis_tm.rs`.
  (PR #1750, now merged at this base, had rewired it to the ANA-000 home; the
  path was recomputed from the new location. No merge-order hazard remains.)
- `tfqm_dynamics_review/Cargo.toml`: lib path → `../../../../../../../code/rust/math/information_theory/information/phase_kernels/qi_matrix_cayley.rs`.
- `tfqm_engine/Cargo.toml`: 10 live path deps (`core/contracts`, `functional`,
  `math/fusion_categories`, `math/homology`, `core/kernel`, `math/number_theory`,
  `core/policy`, `math/sheaf_theory`, `math/linear_algebra`,
  `math/finite_probability`) recomputed to `../../../../../../../code/rust/…`;
  `../ready_intake.rs` and `../ready_followup.rs` (which stay in `code/rust/tests`)
  recomputed likewise; `../tfqm_tensor_entanglement/…` and `../suite_report.rs`
  are internal to the moved set and unchanged.
- `tfqm_tensor_entanglement/Cargo.toml`: 3 live `math/…` deps recomputed;
  `quantum_modules/Cargo.toml`: 6 live deps recomputed with 8 ups.
- Left verbatim (targets do not exist at base — pre-broken, see below):
  all `../../sciences/…` and `../../solvers` references in `tfqm_engine`,
  `tfqm_everett`, `tfqm_qc_viability`, `tfqm_tensor_entanglement`, and the
  `#[path]`/`include_str!` runtime-relative strings inside `.rs` bodies
  (`tfqm/ravera_dfm/dossier.rs`, `tfqm_engine/projection_layout.rs`,
  `tfqm_finite_hilbert/lib.rs`, `tfqm_fqm_archive/*.rs`,
  `tfqm_tensor_entanglement/quantum_modules/lib.rs`). Bodies were not rewritten.

## Verification (cargo/rustc 1.85.0, `--offline`, this machine)

Baseline in place at `code/rust/tests`, before the move:

| crate | baseline | after move |
|---|---|---|
| `tfqm_genesis_tm` | 18 passed + census 1 passed | **18 passed + 1 passed** |
| `tfqm_l1_emergence` | 5 passed | **5 passed** |
| `tfqm_dynamics_review` | 0 + 3 passed | **0 + 3 passed** |
| `tfqm_finite_hilbert` | FAIL: `../../sciences/…/exact_token.rs` missing | not re-run; failure is in a verbatim dead path, unchanged by the move |
| `tfqm_qc_viability` | FAIL: `../../sciences/…/qc_self_obstruction.rs` missing | same |
| `tfqm_engine` | FAIL: manifest load, `engine_majorana` (`../../sciences/…`) missing | same |
| `tfqm_everett` | FAIL: manifest load, `tfqm_chsh_norm_admission` (`../../sciences/…`) missing | same |
| `tfqm_tensor_entanglement` | FAIL: manifest load, `engine_solvers` (`../../solvers`) missing | same |

`tfqm/`, `tfqm_fqm_archive/`, `tfqm_fsp/` have no `Cargo.toml` (standalone files,
unwired at base — the root host crate has `autotests = false` and no `[[test]]`
entries for the moved root files) and remain unwired in `TFQM_TESTS`; no test
pass is claimed for them. The five failing crates were already broken at base by
earlier consolidations that removed `code/rust/sciences` and `code/rust/solvers`;
this move neither repairs nor worsens them, and their dead references are listed
above rather than silently rewritten.

## Fences and merge-order notes

- Several recomputed paths point into `code/rust/math/…`, which is the subject of
  the sibling `code/rust/math` → `src/math` recomposition commission. If that PR
  lands after this one, those paths (in `tfqm_dynamics_review`, `tfqm_engine`,
  `tfqm_tensor_entanglement`, `quantum_modules`) must be recomputed to `src/math`;
  they are enumerated above so the recompute is mechanical.
- No shims or forwarding files were left at any old location.
- No credit/license file existed in the moved set; nothing of that kind was deleted.
