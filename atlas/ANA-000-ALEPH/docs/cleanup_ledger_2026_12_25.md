# AlephIR silo cleanup ledger — 2026-12-25

AuthorityEffect: None. PR-only pass; merge is Jeremy's.

- **Base (live main when work started):** `44462649cff028565d8ce97833e5239941ca9623`
  ("Omega Engine v0 Slice 3 gap completion … (#1626)", 2026-12-25T07:29:09Z).
- **Collision check at base:** the only open PR was #1630 (ANA-320, one unrelated
  file). No open PR touched any path in this ledger.
- **Base moved during the pass:** main advanced to
  `60b87d577abdc9937ac31da1b70d9c9ff7d839a3` (#1634 BAOL-15, #1635 Rust-review
  archive, #1636 ANA-320). Their changed-file lists were checked: none touches
  `src/aleph/`, `src/alephir`, `omega_engine_one_aleph_ir/`, `fm/lean/AlephIR/`,
  or `atlas/ANA-000-ONE-ALEPH/`, so every census and receipt above, taken at
  `44462649`, still describes the branch base exactly for these paths. The
  branch `arlo/alephir-silo-rename` is created from `60b87d57`.
- **Scope of this pass (bounded slice):** the `src/aleph/ir` → `src/alephir`
  rename with full importer rewiring, the Lean-home confirmation, and the
  inventory/census below. The deep Python/docs reduction is **not** completed
  here; it is inventoried and fenced by name in §4 so the next pass starts from
  a proved map instead of a fresh census.

## 1. Rename ledger — `src/aleph/ir` → `src/alephir` (git mv, 9 files)

| Old path | New path | Content |
|---|---|---|
| `src/aleph/ir/Cargo.lock` | `src/alephir/Cargo.lock` | byte-identical rename |
| `src/aleph/ir/Cargo.toml` | `src/alephir/Cargo.toml` | byte-identical rename (crate `aleph-ir`, lib `aleph_ir`, bin `aleph-ir` unchanged) |
| `src/aleph/ir/src/bin/aleph_ir.rs` | `src/alephir/src/bin/aleph_ir.rs` | byte-identical rename |
| `src/aleph/ir/src/expr.rs` | `src/alephir/src/expr.rs` | byte-identical rename |
| `src/aleph/ir/src/inventory.rs` | `src/alephir/src/inventory.rs` | byte-identical rename |
| `src/aleph/ir/src/lib.rs` | `src/alephir/src/lib.rs` | byte-identical rename |
| `src/aleph/ir/src/outcome.rs` | `src/alephir/src/outcome.rs` | byte-identical rename |
| `src/aleph/ir/src/store.rs` | `src/alephir/src/store.rs` | byte-identical rename |
| `src/aleph/ir/tests/inventory_parity.py` | `src/alephir/tests/inventory_parity.py` | renamed **and rewired** (below) |

The now-empty `src/aleph/` directory is removed by the rename. No shim,
symlink, or forwarding directory is left at the old path.

Crate size at base: 7,349 lines of Rust (`src/*.rs` + `src/bin/*.rs`);
7,620 lines total in the crate tree including `tests/inventory_parity.py`
and `Cargo.toml`. No Rust source was edited in this pass: the crate already
separates domain (`expr.rs`, `outcome.rs`), store/infrastructure (`store.rs`),
inventory (`inventory.rs`), library root (`lib.rs`) and CLI adapter
(`src/bin/aleph_ir.rs`), and errors already travel as typed outcomes. No
internal Clean-Architecture refactor was performed or claimed; see §5.

## 2. Importer / reference rewiring (repo-wide census first)

Census method, at base `44462649`: GitHub code search for `src/aleph/ir`,
`aleph/ir`, `src/aleph` (14–17 files, all inside the silo or the ANA-000
paper set) **and** a full local-tree grep (same 16 files). No Cargo.toml
outside the crate references `aleph-ir`; there is no workspace member or
path-dependency on the old location. Functional importers rewired:

| File | Change |
|---|---|
| `omega_engine_one_aleph_ir/aleph_ir/engine_client.py` | binary lookup path `src/aleph/ir/target/<profile>/aleph-ir` → `src/alephir/target/<profile>/aleph-ir`; error text updated |
| `src/alephir/tests/inventory_parity.py` | usage path updated; default `--bin` → `src/alephir/target/debug/aleph-ir`; `REPO = HERE.parents[4]` → `parents[3]` (one directory level removed) |
| `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py` | docstring: production crate is now `src/alephir` |

Living documents mechanically path-updated (`src/aleph/ir` → `src/alephir`,
no other text changed): `omega_engine_one_aleph_ir/README.md`,
`DECISIONS.md` (plus new entry D027 recording this rename),
`TEST_PLAN.md`, `docs/convergence.md`, `docs/declaration_audit.md`,
`docs/dual_vertical_implementation_plan.md`, `docs/implementation_status.md`,
`docs/roadmap.md`, `atlas/ANA-000-ONE-ALEPH/paper.md`,
`atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md` (evidence-column paths in
`ALEPH-C01`, `AIR-C01`, `AIR-C03` only; no claim text changed). The change is
recorded in `atlas/ANA-000-ONE-ALEPH/paper_change_log.md`.

Historical material **not** rewritten (paths inside are as-was):
`atlas/ANA-000-ONE-ALEPH/paper_change_log.md` entries before 2026-12-25, and
the generated research merges in §4 marked HISTORICAL, which carry a banner
added by this pass. Out-of-silo prose matches (`fm/lean/Aleph/IrLedgerCore.lean`,
`fm/lean/paper_local_lean_inventory.py`, `atlas/ANA-300-TFQM/ONE_PHYSICS.md`)
name "Aleph/IR" as prose, not the crate path, and are untouched.

## 3. Lean home — already canonical, confirmed and censused

- `find omega_engine_one_aleph_ir -name '*.lean'` at base: **0 files.** No
  residual Lean had to move; target "all AlephIR Lean in `fm/lean/AlephIR/`"
  already held and still holds.
- `fm/lean/AlephIR/`: **18 files, 1,693 lines**, registered in
  `fm/lean/lakefile.toml` as `[[lean_lib]] name = "AlephIR"` with roots
  `DemandCheck, ExportIR, FiniteLiftObstruction, MarkedPartition,
  ReconstructIR`, plus `[[lean_exe]] name = "aleph-demand-check"`.
- Column-0 declaration census (theorem/lemma/def/structure/inductive/
  abbrev/instance) per file: DemandCheck 17, ExportIR 18,
  FiniteLiftObstruction 9, MarkedPartition 26, ReconstructIR 4,
  Pilot/Bridge 7, Pilot/Checked 12, DeclarationTools/GraphAuditProbe 1,
  DeclarationTools/DuplicateAuditProbe 0, Fixtures (9 files) 3–7 each.
  Pilot/, DeclarationTools/ and Fixtures/ files are **not** lake roots;
  they are compiled only as reached (Fixtures are inputs to the checkers).
- Text census for `sorry`/`admit` in `fm/lean/AlephIR/**/*.lean`: none.
  `axiom` occurs only inside checker code strings in `ReconstructIR.lean`
  ("unapproved axiom …") and one doc comment in `DemandCheck.lean`.

## 4. `omega_engine_one_aleph_ir/` inventory and disposition

183 files, 69,161 lines, 4,103,989 bytes at base. Every file is accounted
for exactly once below (directory-level disposition; full file list is the
`git ls-files` output for this directory at base, reproduced in the PR).

| Directory | Files | Lines | Disposition |
|---|---:|---:|---|
| `.` (root) | 9 | 1,455 | RETAINED. `README.md`, `CLAIM_LEDGER.md` are the canonical living docs. `DECISIONS.md`, `TEST_PLAN.md` living record (path-updated). `BENCHMARKS.jsonl`, `PR1274_EVALUATION.md`, `README_TRANSPORT_IR.md`, `REMEDIATION_LOG.md` historical record, retained verbatim. `ballc.py` retained entry point. This ledger added here. |
| `aleph_ir/` | 36 | 21,070 | RETAINED as the Python oracle/controller layer. **Reduction to thin controllers NOT completed** — fenced residual, §5. `engine_client.py`, `component_boundary.py` rewired in this pass. |
| `bridge/` | 1 | 217 | RETAINED (`finite_lift_obstruction.py`). |
| `distinctions/` (+ `cp2/`, `cp3/`, `cp4/`) | 23 | 3,105 | RETAINED research checkpoints (reports, specs, checkers, fixtures). Absorption into paper/claim ledger owed — fenced residual, §5. |
| `docs/` | 11 | 13,793 | Living docs path-updated. `research_aleph_ir_006_mergedmarkdown.md` (982,549 B), `research_aleph_ir_006_mergedjson.json` (60,443 B), `research_aleph_ir_006_mergedtext.txt`, `research_aleph_ir_006_reconstruction_experiment_001.md` are HISTORICAL generated merges of a past experiment: retained verbatim, bannered by this pass (JSON carries no banner; this ledger is its banner). Deletion decision is Jeremy's. |
| `llr/` (+ `evidence/`) | 18 | 2,236 | RETAINED harness + evidence receipts (evidence is historical record). |
| `pilot/` (+ `evidence/`) | 8 | 234 | RETAINED (`Aleph_IR_NF.md` design, custody note, sources, evidence TSVs). |
| `receipts/ball-demo/` | 12 | 9,815 | HISTORICAL receipts, retained verbatim. |
| `tests/` (+ `fixtures/`) | 41 | 12,718 | RETAINED test suite. |

**Deletions in this pass: none** inside `omega_engine_one_aleph_ir/`, and
none anywhere except the old crate path itself, whose content moved intact
under §1. No credit, attribution, or license file was touched.

## 5. Fences — what this pass does NOT establish

- **Python reduction (target 4) not done.** The 36-module Python package
  (21,070 lines) is retained whole. Differential parity was re-proved in
  this pass only for the inventory surface (`inventory_parity.py`, 20/20)
  and the engine-client/component-boundary suite (7 unittest tests). Parity
  for `detect.py`, `compression.py`, `converge.py`, `generalize.py`,
  `transport_ir.py`, `verify.py`, `production.py`, `corpus_pipeline.py`
  against their Rust counterparts was **not** re-run here, so no Python
  module is deleted on this pass's evidence.
- **Docs/distinctions absorption (target 1) not done.** Tightening
  `omega_engine_one_aleph_ir/` to a few files requires reading and absorbing
  23 distinctions files and 11 docs files into the paper and claim ledger;
  that coverage work is owed, by name, in §4. Claiming the directory
  "tightened" on this pass would be false.
- **No Rust internals refactor.** The crate was renamed and re-verified, not
  restructured; `store.rs` remains 3,218 lines. No dormant authority/minting
  machinery was found by the rename census, but no dedicated audit of that
  question was run in this pass either — it is not claimed either way.
- **Axiom audit scope.** The lake build's `#print axioms` output covers the
  16 audited declarations: 5 depend on no axioms, 8 on `[propext,
  Quot.sound]`, 3 on `[propext]` — all Lean core, no `sorryAx`, no custom
  axioms. Declarations without a `#print axioms` statement are covered by
  the successful kernel build only, not by an individual axiom audit.
- Whole-tree grep for the old path outside the sparse scope of this
  checkout was done via GitHub code search (counts in §2); a local
  full-tree grep on the exact pushed tree remains the landing check.

## 6. Verification receipts (run locally on this branch's tree)

Toolchain: cargo/rustc 1.85.0; Lean 4.35.0
(`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`, per
`fm/lean/lean-toolchain`); Python 3.12.3. All runs offline.

| Check | Command | Result |
|---|---|---|
| Rust debug tests | `cargo test --offline` in `src/alephir` | 39 passed, 0 failed (lib) |
| Rust release tests | `cargo test --offline --release` in `src/alephir` | 39 passed, 0 failed (lib) |
| Rust binaries | `cargo build --offline` and `--release` | `target/debug/aleph-ir`, `target/release/aleph-ir` built |
| Python/Rust parity | `python3 src/alephir/tests/inventory_parity.py` | 20/20 parity checks passed |
| Python engine parity | `python3 -m unittest tests.test_rust_engine_parity tests.test_component_boundary` in `omega_engine_one_aleph_ir` | 7 tests, OK |
| Lean build | `lake build AlephIR aleph-demand-check` in `fm/lean` | success, 9 jobs |
| Lean axioms | `#print axioms` lines in that build | 16 audited: ⊆ {propext, Quot.sound}; no sorryAx |
| Lean Mathlib | `fm/lean/lake-manifest.json` | packages: [] (zero dependencies) |
| Old-path grep (scoped, post-rename) | `grep -rn "src/aleph/ir" omega_engine_one_aleph_ir src fm/lean/AlephIR atlas/ANA-000-ONE-ALEPH` | occurrences remain only in (a) this ledger, whose subject is the rename, (b) bannered historical files (§2, §4), (c) pre-2026-12-25 entries of `paper_change_log.md` |

Receipts are regenerated against the final pushed HEAD in the PR body;
local build artifacts (`target/`, `.lake/`) are not committed.
