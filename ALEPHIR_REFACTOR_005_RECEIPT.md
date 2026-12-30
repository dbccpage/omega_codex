# ALEPHIR_REFACTOR_005 receipt: Rust-first corpus execution

AuthorityEffect: None.

Scope: TARGET 005 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md` (move heavy corpus orchestration, parallel ingestion and incremental scanning from Python to Rust). Phase 01-04 authority boundaries are kept: no verifier, replay census, export receipt, schema contract, storage check or accounting refusal was weakened. `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10; nothing in this phase produces or consumes a verification claim. TARGET 006 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), REPORTED (from the review, not re-run), ASSUMED (trusted, not checked), REFUTED (checked false), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `55e2e3165b` (main after Phase 04 merge #1846) |
| Implementation commit | the head of this PR (`claude/alephir-refactor-05-rust-corpus`) |
| Rust | rustc/cargo 1.100.1; `CARGO_INCREMENTAL=0`; new dependency `rayon 1` |
| Lean | 4.35.0 (`lake build AlephIR aleph-demand-check aleph-export-ir` in `fm/lean`: success) |
| Python | 3.13; `python3 -m unittest` in `omega_engine/alephir` |
| Machine | 4 vCPU, 15 GB RAM, Linux (cloud container) |

## Method

Each defect got a failing test or a measurement first, on the unmodified tree. On `55e2e3165b`, `aleph-ir sync` and `aleph-ir export-pool` were unknown subcommands (usage error, exit 2), so every test in `r9_phase05_sync.rs` and `r10_phase05_export_pool.rs` failed; `r8_phase05_import_header.rs` did not compile (no `domain::import_header`); `cli_inventory_uses_engine_envelope` failed at its first assertion (CHECKED). The SQLITE_BUSY defect was found by a new test, not by the review.

## Defects, reproductions, repairs

| Id | Defect | Before (CHECKED unless marked) | Repair | After (CHECKED) |
|---|---|---|---|---|
| a | No Rust Lean import-header parser (`parse_import_facts` only in Python) | `r8` does not compile | `domain/import_header.rs`: port of `_HeaderTokens` + `parse_import_facts` (`import-parser/v3`), byte-offset walk | 52/52 shared cases (`tests/fixtures/import_header_v3/cases.json`, made by the Python oracle) equal in Rust; the Python test re-derives the file from the oracle |
| b | `Inventory.scan` re-walks and re-hashes every file on every call (review: O(N²/B) under batching) | unchanged rescan of an 11-file tree: `processed 0`, yet 11 file reads (`test_python_rescan_rereads_every_file_rust_reads_none`) | `aleph-ir sync --root D --db S`: stat walk, reuse rows whose size + mtime_ns + parser version are unchanged and whose mtime is ≥ 2 s older than the hashing run (racy-timestamp rule), read/SHA-256/parse the rest in parallel (`rayon`), one batched writer | same tree: rerun reads 0, writes 0 fact rows and 0 closure rows |
| c | Python state written as a whole file per module (`run_state.json`, review: O(N²) bytes) | REPORTED (not re-run; the Python path is unchanged) | Rust state is SQLite rows: `sync_file` (facts), `sync_closure` (dep-fp/v1), `sync_run`, `export_job`; a write happens only for a changed row | 10,000-file forest: idle rerun 0 rows; 1 edit = 1 fact row + 7 closure rows (= file + its 6 reverse dependents) |
| d | Rust had no parallelism (`rayon` absent) | REPORTED; confirmed no `rayon` in `Cargo.toml` | `rayon` pool for read/hash/parse in `sync`; thread pool of exporter processes in `export-pool` | `--jobs 1` and `--jobs 4` give the same `state_digest`; real exporter 57.5 s vs 15.2 s |
| e | `worker.py` serial, leaks `.aleph-*` dirs, copies transitive `.olean`s per module | REPORTED (Python path unchanged) | `aleph-ir export-pool`: N workers, each runs `aleph-export-ir --pairs M F` with `LEAN_PATH` (no copies), stdout to `<shard>.tmp`, guard deletes it on every exit path, atomic rename; stale `*.tmp` from a killed run are removed at start; calling thread is the only SQLite writer, one row per finished job | 7 hermetic tests; 0 temp files left after failures and after a SIGKILL |
| f | SQLITE_BUSY: two processes opening a fresh database fail with `database is locked` | new concurrency test failed 4 of 5 runs: `sqlite-exec-error: database is locked (in: PRAGMA journal_mode=WAL;)`. Cause: `busy_timeout` was set after the WAL switch, and the WAL switch can return BUSY without calling the busy handler | `sqlite_ffi::open`: `busy_timeout` first, WAL switch retried for the same 5 s budget; `exec` errors now name the statement | 6/6 runs pass; two concurrent `sync`s both exit 0 with equal `state_digest` (shared by the Phase 03 corpus store, which uses the same `open`) |
| g | `aleph-ir inventory` emitted raw JSON, not the `EngineEnvelope` contract | `cli_inventory_uses_engine_envelope` failed (`schema` missing) | `canon`, `fingerprint`, `reuse`, `tree` wrap results in the envelope; an invalid reuse contract is `refused` (exit 11), infrastructure errors stay exit 2 | m1 3/3; `inventory_parity.py` updated to read the payload: 20/20 |

## Schema changes

- New: `aleph_ir.sync-store/v1` (SQLite tables `sync_meta`, `sync_file`, `sync_closure`, `sync_run`, `export_job`), `aleph_ir.sync-report/v1`, `aleph_ir.export-pool-report/v1`, `aleph_ir.import-header-cases/v1` (shared cases file).
- Changed: `aleph-ir inventory *` output is now `aleph_ir.engine_result/v1` with the old object as `payload`. Only consumer found: `src/alephir/tests/inventory_parity.py` (updated). `converge.py inventory` is a separate Python command and is unchanged.
- Unchanged: export-ir-v2 records and receipts, the corpus store schema and its coverage semantics, replay receipts, account ledgers.

`sync` semantics (all CHECKED by tests):

- One database per root: another root is refused `sync-root-mismatch` (exit 11); a different module root `sync-module-root-mismatch`.
- `module` = `module_of(relpath(root, module_root)/rel)`; walk follows Python `os.walk(followlinks=False)`; the database and its `-wal`/`-shm`/`-journal` files are never inventoried; any walk or read error aborts with exit 2 before deletion reconciliation.
- `dep-fp/v1` closure per file via the existing Rust `fingerprint_dependencies`; import status (`resolved`, `ambiguous`, `unsupported`, `external`, `missing`) ported from `Inventory._import_status`, including its file-system probes for unresolved names.
- Crash safety: fact rows commit in batches (each row records the bytes it hashed); deletions, changed closures and the run's `complete` mark commit in one transaction. `state_digest` = SHA-256 over the joined fact + closure rows in path order (no stat facts, no timestamps).
- `--max-reads N`: budget stop (exit 13) after N files read and committed. `--verify-all`: re-read everything.

`export-pool` semantics: needs a complete `sync`; per Lean module, olean = `<olean-root>/<components>.olean`; current = `done` row with the same closure fingerprint, exporter SHA-256, settings and olean stat (or olean SHA-256 after a re-hash) and the shard present; failed jobs are not retried without `--retry-failed`; `--limit N` is a budget stop. `done` means exit 0, every stdout line a JSON record of that module, exactly one `aleph_ir.export_receipt/v2` line, shard renamed into place. It does not validate the receipt or claim completeness (stated in `non_claims`).

## Benchmarks (CHECKED, this machine)

Real tree `fm/lean` (`aleph-ir sync --root fm/lean`, release build, 4 jobs; RSS from `getrusage` of the child):

| Run | Files | Read | Bytes read | Fact rows / closure rows written | Wall | Peak RSS |
|---|---|---|---|---|---|---|
| cold cache, first run (before memory repair) | 222,338 (222,101 `.lean`) | 222,338 | 2,633,157,769 | 222,338 / 222,338 | 45.2 s | 972 MB |
| warm cache, first run (after memory repair) | 222,338 | 222,338 | 2,633,157,769 | 222,338 / 222,338 | 13.5 s | 579 MB |
| idle rerun | 222,338 | 0 | 0 | 0 / 0 | 9.4 s | 545 MB |

Phases of the idle rerun: walk 0.57 s, reuse decision 0.28 s, closure 6.2 s (in-memory dep-fp over 222k nodes and 688k edges), commit 1.7 s (point comparison, 0 writes). First-run disk writes: 1,260,408 blocks of 512 B (database 311 MB + WAL); idle rerun: 176 blocks. Closure status 1,178 complete / 221,160 incomplete; edges 2,044 resolved, 686,243 external, 171 missing (fm/lean imports Mathlib/Std, which are outside the tree).

The 972 MB first measurement held all facts, closures and change lists in memory; the repair streams the closure comparison through point lookups and computes the digest in SQLite. Same `state_digest` before and after (`da68d0fa...`).

Synthetic forest (10,000 `.lean`, binary import tree, as in `r9`): cold 0.26 s, 26 MB; idle 0.18 s, 0 rows; edit of `M1250` → 1 read, 1 fact row, 7 closure rows, 0.17 s.

Live export, real `aleph-export-ir` (`--pairs`, environment mode) on `fm/lean/Aleph` after `lake build GenesisCoreFoundations SpineNumberedReplays CosmosCheckpointNumbered` (partial build: 231 oleans; the full build fails on main, as recorded in Phase 02):

| Jobs | Modules considered | Exported | Artifact missing | Records | Shard bytes | Wall | Sum of job times |
|---|---|---|---|---|---|---|---|
| 1 | 3,382 | 114 | 3,268 | 8,557 | 45,601,999 | 57.5 s | 57.1 s |
| 4 | 3,382 | 114 | 3,268 | 8,557 | 45,601,999 | 15.2 s | 58.0 s |
| 4, rerun | 3,382 | 0 (114 current) | 3,268 | | | 0.13 s | |

The 114 shards are byte-identical between 1 and 4 jobs; every recorded `shard_sha256` equals an independent Python `hashlib` recomputation; all 8,557 records load through the existing `aleph-ir ingest` (8,557 rows in `declaration`). Peak RSS 706 MB is the largest exporter child (Lean environment import), not the pool.

## Parity with the Python reference (CHECKED)

| Tree | Paths | Fields compared per path | Mismatches |
|---|---|---|---|
| synthetic (cycle, self-loop, quoted name, `module`/`public meta import all`, missing and external imports, malformed header, BOM, side `.txt`, `.LEAN`) | 11 | sha256, module, imports, side imports, modifiers, anomalies, fingerprint, certificate, closure status, reasons | 0 |
| `fm/lean/Aleph` (module root `fm/lean`) | 3,398 | same | 0 |
| `fm/lean` full | 222,338 files | same | OPEN: the Python oracle scan of the full tree was still running after 20 CPU-minutes when this receipt was committed; the 3,398-file Aleph slice (0 mismatches) is the CHECKED parity |

dep-fp/v1 and Tarjan parity on the graph cases of `inventory_parity.py`: 20/20.

## Test results (CHECKED)

| Command | Result |
|---|---|
| `cargo test --release --no-fail-fast` (src/alephir) | 127 passed, 0 failed (72 lib + 2 + 3 + 7 + 5 + 4 + 11 + 11 + 2 + 10) |
| `cargo test --no-fail-fast` (debug) | 127 passed, 0 failed |
| `python3 src/alephir/tests/inventory_parity.py --bin target/debug/aleph-ir` | 20/20 |
| `python3 -m unittest tests.test_phase05_rust_corpus` | 5/5 |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 + `aleph-export-ir` + `aleph-demand-check` built) | 766 run; failures 3, errors 5, skipped 7: the same 8 Phase 01-04 baseline tests, no new failure (761 in Phase 04 + 5 new) |
| `r9` concurrency test, 6 consecutive runs after repair f | 6/6 |

## Remaining trust assumptions

- ASSUMED: outside the 2 s racy window, a content change moves size or mtime. `racy_timestamp_rule_and_its_documented_limit` shows the limit: an edit that restores both size and mtime is not seen until `--verify-all`. Every report states the rule (`reuse_rule`).
- ASSUMED: `char::is_alphanumeric` / `char::is_numeric` stand in for Python `\w` / `\d`; they can differ only on non-ASCII letter-numbers and some combining marks at the start of an identifier. No difference occurred in the shared cases or in the parity runs above.
- The import facts are a syntactic header parse, not elaborator-verified (stated in every report). Fingerprints are invalidation indexes, not certificates.
- A `done` export job is a transport fact; receipts and provenance are validated later by the existing validators, not by the pool.
- Concurrent `sync` runs on one database are serialized by SQLite and reach the same state; a killed run leaves its `sync_run` row in state `running` with no `finished_ns` (not relabelled).

## Unsupported or deferred (OPEN)

- Parallel JSONL parsing inside `aleph-ir ingest` feeding the single writer: not built. `ingest` is still one reader and one writer per call; `export-pool` parallelises the export processes and produces one shard per module, which `ingest` reads serially (CHECKED working, not parallel).
- The Python orchestration (`production_run.py`, `production_state.py`, `worker.py`, `inventory_store.py`) is unchanged and not yet a client of `sync` / `export-pool`; retiring the duplicates is coordinated with TARGET 006.
- `sync` reads every `.olean`/binary file under the root the same way Python does (non-Lean files are scanned for side imports). Under `fm/lean` there are no build outputs, so this costs nothing here; a root containing `.lake/` would hash it.
- Closure recomputation is in-memory O(N + E) per run (6 s at 222k files); only writes and source reads are incremental.
- `export-pool` does not build `.olean`s (`lake build` stays the caller's step) and does not call `aleph-ir account`; no ledger is produced in this phase.
- Windows: not run live. Paths are joined with `/` and the stand-in exporter tests are POSIX-only (`#![cfg(unix)]`).
- 100k-file timing at cold cache with the repaired memory profile: the cold 45 s run predates the memory repair; the warm 13.5 s run is after it.

## Baseline failures (unchanged, CHECKED)

`test_digests_match_raw_files`, `test_astra_documents_and_baseline`, `test_second_wave_is_bounded_and_targeted`, `test_six_assignments_three_families` (aleph_ir_006 custody), `test_dv_r08_coda_consolidation_lean_targets_verified`, `test_toolchain_mismatch_flagged_not_promoted` (fixture never committed), import errors `test_rust_engine_parity`, `test_store_compat_and_recovery`.

## Files

Rust (`src/alephir`): `Cargo.toml`/`Cargo.lock` (`rayon`), `src/domain/import_header.rs` (new), `src/infrastructure/source_scan.rs` (new), `src/infrastructure/sync_store.rs` (new), `src/infrastructure/export_runner.rs` (new), `src/application/sync_op.rs` (new), `src/application/export_pool_op.rs` (new), `src/infrastructure/sqlite_ffi.rs` (repair f), `src/bin/aleph_ir.rs` (`sync`, `export-pool`, inventory envelope), module lists, tests `r8_phase05_import_header.rs`, `r9_phase05_sync.rs`, `r10_phase05_export_pool.rs` (new), `m1_cli_contract.rs`, `inventory_parity.py`.

Python (`omega_engine/alephir`): `tests/test_phase05_rust_corpus.py` (new), `tests/fixtures/import_header_v3/cases.json` (new). No production Python changed.

## Phase 06 handoff

- `aleph-ir sync` + `aleph-ir export-pool` are the Rust path for discovery and export. Phase 06 can retire the Python duplicates (`Inventory.scan`, `worker.py`, the `run_state.json` loop) by calling them, keeping `test_phase05_rust_corpus.py` as the parity guard until the Python reference is removed.
- The shared cases file `tests/fixtures/import_header_v3/cases.json` must stay green in both languages; bump `import-parser/v3` in both on any grammar change.
- `inventory` now speaks the envelope; any new consumer must read `payload`.
- Windows live run and the POSIX-only stand-in exporter tests are still owed (TARGET 006).
- No claim of Lean reconstruction, mathematical equivalence, verified consolidation or corpus-wide compression is made.
