# DER-10586 · Five-file census of the 2026-11-15 archive reading

`CW-M35-ARCHIVE` · map: `N15` · terms: `S0_lean_core_host` · layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`

## What is counted

The inputs are five copies under
`dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/`.
They report a reading made on another machine. The archive revision named in
the inventory is `51ef9154c86276f4bd740e93f21fe0a6f672d5bf`.

| Copy | Bytes | SHA-256 | Use |
|---|---:|---|---|
| `inventory/coverage_ledger.jsonl` | 605199 | `3d4a00e2356d50c5a9811bdc7f44043940edbc7272563b7ee5802ddcecf95dea` | Count file rows, named ZIP members, and distinct recorded digests. |
| `inventory/gaps.json` | 3 | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` | Count entries in the gap list. |
| `inventory/summary.json` | 1318 | `f6583a1bbbee1055cd0c0cd79845c95abd9836355b9ea9742c8c8f716fcf904a` | Compare inventory totals and file buckets. |
| `obligations/open_obligations.jsonl` | 818571 | `1f71b05eb14bc7a8d09d463abfe43b84b1ecb822d491321d430835bfbd3b74ba` | Count matched rows by paper and status. |
| `obligations/summary.json` | 1302 | `2f238b8baacc3b0cc4e3a6b0d943b85ebd0bfb071456b6bdaecb5223467cd1e7` | Compare those counts and read the historical DAG fields. |

A null `member` marks a file row. The four file buckets give
`841 + 121 + 5 + 208 = 1175`. The 447 member rows bring the ledger to 1622
rows; they do not enter the file buckets. The 999 distinct digest strings
are counted across both kinds of row. `999 ≤ 1175` holds for this snapshot;
the general bound for deduplication is the number of input rows. The gap
list is `[]`, matching the summary's zero. This says what the report lists,
not that nothing was missed on the other machine.

Papers `004`, `006`, `007`, and `008` contribute `745`, `247`, `665`, and
`806` rows: `745 + 247 + 665 + 806 = 2463`. Counting a row does not settle
the obligation it names. The summary reports `dag_nodes = 41002` and
`papers_009_012_in_dag = false` at the source pin, before later Codex DAG
additions. Neither field is inferred from the 2463 rows.

## Scope

`ArchiveOwedCensus` gives the five-name partition and the arithmetic on the
reported values. Its scope theorem leaves an arbitrary live DAG reading and
the `DER-10531` index numerals unchanged. The Rust test hashes the raw bytes
of each copy before decoding that same buffer. It does not open paths named
inside the records, repeat the original archive reading, or count nodes in
the live `dag/derivation_dag.json`. The archive index numerals stay at
`DER-10531`.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ArchiveOwedCensus --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/archive_owed_census_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m35_archive_owed_census
```

## Claim hygiene

1. **What it supports:** Exact raw-byte custody, conservation arithmetic across `1622` inventory rows and `2463` historical obligation rows, and `9` constructive Lean 4.33.0 theorems scoped to the 2026-11-15 snapshot.
2. **What it does not support:** Live census of `dag/derivation_dag.json`, discharge of the listed open obligations, or any change to the `DER-10531` archive index numerals.
3. **Narrowest defensible claim:** The five copied snapshot files match their recorded byte lengths, SHA-256 digests, and internal subtotals without modifying `DER-10531` or live DAG counts.
4. **Next test needed:** Re-run `validate_derivation_dag` and `check_primitive_difference --verify-receipt` across all promoted nodes.
