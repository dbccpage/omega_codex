# ALEPHIR_REFACTOR_004 receipt: verified compression accounting

AuthorityEffect: None.

Scope: TARGET 004 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md` (four defects, a-d below). Phase 01-03 authority boundaries are kept: no verifier, replay census, export receipt, schema contract or storage check was weakened. TARGET 005 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), REPORTED (from the review, not re-run), ASSUMED (trusted, not checked), REFUTED (checked false), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `f2f9dd3e24` (main after Phase 03 merge #1843) |
| Implementation commit | the head of this PR (`claude/alephir-refactor-04-compression-accounting`) |
| Rust | rustc/cargo 1.100.1; `CARGO_INCREMENTAL=0`; new deps `flate2 1`, `zstd 0.13` (default features off) |
| Lean | 4.35.0 (`lake build AlephIR aleph-demand-check aleph-export-ir` in `fm/lean`: success) |
| Python | `python3 -m unittest` in `omega_engine/alephir` |

## Method

Each defect got a failing test first, run against the unmodified tree (CHECKED "before" column). Rust tests drive the two binaries (`tests/r7_phase04_accounting.rs`), so the same file ran before the repair. Python tests: `tests/test_phase04_replay_receipt.py`, `tests/test_phase04_env_query_decoded.py`.

## Defects, reproductions, repairs

| Id | Defect (review) | Before (CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| a | Compression accounting only in Python (`compression_account`), declared costs, no `.lean` source baseline, no shared/incremental split | `aleph-ir account`: usage error (exit 2); 7 account tests fail | Rust `domain/accounting.rs` + `infrastructure/account_io.rs` + `aleph-ir account --manifest M.json [--lean BIN]`. Manifest `aleph_ir.account-manifest/v1`; ledger `aleph_ir.account-ledger/v1`. Every listed file is measured (bytes, SHA-256); archive + incremental files form `incremental_corpus_bytes`, shared files `shared_infrastructure_bytes`; a path charged twice refuses `duplicate-cost-entry`. Every `*.lean` under `source_root` (not a chosen subset) is measured raw, zlib-9 and zstd-19 (concatenated and per file); no source root needs `source_absent_reason`, else `source-baseline-missing`; a root with no `.lean` refuses `source-baseline-empty`. Ratios are exact integer pairs against raw/zlib-9/zstd-19 source; the literal-JSONL ratio is printed only beside them. Modes M1-M5 (M4 needs demand + loss ledger; M5 has credit `none`) | 9/9 Rust account+budget tests pass; tampered archive and declared-digest mismatch exit 11 |
| b | `checker_validate_replay` always raised `CheckerValidationUnavailable` (row as first built at `d6c8758e`; authority narrowed by the final repair below) | any call raised; a receipt could not be offered (no parameter) | `checker_validate_replay(payload, relation, receipt=None, *, observed_toolchain=None)`. No receipt: still `CheckerValidationUnavailable`. With a receipt (`aleph_ir.replay-receipt/v1`, `domain/replay_receipt.py`): SHA-256 must recompute, `payload_sha256` = SHA-256 of payload, toolchain = observed toolchain, axioms inside `{propext, Quot.sound, Classical.choice}` by exact full name, `kernel_checked`/`policy_checked`/`edge_promoted` true, `left != right`, class promotes the relation; else `CheckerValidationRefused(code)`. Producer: `infrastructure/replay_receipts.mint_replay_receipt` runs the hardened Phase 01 `verify_replay` on one pair and seals a receipt only for an unconditional full-domain promotion; `validate_live` measures the toolchain (`lean --version`). `compression_account(checker_evidence=...)` re-validates each receipt; after the final repair it refuses `archive-verification-unavailable` (see below) | shared cases file (20 cases) same codes in Python and Rust; live mint on a compiled module works; specialized-agreement pair refused. (At `d6c8758e` the minted receipt verified an account; the final repair removed that authority.) |
| c | `aleph-ir-subst-verify` charged `NODE_BUDGET` after building the expansion | 329 KB archive (~197M-node expansion, > 100M budget) under a 4 GB address cap: `memory allocation of 2 bytes failed` (abort), no refusal. `--node-budget` ignored | `expansion_cost(template, image sizes)` charged before `substitute`; saturating counts; `--node-budget N`; refusal report carries `expanded_nodes_before_refusal`. Same pre-charge in the Python decoder (`subst.expansion_cost`), whose budget convention differs (FORMAT.md allows that) | same archive refused `expansion-budget` with 0 nodes expanded (test bound 20 s; not timed further); exact budget boundary 15 refused / 16 decodes |
| d | `env_query_check.py` compared env-query records against `reference.jsonl`, not the decoded candidate | 1-node mutation in `archive_pilot.json`: report `ok: true`, 2/2 matched | Decodes `results/archive_pilot.json` with `subst.decode_records`, compares re-derived records with the decoded ones, adds `decoded_vs_reference`, `archive_sha256`, `compared_against`; an undecodable archive fails with `decode_refusal` | same mutation: `ok: false`, `field_mismatches: {type_tree: 1}`; bad count: `decode_refusal: count-mismatch` |

Adversarial counterexamples from the review (CHECKED by tests): archive 100x smaller than literal JSONL but larger than raw `.lean` → `beats.incremental_vs_literal_jsonl: true`, `beats.incremental_vs_source_raw: false`; receipt from another toolchain → `replay-receipt-toolchain-mismatch`; receipt for another payload/expression digest → `replay-receipt-payload-mismatch`; one edited field after sealing → `replay-receipt-digest-mismatch`; one tampered archive byte → exit 11 `archive-digest-mismatch`.

## Real corpus run (CHECKED)

Mark (`Aleph.«0.0.0.0.1.Mark»`), native `aleph-export-ir --include-proofs --scan-only`, packed by the production owner (`pack_records`, chose `dag-strings`), decoder `production_archive.py` charged as shared, `--lean` measured toolchain:

| Item | Bytes |
|---|---|
| `.lean` source raw / zlib-9 / zstd-19 | 13,536 / 4,287 / 4,172 |
| literal ExportIR JSONL | 630,201 |
| incremental (archive) raw / zlib-9 / zstd-19 | 235,211 / 24,427 / 18,955 |
| shared (decoder source) | 28,772 |
| total | 263,983 |

Beats JSONL (235,211 < 630,201); loses to every source baseline: 17.4x raw source, 4.5x even zstd-vs-zstd (18,955 vs 4,172). This is an M2 byte account, not a compression claim.

## Schema changes

- New: `aleph_ir.account-manifest/v1`, `aleph_ir.account-ledger/v1`, `aleph_ir.replay-receipt/v1` (canonical JSON = sorted keys, compact, UTF-8; Rust and Python produce the same digest, CHECKED on a non-ASCII case).
- `compression_account`: new keyword `checker_evidence`; new refusal `archive-verification-unavailable` (ranked just above `caller-asserted-replay`); `replay_evidence_class` may be `receipt-integrity-only`. `verified_mathematical_consolidation`, `consolidation_ratio_exact` and `certificate_cost` stay `None` for every input, as before Phase 04.
- `checker_validate_replay`: new optional `receipt`, keyword `observed_toolchain`; returns `ReceiptIntegrity` (integrity only); new exception `CheckerValidationRefused`.
- Ledger: `cost_classes`, `mode_semantics`, `replay_receipt.authority`; supplied receipts are charged as incremental bytes.
- `aleph-ir-subst-verify`: `--node-budget`, `node_budget` and `expanded_nodes_before_refusal` in refusal reports. `env_query_check.json`: `compared_against`, `archive_sha256`, `decoded_vs_reference`, `decode_refusal`.
- No export-ir-v2 record, export receipt, SQLite schema or Phase 03 coverage semantics changed.

## Exact results (CHECKED)

| Command | Result |
|---|---|
| `cargo test --release --no-fail-fast` (src/alephir), after final repair | 104 passed, 0 failed (68 lib + 2 + 3 + 5 + 4 + 11 + 11) |
| `cargo test --no-fail-fast` (debug), after final repair | 104 passed, 0 failed |
| `tests/r7_phase04_accounting.rs` on the unmodified tree | 8/8 failed (the 9th, wide blow-up, added after; its before-run is the abort above) |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 + native exporter on PATH), after final repair | 761 run; failures 3, errors 5, skipped 7: the same 8 Phase 01-03 baseline tests, no new failure |
| `tests.test_phase04_replay_receipt` (incl. live mint + F02 controls with genuine receipts), with `test_step1_defects`, `test_aleph_ir_005`, `test_phase04_env_query_decoded`, `test_subst` | 97 OK |


## Final repair (review of `d6c8758e`, F01-F03)

### Authority classification

| Path | Before repair (`d6c8758e`) | After repair |
|---|---|---|
| Self-sealed receipt, every flag true, digest recomputed (Rust `account`) | `verified_mathematical_consolidation: true`, exit 0 (the Rust "ok" test expected this: REFUTED as a positive control) | exit 11 `archive-verification-unavailable`; without the claim the ledger is accepted with `verified_mathematical_consolidation: false`, `replay_receipt.authority: integrity-only` |
| Same receipt via `checker_validate_replay` + `compression_account` (Python) | `verified-relation`, `verified_mathematical_consolidation: True`, exact ratio | `ReceiptIntegrity` (integrity only) → `archive-verification-unavailable`, verified `None`, ratio `None`, `replay_evidence_class: receipt-integrity-only` |
| `lean --version` measured (`--lean`, `validate_live`) | treated as part of verification | toolchain consistency only; documented as no evidence that replay ran |
| Genuine receipt from `mint_replay_receipt` (runs the Phase 01 verifier in-process) | verified the account | pair evidence only; account refuses `archive-verification-unavailable` |
| Caller-asserted bindings | refused | refused (unchanged) |

`CheckerValidatedReplay` is removed again (renamed `ReceiptIntegrity`, which has no verify path), and `test_no_dormant_minting_machinery` once more forbids that name. The verified branch in `compression_account` was deleted rather than left dormant.

### Counterexamples and results (CHECKED)

| Control | Rust (`f02_negative_controls_never_verify`, `verified_claim_needs_bound_receipt`) | Python (`test_phase04_replay_receipt`) |
|---|---|---|
| F01: valid self-sealed receipt, flags true, digest recomputed | exit 11 `archive-verification-unavailable` | `archive-verification-unavailable`, verified `None` |
| F02.1 genuine receipt for an unrelated declaration pair | exit 11 `archive-verification-unavailable` | live minted receipt (A.S/B.T) on an archive naming X.p/Y.q: `archive-verification-unavailable` |
| F02.2 genuine receipt for an unrelated archive | exit 11 `replay-receipt-payload-mismatch` | `CheckerValidationRefused` |
| F02.3 one-node mutation, archive + receipt digests recomputed | exit 11 `archive-verification-unavailable` | `archive-verification-unavailable` |
| F02.4 archive with one verified and one unverified transformation | exit 11 `archive-verification-unavailable` | live minted receipt: `archive-verification-unavailable` |

None establishes verified consolidation. Archive-to-proof correspondence is not implemented in Phase 04, so every verification claim fails closed.

### F03: cost classes

The ledger now has `cost_classes`: `declared_artifact_bytes` (= measured total of what the caller's manifest lists, `declared_by: caller-manifest`, `declared_package_complete: false`), `reconstruction_complete` (`status: unchecked`, `bytes: null`) and `verification_complete` (`status: unavailable`, `bytes: null`). A supplied receipt file is charged to `incremental_corpus_bytes` as role `replay-receipt` (test `f03_cost_classes_and_mode_semantics`). `mode_semantics` reports `mode_declared_only: true`, `reconstruction_checked: false`, `demand_preservation_checked: false` for every mode; M1 and M4 say in `detail` that exact-source reconstruction / demand preservation was not checked.

### Mark experiment, complete accounting (CHECKED, re-run after repair)

Inputs: `fm/lean/Aleph/0.0.0.0.1.Mark.lean` (source root, 1 file); native `aleph-export-ir --include-proofs --scan-only` on the built `.olean` → 132 records, 630,201 B JSONL; `pack_records` (production owner) chose `dag-strings` → archive 235,211 B; decoder `aleph_ir/infrastructure/production_archive.py` charged as shared (28,772 B); `--lean` measured toolchain; no receipt; no claim.

| Item | Bytes |
|---|---|
| `.lean` source raw / zlib-9 / zstd-19 | 13,536 / 4,287 / 4,172 |
| literal ExportIR JSONL | 630,201 |
| incremental (archive) raw / zlib-9 / zstd-19 | 235,211 / 24,427 / 18,955 |
| shared (decoder source) | 28,772 |
| declared total | 263,983 |
| reconstruction-complete / verification-complete | unchecked / unavailable |

Ratios (exact pairs): incremental vs source raw `[235211, 13536]` (17.4x larger), vs zlib-9 `[235211, 4287]`, vs zstd-19 `[235211, 4172]`; zstd-vs-zstd `[18955, 4172]` (4.5x larger); total vs raw `[263983, 13536]`; incremental vs JSONL `[235211, 630201]` (the only comparison it wins). Not counted because the manifest did not list them: Python runtime, the Lean toolchain, `aleph-export-ir` binary, the `.olean` the export read.

### Remaining unsupported claims

- Verified mathematical consolidation of any archive: unsupported; refused everywhere (`archive-verification-unavailable`).
- Receipt authenticity: unsupported (no signature); receipts are integrity-only.
- Reconstruction-complete and verification-complete costs: not computed.
- M1 exact-source reconstruction and M4 demand preservation: not checked.

### Phase 10 obligation (exact)

Implement a verification path that (1) decodes the archive with the independent decoder, (2) maps each substitution/consolidation transformation to the original and decoded declarations it rebuilds, (3) runs the existing hardened verifier (`verify_replay`) on exactly those relations under the reconstruction demand, (4) requires every transformation and residual in the archive to be covered, and (5) binds the result to the archive and residual digests in-process. Only that path may set `verified_mathematical_consolidation`.

## Remaining trust assumptions

- ASSUMED: a replay receipt is integrity-bound by SHA-256, not authenticated (no signature). Anyone can seal a receipt; validation proves binding and consistency, not that a Lean process produced it. Ledger field `authenticated: false`.
- ASSUMED: without `--lean`, the account compares receipts with the manifest-declared toolchain (`toolchain_source: manifest-declared`); with `--lean` it is measured and must also equal any declared value.
- The minter's binding of payload to pair is its statement: nothing checks that the archive decodes to declarations that use the verified pair, so verification claims fail closed (Phase 10).
- zlib/zstd sizes come from `flate2`/`zstd` crates at fixed levels 9/19; other implementations may differ by a few bytes.
- Lean toolchain, OS and Python runtime are outside the ledger unless the manifest lists them (stated in `non_claims`).

## Unsupported or deferred (OPEN)

- Python `compression_account` stays as the declared-cost API used by `ball.py`; it is not yet a thin client of `aleph-ir account`.
- Archive-to-proof correspondence (Phase 10 obligation above).
- M1 bit-exact source reconstruction check and M4 demand-answer replay are not run by the account; the ledger only enforces their declarations.
- `kernel_replay` stays `false` in `aleph-ir-subst-verify` and `env_query_check`: decoding and re-derivation are not kernel replay.
- `env_query_check` still calls the interpreted `lean --run ExportIR.lean --env-query`; moving it to the native exporter is TARGET 005/006 work.
- The substitution-compression corpus outputs (`reference.jsonl`, archives) are not in git (deleted 2026-12-26), so the review's 323 KB / 58.6 MB heldout figures were not re-measured (REPORTED); Mark is the real run here.
- Windows: no live run; source paths are joined with `/` for ordering and listing (platform-independent code).

## Baseline failures (unchanged, CHECKED)

`test_digests_match_raw_files`, `test_astra_documents_and_baseline`, `test_second_wave_is_bounded_and_targeted`, `test_six_assignments_three_families` (aleph_ir_006 custody), `test_dv_r08_coda_consolidation_lean_targets_verified`, `test_toolchain_mismatch_flagged_not_promoted` (fixture never committed), import errors `test_rust_engine_parity`, `test_store_compat_and_recovery`.

## Phase 05 handoff

- TARGET 005 (Rust orchestration) can call `aleph-ir account` for every run's ledger. It must not set `claims.verified_mathematical_consolidation`: that is refused until Phase 10. Receipts may be attached as integrity-checked, charged certificates only.
- Report `cost_classes` and `mode_semantics` with every ledger; declared bytes are not complete bytes.
- Receipts and ledgers share one canonical-JSON digest rule; the shared cases file `omega_engine/alephir/tests/fixtures/replay_receipt_v1/cases.json` must stay green in both languages.
- No claim of Lean reconstruction, mathematical equivalence, or corpus-wide compression is made.
