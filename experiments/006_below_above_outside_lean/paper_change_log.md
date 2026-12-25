# Below, Above, and Outside Lean — Change Log

`AuthorityEffect: None.`
**Companion Manuscript:** [paper.md](paper.md) · **Claim Ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)

## Entry 001 — 2026-12-24

- **Scope:** Initial source-bound entry authored strictly from the 11 user-specified files under `experiments/006_below_above_outside_lean/`.
- **Registered Claim IDs:** `BAOL-01` through `BAOL-15` (15 claims, 1-to-1 between [paper.md](paper.md) and [paper_claim_ledger.md](paper_claim_ledger.md)).
- **Decisions Recorded:**
  - Claim-ID prefix `BAOL-*` with 15 claims approved.
  - Both `BAOL-13` (`SPK-001-UAWD` vs `SPK-001-D1` policy mismatch) and `BAOL-14` (proposal-only `SPK-001-UAWD` content marked `MODEL_PROPOSAL` / `UNCOMPILED`) retained.
- **Exact 11-File Input Manifest:**
  1. [000_deepseek_full_review.md](000_deepseek_full_review.md) (361 lines)
  2. [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) (1415 lines)
  3. [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) (356 lines)
  4. [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) (236 lines)
  5. [004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md) (576 lines)
  6. [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) (116 lines)
  7. [006_gamma38_operad_review.md](006_gamma38_operad_review.md) (52 lines)
  8. [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) (288 lines)
  9. [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (472 lines)
  10. [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) (162 lines)
  11. `lean4/OperationalAndRound003.lean` (59 lines; pre-split path, split in Entry 002 into [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean) and [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean))
- **Live Lean 4 Receipt Captured for Entry 001:**
  - Command: `lean --version; lean -DwarningAsError=true experiments/006_below_above_outside_lean/lean4/OperationalAndRound003.lean`
  - Toolchain: `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
  - Exit status: `0` (zero warnings)
  - `#print axioms`:
    - `'Operational.decoder_preserves_fibers' does not depend on any axioms`
    - `'Operational.finite_no_decoder' does not depend on any axioms`
    - `'Round003.no_local_pr_box' depends on axioms: [propext]`
- **Provenance Anomalies Recorded:**
  - `delusional_idea/002_delusion_response_v001.md` contains two JSON responses carrying `derived_under_policy: SPK-001-UAWD` rather than `SPK-001-D1`, leaving `SPK-001-D1` Round 1 without a matching response (`BAOL-13`).
  - `006_gamma38_operad_review.md` summarizes Rust crates not present in the 11-file set and is quarantined as `UNSEEN_REPORT / OPEN` (`BAOL-09`).
- **Explicit Exclusions:** No content was imported from `delusional_idea/archive/`, sibling experiment directories, or external repository files.


## Entry 002 — 2026-12-24 (BAOL-15 execution)

- **Scope:** Execute the five `BAOL-15` obligations as far as evidence
  allows; full ledger and receipts in
  `baol15_execution/BAOL15_EXECUTION.md` (retired in Entry 005; see the mapping there).
  Claim IDs unchanged (`BAOL-01`–`BAOL-15`, 1-to-1 parity preserved).
- **Dispositions:** #1 host replay runner executed
  (`baol15_execution/host_replay_v4.py` (retired in Entry 005),
  exit `0`); #2 SPK-001-D1 dispatch packet prepared + validator executed,
  live dispatch fenced (no model call made; model/budget/seed Jeremy's);
  #3 UAWD 6-theorem snippet extracted and compiled (both Lean lanes);
  #4 Glue recast as replayable local checks, equivalence open; #5 Rust
  crates located in estate (`code/rust/protocol/operad_canon`,
  `code/rust/protocol/operads`, `code/rust/protocol/pfp_operads`),
  admitted by inspection, claims unpromoted, no cargo test run.
- **Rename mapping:** `lean4/OperationalAndRound003.lean` split into
  [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean)
  (namespace `Operational` → `ReportDecoder`) and
  [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean)
  (namespace `Round003` → `DeterministicLocalPRBox`); theorem names
  unchanged, old file deleted, no shim. Live references rewired in
  `paper.md`, `paper_claim_ledger.md`, and the 007 v4 calibration lines.
  Historical records (`delusional_idea/001`, `delusional_idea/archive/**`,
  Entry 001 manifest above) keep their original text.
- **UAWD003 receipt:** extracted byte-exactly from `003_univ_alg_wit_diff_response.md`
  (renamed from `003_univ_alg_wit_diff_response_v003.md` in PR #1618; blob `e640454b883f551527be61f2f63a6c3b879cb598`)
  §1.7, compiled warning-clean under Lean 4.33.0 and 4.35.0
  (13/19 zero-axiom, 6/19 `[propext]`), confirming the README/paper
  `CHECKED` claim (and the identical supplied receipt in PR #1618's
  appended DeepSeek response). PR #1618 already merged (`82b3e4f1`) and
  resolved the stale `_v003` references; nothing inside
  `the_universal_algebra_of_witnessed_distinction/` is edited here, and
  only the §1.7 `UNCOMPILED` status line in the renamed 003 response
  remains superseded by the `UAWD003.lean` receipt.
- **PR #1619 review repairs (2026-12-24):** aligned `host_replay_v4.py`
  to `007`'s wrapped-head wire syntax (`<<o><<p>...>...>` and `p`-root
  refusal in `n`), verified `007`'s own `user_prompt` and
  `canonical_refusal_wire` parse cleanly, fixed `--wire` CLI exit code
  to return nonzero on refusal, completed the 4-node DAG minifamily
  (distinct renamed `node_c`, guarded `O_forget`/`O_non_descent`,
  replayable 3-polygraph obstruction cell, exercised `rank_r`), made
  `substituted_check_refused` non-vacuous in `check_glue_recast`, added
  `AD06` file SHA-256 hashes and strict `process_integrity` checks plus
  UTF-8 I/O to `spk001d1_validate.py` (regenerated packet), rewired
  remaining `007` §2 calibration references and `UAWD003.lean` header
  filename, restored Lean `/--` doc comments, fixed this changelog's
  pre-split link, and synced `paper.md` / `paper_claim_ledger.md`.

## Entry 003 — 2026-12-25 (BAOL-15 obligation #5 Rust receipts)

- **Scope:** Execute sequential offline `cargo test` for the three Rust
  crates referenced in `006_gamma38_operad_review.md` (`BAOL-09`) and
  audit all 6 reported seams against on-disk source on `main`
  (`2e6832f0e4`). Full table in
  `baol15_execution/BAOL15_EXECUTION.md` (retired in Entry 005; see the mapping there).
- **Receipts:** `omega_operad_canon` 12/12 passed (3.21s), `omega_operads`
  90/90 passed (14 binaries/doc-tests, 26.15s), `pfp_operads` 1,305/1,305
  passed (73 binaries/doc-tests, ~1m) — total **1,407 passed, 0 failed,
  0 ignored**, exit `0`.
- **Seam Audit:** 5 of 6 seams confirmed on disk (`BoundaryRecord` count
  updated from 8 to 9 files in `code/rust/protocol/operads/`); Seam 2
  (`immune_port.rs` `decide()`) is stale/fixed on `main` (`:393–395` now
  returns `TWO_SIGNAL_COLLAPSE` when `!matched`).
- **Remaining Open:** live `SPK-001-D1` dispatch (`BAOL-15` #2), formal
  `Glue` equivalence (`BAOL-03`), and canonical `operad_canon` copy
  decision (`code/rust/protocol/` vs `src/omega_engine/operad_canon/`).

## Entry 004 — 2026-12-25 (confirmed `006` Rust seam repairs)

- **Scope:** Branch `fix/006-rust-seams` repairing Seams 1, 3, 5a, 5b and
  adding Seam 6 goal-slicing in `omega_operads/compose.rs`, while keeping
  Seam 4's 4 `Status::Proposed` entries honestly `Proposed` pending
  cross-estate migrations. Details in
  `baol15_execution/BAOL15_EXECUTION.md` (retired in Entry 005; see the mapping there).
- **Receipts (offline `cargo test`, sequential):** `omega_operad_canon`
  12/12 passed (15.62s), `omega_operads` 84/84 passed (14 binaries/doc-tests,
  16.78s), `pfp_operads` 1,306/1,306 passed (73 binaries/doc-tests, 44s) —
  total **1,402 passed, 0 failed, 0 ignored**, exit `0`.

## Entry 005 — 2026-12-25 (BAOL-15 execution condensation; `baol15_execution/` retired)

- **Scope:** Condense all of `baol15_execution/` (PR #1619, head
  `ce4d271a`; Entries 002–004) into [paper.md](paper.md) §V and
  `lean4/`, then delete the folder in the same PR, per Jeremy's
  explicit commission (git history is the recoverability). Base:
  `main` `8e3eee9dd210f9a422d7645c51a11628a92bcc8a` (folder blobs
  verified identical to the `18e2e931` fetch used for the runner
  re-runs). Claim IDs
  unchanged (`BAOL-01`–`BAOL-15`, 1-to-1 parity preserved); no claim
  status changed — `BAOL-13` live dispatch remains `OPEN`/fenced,
  `Glue` equivalence (`BAOL-03`) remains `OPEN`, Rust operad receipts
  remain as recorded in Entries 003–004 (not re-run here).
- **Condensation ledger — every source file accounted exactly once**
  (pre-deletion blobs, identical at `18e2e931` and at the PR base
  `8e3eee9d`; the folder is retrievable intact at either commit):

  | Source (blob, bytes, lines) | Destination | Carried / dropped |
  |---|---|---|
  | `baol15_execution/BAOL15_EXECUTION.md` (`08a8804e335b09574a4defdc1eda4e30b0383b81`, 22,986 B, 308) | paper.md §V.1, §V.5, §V.6; this entry | Obligation dispositions, runner/validator/Lean/Rust receipts, Glue recast, UAWD003 discrepancy, residuals. Dropped: per-seam line-number source-pointer tables and duplicated receipt prose (recoverable at the blob) |
  | `baol15_execution/host_replay_v4.py` (`b3b6db1fa7309be339f3a474eea6ae640452cd91`, 28,657 B, 792) | paper.md §V.2 (receipts), §V.3 (specification) | Re-run before retirement: exit `0`, `all_pass` (F1 320/48/0, F2 4/0, F3 16/0/max-3, spec-007 3/3, minifamily 10/10, Glue 4/4, mutations 18/18). Executable source retired — the paper carries a rebuild-sufficient specification, **not** executable parity |
  | `baol15_execution/spk001d1_validate.py` (`400b4323a4322e4a126d784bafe667fc6baf11de`, 12,981 B, 315) | paper.md §V.2, §V.3 | Re-run before retirement: exit `0`, 13/13 self-tests. Executable source retired on the same terms as the runner |
  | `baol15_execution/spk001d1_dispatch_packet.json` (`8fbc15d14b6de0411af821d59480251372e20a8c`, 18,330 B, 51) | paper.md §V.2, §V.3 | Packet structure, annex rules, and null model/budget/seed carried. Verbatim prompt texts not lost: extracted verbatim from `delusional_idea/001_delusion_idea_prompt_v001.md`, which stays in tree. Regeneration check: `--make-packet` reproduces the packet except the `AD06` annex hashes, which bind to CRLF (Windows working-tree) bytes of the `lean4/` files (LF blob SHA-256: `82d4232a…`, `880eecce…`) — line-ending artifact, not content drift |
  | `baol15_execution/lean/SpkUawdSnippet.lean` (`7dc50d270327505bfe3d8ac9e2f71853d5448e52`, 5,049 B, 84) | [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean) (85 lines) | Moved as canonical owner; byte-identical except header pointer to paper.md §V plus a relocation note. 31 declarations / 7 theorems; re-verified §V.4 |
  | `baol15_execution/lean/UAWD003.lean` (`b0416a0ef37693274d4f6845ee1ca435babb63b1`, 6,050 B, 212) | [lean4/UAWD003.lean](lean4/UAWD003.lean) (212 lines) | Moved byte-identical as canonical owner. 36 declarations / 19 theorems; re-verified §V.4 |

- **Verification (exact condensation tree, 2026-12-25):** all four
  `lean4/` files compile standalone `lean -DwarningAsError=true` exit
  `0`, zero warnings, under Lean 4.35.0 (`eb6cafb7…`) and 4.33.0
  (`d8b18978…`), and jointly co-elaborate in one environment on both
  toolchains; axiom footprints identical on both and reconciled to
  PR #1619 (snippet 5 zero-axiom + `no_upper_safe_eq` `[propext]`,
  audit covering exactly those 6 of 7 theorems — `twoNe` unaudited, as
  in #1619; `UAWD003` 13 zero-axiom + 6 `[propext]`, audit covering
  all 19 exactly once). Declaration census: no competing Lean owner
  repo-wide for any moved declaration, no importer of either moved
  file. Both Python runners re-run pre-deletion (receipts above).
  `cargo test` **not** re-run (Entries 003–004 receipts carried as
  recorded).
- **Reference rewiring:** live references to `baol15_execution/` in
  `paper.md`, `paper_claim_ledger.md`, and Entries 002–004 above were
  rewired to `lean4/` / paper.md §V or converted to plain historical
  mentions with this entry as the mapping; a repo-wide census found
  no references outside this folder. No markdown link to
  `baol15_execution/` remains in the tree; remaining name mentions
  are Entry 005 provenance notes (including the relocation note in
  `lean4/SpkUawdSnippet.lean`'s header).
