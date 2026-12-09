# Rust crate ownership ruling

Status: PROPOSED
Decision: D-wo_005-1
AuthorityEffect: None

Sprint: wo_005. Jeremy has not ruled. Nothing in the repository reads this file. Filling a ruling line is the decision; the change that acts on it updates this status and `tests/test_rust_ownership_ruling.py` together.

The counts below were recomputed for this file. They are file and newline counts, not behaviour. Behavioural parity stays open. Where a cell differs from the sprint plan's table (PFP `a60398b76`, anomalon `10089f17d`), the plan's figure is in Measurement. That anomalon object is not in the clone used here.

Codex review `e973e3db` (`e973e3dbed57bf6bba6b79214c60f6e7023bba82`), file `dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md`. Line 157: keep mathematical ownership in Codex, protocol ownership in PFP, the LGGR reference in place pending approved slices, and runtime ownership in Anomalon. Line 568: keep PFP's protocol estate as the proposed home for PCIV, operad and EIS semantics; export only versioned validators and bindings; keep deployed Anomalon and TFQ receipt domains source-bound; require negative controls before replacing a deployed copy. Lines 562-566 record the EIS `audit_note` control, the PCIV legacy `Repaired` control, and ten omitted dispatcher arms. Lines 57, 389, and 584 report 1,349 changed bodies in 516 module-file pairs at the review pins (PFP `0e47e7fe`, anomalon `063b897e`). Those figures are cited history, not this table.

Receipts, at that Codex revision, under `dag/derivations/architecture_review/2026-11-13/`: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

| # | anomalon crate | PFP crate | common / anomalon / PFP files | LOC anomalon / PFP | identical files | Codex line | Recommended |
| - | -------------- | --------- | ----------------------------- | ------------------ | --------------- | ---------- | ----------- |
| 1 | `omega_symbol_game_runtime` | `pfp_runtime` | 44 / 71 / 44 | 32495 / 21631 | 1 | 157 | (b); anomalon is ahead on typed answers |
| 2 | `omega_symbol_game` | `pfp` | 81 / 128 / 88 | 60029 / 47506 | 0 | 157 | (b) |
| 3 | `omega_woland` | `core_adversary` | 95 / 118 / 96 | 60660 / 44685 | 0 | 157 | (b); anomalon already uses CHECK_PASSED |
| 4 | `omega_epistemic_immune_system` | `core_epistemic_immune_system` | 18 / 23 / 18 | 10493 / 7428 | 0 | 568 | (c) toward (a), after the audit_note control (lines 562-566) |
| 5 | `omega_prompt_civilization` | `core_prompt_civilization` | 31 / 32 / 31 | 14288 / 12622 | 1 | 568 | (c) toward (a), after the legacy Repaired control |
| 6 | `omega_operads` | `core_operads` | 10 / 14 / 10 | 5373 / 3997 | 0 | 568 | (c) toward (a) |
| 7 | `omega_operad_canon` | `core_operad_canon` | 5 / 5 / 5 | 1229 / 1304 | 2 | 568 | (c) toward (a) |
| 8 | `pfp_operads` | `pfp_operads` | 71 / 80 / 71 | 19545 / 17299 | 67 | 568 | (c) toward (a) |
| 9 | `pfp_immune` | `pfp_immune` | 1 / 2 / 1 | 619 / 593 | 0 | 568 | (c) |

Options, the same three on every row: (a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's. (b) anomalon stays authoritative; PFP re-syncs from anomalon. (c) both copies stay, joined by versioned validators and adapters with negative controls. Recommended means the Codex split applied to this row. It is not a ruling.

### omega_symbol_game_runtime / pfp_runtime

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 157 recommends runtime ownership in Anomalon. This row follows that: (b). anomalon is ahead on typed answers. Changed-line count for `src/pfp_task_turn.rs`, normalization in Measurement: 286. The anomalon file is the longer one. This packet did not re-run the typed-answer checks.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

27 `.rs` paths are only on the anomalon side, including `answer.rs`, `turn.rs`, `catalog.rs`, `pfp_gate/`, `paper_rules/`, and `aggregate_rules/`. The PFP `src` tree has no path that the anomalon tree lacks. Identical files: 1.

Jeremy's ruling: ____

### omega_symbol_game / pfp

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 157 recommends runtime ownership in Anomalon. Recommended: (b). No pair-specific behaviour control was re-run. Common means the relative path matches. Several non-common paths are one module under a renamed file (`woland_host.rs` beside `adversary_host.rs`, and the same pattern for the checker, custody, scoring, support, and live modules). File counts are not behaviour.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Jeremy's ruling: ____

### omega_woland / core_adversary

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 157 recommends runtime ownership in Anomalon. Recommended: (b). anomalon already uses `CHECK_PASSED` for the Act VII status that means the checker accepted, bound by digest. PFP has not made that rename. Changed-line counts, same normalization: `src/council.rs` 108, `src/authorization.rs` 258, `src/gateway.rs` 4, `src/pfp_gateway.rs` 2. These are this packet's counts, not the Codex review's body census.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

23 anomalon `.rs` paths have no same-relative-path copy: `abstention_receipt.rs`, `bin/woland_check_gate.rs`, `bin/woland_dialectic.rs`, `bin/woland_gluing_check.rs`, `bout_claim_terms_gate.rs`, `check_output_gate.rs`, `claim_terms.rs`, `descent_gate.rs`, `gluing_wal.rs`, `model_json.rs`, `native_gate_summary.rs`, `observation_identity.rs`, `oears_job.rs`, `providers/direct.rs`, `research_policy.rs`, `residual_licensing.rs`, `scene_plan.rs`, `supplied_time.rs`, `teamwork/finding.rs`, `teamwork/gluing_checkpoint.rs`, `teamwork/mod.rs`, `teamwork/mt19937.rs`, `teamwork/yardstick.rs`. The PFP-only path is `bin/adversary_dialectic.rs`, the renamed dialectic bin. `providers/direct.rs` is anomalon-only.

Jeremy's ruling: ____

### omega_epistemic_immune_system / core_epistemic_immune_system

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568 recommends PFP as the proposed home for EIS semantics, with versioned exports and negative controls before any deployed copy is replaced. Recommended: (c) toward (a), after the `audit_note` control (lines 562-566). At the review pins, an undeclared `audit_note` field drew `BAD_PAYLOAD` on the anomalon side, and the PFP decoder accepted that same request as its clean control. This sprint did not re-run that control.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Five anomalon-only paths: `authorization_envelope.rs`, `bin/sign_capability_registry.rs`, `capability_registry.rs`, `host_health.rs`, `pfp_turn_loop.rs`. The PFP `src` tree adds no relative path. Identical files: 0.

Jeremy's ruling: ____

### omega_prompt_civilization / core_prompt_civilization

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568 recommends PFP as the proposed home for PCIV semantics, on the same terms as the previous row. Recommended: (c) toward (a), after the legacy `Repaired` control (lines 562-566). At the review pins, anomalon refused that record with `FAMILY_REPAIRED_UNEVIDENCED` and PFP accepted it; one digest-shaped evidence link flipped both outcomes. The same lines say the pinned PFP dispatcher omits ten anomalon match arms. This sprint did not re-run those controls.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

One anomalon-only path: `prompt_family_v2.rs` (86 newline bytes). Identical files: 1.

Jeremy's ruling: ____

### omega_operads / core_operads

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568 recommends PFP as the proposed home for operad semantics, exporting versioned validators and bindings, with negative controls before a deployed copy is replaced. Recommended: (c) toward (a). No further pair-specific behaviour control is cited. The file counts match the sprint plan's table.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Jeremy's ruling: ____

### omega_operad_canon / core_operad_canon

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568, same recommendation as the operad row. Recommended: (c) toward (a). Identical files: 2. The file counts match the sprint plan's table. No further pair-specific behaviour control is cited.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Jeremy's ruling: ____

### pfp_operads / pfp_operads

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568, same recommendation. Recommended: (c) toward (a). Nine anomalon-only paths sit under `families/` (`layer4.rs`, `layer5.rs`, `layer678.rs`, `wf15.rs`, `wf22.rs`, `wf28.rs`, `wf34.rs`, `wf37.rs`, `wf49.rs`). The PFP `src` `.rs` set is a subset of the anomalon relative paths. 67 of 71 shared paths are byte-identical. Both sides moved since the plan's table; see Measurement.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Jeremy's ruling: ____

### pfp_immune / pfp_immune

(a) PFP becomes authoritative; anomalon deletes its copy and consumes PFP's.
(b) anomalon stays authoritative; PFP re-syncs from anomalon.
(c) both copies stay, joined by versioned validators and adapters with negative controls.

Codex line 568 covers EIS semantics. Recommended for this row is (c), not yet (c) toward (a): one shared `.rs` path, not byte-identical, and anomalon also has `src/lib.rs` (110 newline bytes). Negative controls from line 568 still apply before either copy replaces the other. Counts moved since the plan's table; see Measurement.

Receipts: `evidence/pfp_native_body_drift/receipt.json`, `evidence/remaining_rust_body_drift/receipt.json`, `evidence/renamed_rust_body_index/receipt.json`.

Jeremy's ruling: ____

### What this packet does not decide

No crate is moved, deleted, or re-synced. No `Cargo.toml` member list and no workflow file changes because of this ruling.

Rows 2 and 3 affect the bench thread. That thread consumes anomalon's `omega_woland::pfp_gateway::PfpSeatExecutor` and the anomalon-only `providers/direct.rs`. This packet asks for no bench change. Which of those types later live in PFP is the ruling on those two rows.

The Act VII rename, and the repin of the three golden fixtures, wait on this decision and on D-wo_005-2. They are not done here. Hosted CI for the duplicated crates waits on D-wo_005-3.

### Measurement

Recomputed 2026-11-23 from the trees, not from the plan's table.

- PFP working tree, clean, `git rev-parse HEAD`: `7f3eb7d14e7a02b032844f34680acd3e8ba2655a`.
- anomalon `git rev-parse origin/main`: `604da6b341c7da306bd731d1252e91b2a5162a4b`. Read with `git ls-tree` and `git cat-file`. The sprint branch that holds the plan was not the tree measured.
- Codex review: `e973e3db`.

Method. For each pair, list `.rs` files under that crate's `src/` directory, recursively. Common means the same relative path, with `/` separators. Anomalon and PFP file counts are totals, not the exclusive counts. LOC is the number of newline bytes (`\n`), not nonblank lines. Identical means the file bytes are equal. There is no rename normalization and no line-ending normalization in the identical count. A renamed module therefore counts as one anomalon-only path and one PFP-only path.

Commands, in substance: `git ls-tree -r 604da6b341c7da306bd731d1252e91b2a5162a4b -- omega_engine/crates_rs/<anomalon-crate>/src` for the anomalon side, and a recursive read of `code/rust/<pfp-crate>/src` for the PFP side. Keep paths ending in `.rs`.

Plan table versus this measurement. Files are common / anomalon / PFP. LOC is anomalon / PFP. The plan's anomalon revision `10089f17d` is not in this clone, so the delta is against the published plan table.

| Row | Plan files | Measured files | Plan LOC | Measured LOC | Plan identical | Measured identical |
| --- | ---------- | -------------- | -------- | ------------ | -------------- | ------------------ |
| 1 | 44 / 71 / 44 | 44 / 71 / 44 | 32495 / 21631 | 32495 / 21631 | 1 | 1 |
| 2 | 81 / 128 / 88 | 81 / 128 / 88 | 59799 / 47506 | 60029 / 47506 | 0 | 0 |
| 3 | 95 / 110 / 96 | 95 / 118 / 96 | 53033 / 44685 | 60660 / 44685 | 0 | 0 |
| 4 | 18 / 23 / 18 | 18 / 23 / 18 | 10394 / 7428 | 10493 / 7428 | 0 | 0 |
| 5 | 31 / 31 / 31 | 31 / 32 / 31 | 14201 / 12622 | 14288 / 12622 | 1 | 1 |
| 6 | 10 / 14 / 10 | 10 / 14 / 10 | 5373 / 3997 | 5373 / 3997 | 0 | 0 |
| 7 | 5 / 5 / 5 | 5 / 5 / 5 | 1229 / 1304 | 1229 / 1304 | 2 | 2 |
| 8 | 61 / 72 / 65 | 71 / 80 / 71 | 16669 / 15393 | 19545 / 17299 | 42 | 67 |
| 9 | 1 / 1 / 1 | 1 / 2 / 1 | 514 / 514 | 619 / 593 | 0 | 0 |

Rows 1, 6, and 7 match the plan. Rows 2, 3, 4, and 5 match on the PFP file counts and PFP LOC; the anomalon side grew (row 5 by `prompt_family_v2.rs`). Rows 8 and 9 moved on both sides.

Changed-line counts for `src/council.rs`, `src/authorization.rs`, and `src/pfp_task_turn.rs` are this repository's measurement. They are not the Codex review's 1,349 / 516 figures, and they are not discovery D4 (104, 189, 284) or the earlier digest (114, 195, 286). The normalization decides the number.

Normalization used here. Read both files as UTF-8 and split into lines. Drop a line whose stripped text starts with `// Origin:`. Then replace, on both sides, in this order, each anomalon crate name from the table with the PFP crate name on that same row, longest name first. After those row replacements, replace the remaining omega_ prefix with core_, Woland with Adversary, and woland with adversary. Count `+` and `-` lines from `difflib.unified_diff`, excluding the `+++` and `---` headers. A replaced line counts twice, once removed and once added.

| File | Changed lines |
| ---- | ------------- |
| `src/council.rs` | 108 |
| `src/authorization.rs` | 258 |
| `src/pfp_task_turn.rs` | 286 |
| `src/gateway.rs` | 4 |
| `src/pfp_gateway.rs` | 2 |

`src/gateway.rs` and `src/pfp_gateway.rs` are the same measurement, included so the normalization can be checked against a small diff. They are not a Codex figure.
