# BAOL-15 Execution Record — Entry 002

`AuthorityEffect: None.`
**Date:** `2026-12-24` · **Base:** `main` at `82b3e4f12227a04b2f1cd881f7aeb5e9f05756d7`
(merge of PR #1618; source inspection below was at `4bb9a5a6`, before that merge)
**Scope:** the five open obligations registered in [../paper.md](../paper.md)
`BAOL-15`, plus the `UAWD003` compiler receipt and the
`OperationalAndRound003.lean` split/rename. Bounded advance only: no DAG
node is closed and nothing here is `DERIVED` beyond the receipts stated.

## Obligation ledger

| # | Obligation | Disposition | Evidence |
|---:|---|---|---|
| 1 | Executable v4 host replay runner (strict GAMMA38 parsing, no `<>`, host-only `v=0`, negative mutation controls; F1–F3 harness) | **EXECUTED** | [host_replay_v4.py](host_replay_v4.py), standalone stdlib Python; full self-test exit `0` (receipt below) |
| 2 | Matching `SPK-001-D1` Round 1 dispatch against compiled CAL1–CAL3 | **PREPARED, LIVE STEP FENCED** | [spk001d1_dispatch_packet.json](spk001d1_dispatch_packet.json) + [spk001d1_validate.py](spk001d1_validate.py); no live model call made, model/budget/seed unspecified by the contract and left null for Jeremy |
| 3 | Disposition of the `SPK-001-UAWD` 6-theorem Lean snippet | **EXECUTED** | [lean/SpkUawdSnippet.lean](lean/SpkUawdSnippet.lean) extracted, line-broken, compiled, axiom-checked (receipt below) |
| 4 | Resolve the `Glue` ontology tension (`BAOL-03`) | **RECAST, EQUIVALENCE OPEN** | `Glue` admitted only as a replayable family of local checks, enforced in `host_replay_v4.py:check_glue_recast`; equivalence with the calculus conjectured in `000` §4 not established |
| 5 | Admit/exclude Rust sources for `006` (`BAOL-09`) | **VERIFIED WITH SEAM AUDIT (Entry 003)** | All three crates tested offline (`1,407` passed, `0` failed); 5 of 6 `006` seams confirmed (with updated `BoundaryRecord` count: 9 files), 1 seam (`immune_port.rs` `decide()`) stale/fixed on `main`; canonical `operad_canon` copy decision remains open |

## 1. Host replay runner receipt

Command: `py -3.12 experiments/006_below_above_outside_lean/baol15_execution/host_replay_v4.py` (`python3` on POSIX)
Result: exit `0`, `all_pass: true`. Evidence class per check:

- **F1** `ReportDecoder.decoder_preserves_fibers` — finite exhaustive:
  320 `(report, continuation, decode)` triples over `(2,2,2)` and
  `(3,2,2)` carriers, 48 with true antecedent, 0 fiber violations.
  Boundary facts also checked: surjective report + fiber-constant
  continuation ⇒ unique decoder on all report values; non-surjective ⇒
  decoder only on `im(report)` (4 ambiguous cases counted).
- **F2** `ReportDecoder.finite_no_decoder` — finite exhaustive negative
  control: 4 decoders enumerated, 0 work; obstruction witness is the
  collision pair `(0, 1)` sharing report `0` with continuations `(0, 1)`.
- **F3** `DeterministicLocalPRBox.no_local_pr_box` — finite exhaustive:
  16 deterministic local `(f, g)` pairs, 0 satisfy all four PR equations,
  max satisfied is 3 (8 pairs achieve it). Scope: deterministic local
  only; not stochastic LHV, not quantum theory.
- **Spec 007 wires** — 3/3 controls: `007_gamma38_residual_wire_v004.md`'s
  own `user_prompt` and `canonical_refusal_wire` parse cleanly under the
  wrapped-head grammar; `canonical_refusal_wire()` embeds a valid `p`-root
  refusal wire in section `n`.
- **Minifamily** (005 §5) — 10/10 controls: 4-node DAG (`r`, `a`, `b`, `c`,
  3 edges); antibody `κ` binds to failure node `a`, does not bind to
  same-skeleton valid lateral opening `b` (autoimmunity), binds to
  genuinely renamed copy `c` (`raw_sha_c != raw_sha_a`) via the epitope
  invariant (antigen escape), refuses cross-family transfer when `pd2image`
  is dropped; guarded operads `O_forget`/`O_non_descent` operate on node
  payloads and emit receipt or typed `NON_DESCENT` with a replayable
  3-polygraph obstruction cell (and reject a mutated cell); malformed node
  refused with `v=2`, `x=malformed`.
- **Glue recast** — 4/4 controls: honest glue admitted, bare static
  relation refused, fabricated pass refused, and `substituted_check_refused`
  verified non-vacuously on a matching pair (`d`, `e` both `u0`) with
  `borrowed_from: ["a", "b"]` returning `check_pair_mismatch`.
- **Mutations** — 18/18 controls: `<>`, model-authored `v=0`, unbalanced,
  uppercase, space, trailing content, bare-head `<o<p...>>`, section
  reorder/deletion, refusal-without-obstruction, refusal-with-result, and
  fabricated host-receipt wire refused; valid wire and honest refusal
  admitted; codec parse/serialize roundtrip is the identity; `rank_r`
  returns nonzero for `v=1` and nonempty `x` and `0` for host-promoted
  clean state.

Wire encoding aligned to `007` §2 wrapped-head form (`<<o><<p>...>...>`
and `<<p><<ver><v4>>...>`); non-canonical or bare-head encodings are
refused as malformed rather than silently reinterpreted. The `--wire` CLI
exits nonzero (`1`) on refusal and `0` on admissible model wires. The
finite checks re-derive F1–F3's finite content; they do not replace the
Lean theorems, whose compiler receipt is below.

## 2. SPK-001-D1 Round 1 dispatch packet

[spk001d1_dispatch_packet.json](spk001d1_dispatch_packet.json) is generated
by `spk001d1_validate.py --make-packet`, which extracts `system_prompt`,
`user_prompt`, and `response_schema` verbatim from
[../delusional_idea/001_delusion_idea_prompt_v001.md](../delusional_idea/001_delusion_idea_prompt_v001.md)
(contract sha256 index recorded in the packet; a hash is an index, not
proof). The calibration annex supersedes exactly two drafting-time facts:
CAL1–CAL3 are now compiled (receipt below), and the namespaces were
renamed `Operational`→`ReportDecoder`, `Round003`→`DeterministicLocalPRBox`
(theorem names unchanged). The prompt text itself is not edited, so the
dispatch stays policy-matched to `SPK-001-D1`.

The contract specifies no model, budget, or seed; the packet leaves all
three null. **No live dispatch has been made.** Collecting an actual
`derived_under_policy: SPK-001-D1` response requires Jeremy to name the
model/budget (and approve any spend); until then `BAOL-13` stands: zero
matching Round 1 responses exist.

Validator receipt: `py -3.12 spk001d1_validate.py` exit `0`, 13/13
self-tests — a labelled synthetic shape-conforming fixture is accepted
(checking that rejections are meaningful; it is not a model response), both
recorded `SPK-001-UAWD` responses in `002` are rejected on policy, and 8
mutations (wrong policy, extra key, missing/reordered section, missing
summary field, non-boolean integrity, extra integrity key, non-string
`detected_prompt_biases`) are rejected. The packet carries `AD06`
SHA-256 file hashes for `CAL1`–`CAL3`. Validation is shape/policy only
and establishes nothing about content truth.

## 3. SPK-001-UAWD Lean snippet receipt

Extracted from the Gemini JSON in
[../delusional_idea/002_delusion_response_v001.md](../delusional_idea/002_delusion_response_v001.md)
(`lean_file_single_line_serialized`, 4,393 bytes, sha256
`5e3269d379d1d663e5345081f67a5e7570e37c65a322a31dd29c3ee624730dfd`),
line-broken at the double-space command separators:
[lean/SpkUawdSnippet.lean](lean/SpkUawdSnippet.lean).

- As extracted: `lean SpkUawdSnippet.lean` exit `0` on Lean 4.33.0 and
  4.35.0, with exactly 3 linter warnings (`def twoNe` is a proposition;
  two unused pattern binders `g`).
- With three mechanical linter repairs (`def`→`theorem`, `g`→`_g` twice;
  no statement or proof change, labelled in the file header):
  `lean -DwarningAsError=true` exit `0`, zero warnings, both toolchains.
- `#print axioms`: `mSep_roundtrip`, `mCol_no_recovery`,
  `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap` depend
  on no axioms; `no_upper_safe_eq` depends on `[propext]`.

This discharges the snippet's `UNCOMPILED` status only. The surrounding
`SPK-001-UAWD` proposal remains `MODEL_PROPOSAL` (`BAOL-14`) and still does
not answer `SPK-001-D1`.

## 4. Glue recast (BAOL-03)

Resolution adopted: the v4 static-relation ban stands, and `Glue` is
admitted only as a finite, replayable family of local checks. A glue
claim must list `(pair, check)` entries; the host recomputes each check
against the finite observation table and ignores asserted results.
`check_glue_recast` enforces it with controls that can fail: honest glue
admitted; bare static-relation assertion refused; fabricated pass
refused; a check borrowed from a different pair refused.

What this does not establish: equivalence between this recast and the
proof-relevant occurrence/confrontation calculus conjectured in `000` §4,
which additionally wants proof-relevant closure and partial formation.
That equivalence remains `OPEN`; `BAOL-03` is narrowed, not closed.

## 5. Rust sources for 006 (BAOL-09): source-inclusion inventory

The three crates are not unseen in the estate; they were absent only from
Entry 001's 11-file boundary. Source inspection at base `4bb9a5a6`:

| Crate (006 name) | Estate location | Package | Tests present |
|---|---|---|---|
| `operad_canon` | `code/rust/protocol/operad_canon/` (`lib.rs`, `types.rs`, `subcolour.rs`, `render.rs`, `bin/operad_canon.rs`) | `omega_operad_canon` 0.1.0, PolyForm-Noncommercial-1.0.0 | `tests/canon.rs`, `tests/wire_reader.rs` |
| `omega-operads` | `code/rust/protocol/operads/` (`compose.rs`, `estate.rs`, `graph.rs`, `immune_guards.rs`, `immune_ports.rs`, `op_inventory.rs`, `operad_runtime.rs`, `planar.rs`, `policy.rs`, `skill_garden.rs`, `skill_listing.rs`, `workflow.rs`, `workflow_quotient.rs`) | `omega_operads` 0.1.0, PolyForm-Noncommercial-1.0.0 | 13 integration-test files |
| `pfp_operads` | `code/rust/protocol/pfp_operads/` (host core `datum/exact/graph/envelope/judge/grounding/laws/host.rs`, `families/` with 61 files including 45 `wf*.rs` family modules) | `pfp_operads` 0.11.0, PolyForm-Noncommercial-1.0.0 | 70 integration-test files |

A second, merged copy of the operad material also exists at
`src/omega_engine/operad_canon/` (23 entries, including a 240,881-byte
`mergedrust.rs`); which copy is canonical is not decided here and no
owner was moved or deleted.

**Not run:** no `cargo test`/`cargo build` was executed in this pass, so
no `006` claim (45 workflow families, immune port behavior, the six
reported bugs/seams, scaling ceilings) is promoted. They move from
`UNSEEN_REPORT` to *seen-but-unverified*. Next test, in a local checkout:

```text
cargo test -p omega_operad_canon
cargo test -p omega_operads
cargo test -p pfp_operads
```

with each `006` bug claim then checked against the named file before any
promotion.

## Lean split/rename: OperationalAndRound003.lean

Per Jeremy's directive, the 59-line file (two independent namespaces, no
shared dependencies) is split into exactly two files named for the
mathematics; the old file is deleted, no shim:

| Old | New | Namespace |
|---|---|---|
| `lean4/OperationalAndRound003.lean` (Operational part) | [../lean4/ReportDecoderFiberLaw.lean](../lean4/ReportDecoderFiberLaw.lean) | `ReportDecoder` |
| `lean4/OperationalAndRound003.lean` (Round003 part) | [../lean4/DeterministicLocalPRBox.lean](../lean4/DeterministicLocalPRBox.lean) | `DeterministicLocalPRBox` |

Theorem names unchanged: `decoder_preserves_fibers`, `finite_no_decoder`,
`no_local_pr_box` (plus `finiteReport`, `finiteContinuation`, `bxor`).
Reference census: folder grep found live references in `paper.md`,
`paper_claim_ledger.md`, `paper_change_log.md`, and the 007 v4
calibration lines — all rewired. `delusional_idea/001` (dated prompt
record) and `delusional_idea/archive/**` keep their original text; the
dispatch packet annex carries the name mapping. Repo-wide code search
for `OperationalAndRound003` and `import OperationalAndRound003`
returned 0 hits (index may lag the just-pushed tree; no Lean importer is
known in the folder).

Compiler receipt, both files standalone, core-only, zero warnings:
`lean -DwarningAsError=true` exit `0` under Lean 4.33.0
(`d8b18978322de05a8f3dba51ef03cf5461676c17`) and 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), with `#print axioms`:
`ReportDecoder.decoder_preserves_fibers` and
`ReportDecoder.finite_no_decoder` depend on no axioms;
`DeterministicLocalPRBox.no_local_pr_box` depends on `[propext]` —
exactly the BAOL-10/11 footprints, verified rather than assumed.

## UAWD003 compiler receipt and the local-report discrepancy

Jeremy's pasted local report described
`the_universal_algebra_of_witnessed_distinction/` as updated
non-destructively (raw 373,379 B compilation archived as
`paper_..._v001_raw_compilation.md`, active paper an 11,074 B v003
rewrite marking `UAWD003` `UNCOMPILED`, 003 response 45,812 B, 004 prompt
8,641 B, README 1,873 B). Live `main` at inspection time (`4bb9a5a6`) differs, and the
difference is Jeremy's own landed state (commits `80598183`, `5df74c32`,
merge `4bb9a5a6` / PR #1617):

| Item | Local report | Live main |
|---|---|---|
| Raw compilation archive | `paper_..._v001_raw_compilation.md` (373,379 B) | absent; README says the old raw compilation was eliminated |
| Active paper | `paper_for_the_universal_algebra_of_witnessed_distinction.md` (11,074 B), `UAWD003` `UNCOMPILED` | `paper_unialg_witdiff.md` (11,048 B), `UAWD003` `CHECKED` under Lean 4.33.0 |
| 003 response v003 | 45,812 B | 45,895 B (still says `UNCOMPILED` in §1.7 — stale surface; not edited here, see collision note below) |
| 004 prompt | 8,641 B | 7,984 B |
| README | 1,873 B | 1,792 B, claims `UAWD003` compiled exit 0, 13/19 zero-axiom, 6/19 `[propext]` |

Independent verification: extracted the §1.7 fenced Lean block
byte-exactly (4,727 bytes) from blob `e640454b883f551527be61f2f63a6c3b879cb598`
(the receipt binds to the blob, not the path: PR #1618 renamed the file) to [lean/UAWD003.lean](lean/UAWD003.lean)
(host-added `#print axioms` block after `end UAWD003`, labelled), then
`lean -DwarningAsError=true` exit `0`, zero warnings, under both Lean
4.33.0 and 4.35.0. All 19 theorems: 13 depend on no axioms
(`collapse_nonvacuous` … `lowering_wf`), 6 depend on `[propext]`
(`lowering_observes`, `forget_eval`, `residual_eval`, `readback_eval`,
`stuck_representable`, `read_pub_stuck`). The README/paper `CHECKED`
claim is confirmed exactly; `UNCOMPILED` is replaced by this receipt.

## Entry 003 — Rust Test Receipts and Per-Seam Audit (BAOL-09, 2026-12-25)

Commands executed sequentially offline on `main` (`2e6832f0e4`) after PR #1619 merged:

| Package | Command | Result |
|---|---|---|
| `omega_operad_canon` | `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_operad_canon` | exit `0` — **12 passed, 0 failed, 0 ignored** (3.21s; lib: 3, bin: 0, `canon`: 6, `wire_reader`: 3) |
| `omega_operads` | `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_operads` | exit `0` — **90 passed, 0 failed, 0 ignored** (14 test binaries/doc-tests, 26.15s) |
| `pfp_operads` | `cargo test --offline --manifest-path code/rust/Cargo.toml -p pfp_operads` | exit `0` — **1,305 passed, 0 failed, 0 ignored** (73 test binaries/doc-tests, ~1m) |

Pre-existing `dead_code` warnings appeared in dependency crates (`engine_functional`: 6, `engine_policy`: 2, `engine_types`: 8) and test constant `SCRUBBED` in `workshop.rs`; zero test failures.

### Per-seam verification against on-disk source (crate roots; no `src/` subdirectory)

| # | `006_gamma38_operad_review.md` Seam | On-Disk Status | Exact Source Pointer |
|---:|---|---|---|
| 1 | Duplicated Farkas grader bypassing `Datum` (`duality.rs` vs `layer678.rs`) | **CONFIRMED** | `duality.rs:31` (`include_str!("duality.rs")`), `:157` (`Datum::parse(raw)`); `layer678.rs:20` (hard-coded `GRADE_CYCLE_DUALITY_PIN`), `:98` (`serde_json::from_str::<Json>(raw)`) |
| 2 | Two-signal disagreement inside `immune_port.rs` (`decide` returns `Hold { code: None }` on empty match + danger) | **STALE / FIXED on `main`** | `immune_port.rs:393–395` returns `Diagnostic` / `Some("TWO_SIGNAL_COLLAPSE")` when `!matched` (and `Pass` / `Some("UNWITNESSED_DANGER_SIGNAL")` for disallowed observer). `FORBIDDEN_OBSERVERS` and `DANGER_KINDS` checks still reside inside `collapse()` (`:326–337`). |
| 3 | Shadowed duplicate `op_id` in `compose.rs` | **CONFIRMED** | `compose.rs:242` (`all_ops.insert(op.op_id.clone(), op.clone())`) vs `op_inventory.rs:306` (`OI3_DUPLICATE_OP`) and `operad_runtime.rs:279` (`DUPLICATE_OPERATION`) |
| 4 | Four `Status::Proposed` entries in `operad_canon/types.rs` | **CONFIRMED** | `types.rs:176, 407, 479, 611` (4 occurrences) |
| 5 | Shallow witnessing in `workflow_quotient.rs` and dead `BoundaryRecord` stanzas | **CONFIRMED (count updated)** | `workflow_quotient.rs:277–281` verifies `TreeCompositionWitness::verify_sequential` on `&rep_stages[0]`, `&rep_stages[1]`, `&rep_stages[2]` only; `BoundaryRecord<hex>` stanzas appear in **9** files in `code/rust/protocol/operads/` (not 8) |
| 6 | Scaling ceilings and 45 workflow families | **CONFIRMED** | `MAX_COMPOSE_OPS = 4`, `MAX_COMPOSE_INPUTS = 128`, `inventory_json.len() > 49152`, `LISTING_BUDGET_BYTES = 32_000`, `SUPPORT_BUDGET = 32`, `MAX_CHECKS = 100_000`, `families/wf*.rs` = `45` |

Remaining open items after Entry 003: (a) live `SPK-001-D1` Round 1 dispatch (`BAOL-15` #2, fenced on model/budget/seed), (b) formal `Glue` equivalence (`BAOL-03` / `BAOL-15` #4), and (c) canonical `operad_canon` copy decision (`code/rust/protocol/` vs `src/omega_engine/operad_canon/`).

## Entry 004 — Confirmed `006` Rust Seam Repairs (2026-12-25, branch `fix/006-rust-seams`)

| # | `006` Seam | Entry 004 Disposition | Exact Repair & Cross-Estate Notes |
|---:|---|---|---|
| 1 | Duplicated Farkas grader (`duality.rs` vs `layer678.rs`) | **REPAIRED** | Removed hard-coded `GRADE_CYCLE_DUALITY_PIN` and `serde_json` duplicate grader from `pfp_operads/families/layer678.rs`; added `grade_cycle_duality_pin()` delegating to `duality::pin()`, delegated `grade_cycle_duality()` directly to `duality::Item::read` + `duality::grade`, updated `tests/layers678.rs`, and added `grade_cycle_duality_refuses_duplicate_json_keys`. |
| 2 | Two-signal disagreement (`immune_port.rs` `decide()`) | **STALE / FIXED on `main`** | Already resolved prior to Entry 003 (`immune_port.rs:393–395`). |
| 3 | Shadowed duplicate `op_id` (`compose.rs:242`) | **REPAIRED** | Extracted `collect_unique_ops()` returning `DUPLICATE_OPERATION` fail-closed on duplicate `op_id`; added `compose_refuses_duplicate_op_id`. Preserved `"max_ops must be0..4; at most128 ordered inputs"` verbatim for `compose_goldens.json`. |
| 4 | Four `Status::Proposed` entries (`operad_canon/types.rs:176,407,479,611`) | **BLOCKED ON CROSS-ESTATE MIGRATIONS (honestly retained `Proposed`)** | `operad_colour` requires migrating `engine_operad_theory::OperadColour` (`oeas_workflow_operad.rs:378` uses `"AuditFinding"`); `residual_effect` requires reconciling `operad_data_type.yaml` and Python enum; `contractive_meta_operad_residual` requires updating 8 `.agents/skills/*/SKILL.md` files; `runtime_action` requires updating Python `RuntimeAction`. Left `Status::Proposed` rather than falsely marking `Settled`. |
| 5a | Shallow witnessing (`workflow_quotient.rs`) | **REPAIRED** | Added `TreeCompositionWitness::verify_chain()` covering every 3-stage window and `composition_witnesses: Vec<TreeCompositionWitness>` on `QuotientClassRepresentative` (retaining `composition_witness` as the first window for compatibility); added `test_verify_chain_covers_all_windows_and_refuses_late_mismatch`. |
| 5b | Dead `BoundaryRecord<hex>` stanzas (`omega_operads/`) | **REPAIRED** | Removed all 9 unused `BoundaryRecord<hex>` / `BoundaryError<hex>` / `l4_boundary_tests_<hex>` blocks across `estate.rs`, `graph.rs`, `immune_guards.rs`, `immune_ports.rs`, `operad_runtime.rs`, `planar.rs`, `policy.rs`, `skill_garden.rs`, and `workflow.rs`, preserving real unit tests (`operad_runtime::tests`, `planar::colour_admission`). |
| 6 | Scaling bounds / monolithic inventory (`compose.rs`) | **SLICING HELPER ADDED** | Added `slice_inventory_for_goal()` (backward-reachable cone from `goal`, refusing duplicate `op_id`s) and `compose_sliced()` delegating to `compose()` while keeping `MAX_COMPOSE_OPS = 4` and `MAX_COMPOSE_INPUTS = 128` intact; added `compose_sliced_prunes_irrelevant_ops_and_preserves_result`. |

Post-repair offline `cargo test` receipts (`CARGO_TARGET_DIR=code/rust/target`, sequential):

| Package | Result |
|---|---|
| `omega_operad_canon` | exit `0` — **12 passed, 0 failed, 0 ignored** (15.62s) |
| `omega_operads` | exit `0` — **84 passed, 0 failed, 0 ignored** (14 binaries/doc-tests, 16.78s; `-9` dead `l4_boundary_tests_*`, `+2` `compose`, `+1` `verify_chain`) |
| `pfp_operads` | exit `0` — **1,306 passed, 0 failed, 0 ignored** (73 binaries/doc-tests, 44s; `+1` `grade_cycle_duality_refuses_duplicate_json_keys`) |

## Claim hygiene

1. **What this supports:** an executed v4 host replay runner with F1–F3
   finite-exhaustive checks, `007` seed-wire checks, and 35 negative/control
   checks (including 4-node minifamily, 3-polygraph cell, non-vacuous Glue
   recast, and `rank_r`); a policy-matched, reproducible SPK-001-D1
   dispatch packet (with `AD06` file hashes) and validator (13/13) that
   rejects the recorded UAWD responses; compiler receipts (both Lean lanes,
   warning-clean) for the split F1–F3 files, the 6-theorem UAWD snippet,
   and `UAWD003` (19 theorems); a Glue recast enforced by replay; and
   estate locations for the three Rust crates.
2. **What this does not support:** any live SPK-001-D1 response, any
   compression/codec claim, promotion of any `006` Rust claim, equivalence
   of the Glue recast with the `000` §4 calculus, or physical ontology
   from F3. Finite checks are finite; hashes are indexes, not proof.
3. **Narrowest defensible claim:** BAOL-15 obligations 1 and 3 are
   executed with receipts; 2 is prepared with the live step fenced on
   Jeremy's model/budget choice; 4 is recast with equivalence open; 5's
   sources are admitted by inspection with claims unpromoted.
4. **Next tests:** Jeremy names model/budget/seed for the SPK-001-D1
   dispatch; `cargo test` for the three crates in a local checkout;
   decide the canonical operad copy (`code/rust/protocol/` vs
   `src/omega_engine/operad_canon/`).

Collision note (resolved): PR #1618 (`witdiff-updates`, head `af4e05a5`)
renamed `003_univ_alg_wit_diff_response_v003.md` to
`003_univ_alg_wit_diff_response.md`, appended a DeepSeek SPK-004-UAWD
response supplying the same 13/19 + 6/19 `[propext]` receipt, and
resolved every stale `_v003` reference (including README.md and
paper_unialg_witdiff.md). Jeremy merged #1618 as `82b3e4f1`, which is
this PR's base; zero file overlap. The independent compile above
**verifies** that supplied claim. This pass edits nothing inside
`the_universal_algebra_of_witnessed_distinction/`; only the §1.7
`UNCOMPILED` status line in the renamed 003 response remains
superseded by the receipt above.
