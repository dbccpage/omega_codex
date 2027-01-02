# PR #2017 — Review Findings Disposition at Head `e1b7fa44`

**AuthorityEffect:** None. **Verification date:** 2027-01-01 (third repair-sprint dispatch).
**Review head:** `307643ad` (validator: 350 lines). **Current head:** `e1b7fa44`
(Jeremy's merge `374bf0a0` + "pr updates" `e1b7fa44`, which rewrote the validator
to 964 lines and added `006_prerequisite_resolution.json`).

Every §3 finding of the CHANGES REQUIRED review was first confirmed **live at
`307643ad`** (line evidence in the left column) and then re-checked against
`e1b7fa44`. Dispositions:

| Finding | At `307643ad` (review head) | At `e1b7fa44` | Evidence at `e1b7fa44` |
|---|---|---|---|
| R01 self-dependency admitted | LIVE — `seen_ids[sid] = idx` at old line 121, before dep check | **ALREADY FIXED** | `validate_and_render_next_50.py:697` — deps validated before registration, explicit self-dep error, plus DFS cycle finder `_find_cycles` |
| R02 prefix-regex claim admission | LIVE — `atlas_claim_re` old lines 97/136 | **ALREADY FIXED** | `validate_prerequisite_resolution` (line 421): "no prefix regex"; every prerequisite resolves via `006_prerequisite_resolution.json` (158 entries: 99 local_claim_ledger, 57 atlas_verified, 2 unresolved_obligation) or is an error |
| R03 self-referential seat registry | LIVE — `canonical_seats` read from the document itself, old line 101 | **ALREADY FIXED, one residual defect** | `validate_authoritative_woland_registry` (line 273) checks seats against `omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml`; pinned git blob `2c62fe9a…` and revision verified equal to the registry's actual blob at HEAD. Residual: pinned `canonical_roster_sha256` is the CRLF-checkout hash — see Residual Defect A |
| R04 incomplete schema | LIVE — ad hoc dict checks | **ALREADY FIXED** | Strict Pydantic v2 models (`extra="forbid"`, `strict=True`): `StepSpec` (line 123) covers every renderer-consumed field incl. `current_frontier`, `expected_information_gain`, `reuse_results`, `stride_k`, `debt_types`, `block`, `source_packet`, `woland_seats`; `NanoProjection` (line 116) validates nested fields |
| R05 hardcoded Mermaid graph | LIVE — literal `B1 --> B2` at old line 237 | **ALREADY FIXED** | `derive_block_edges` (line 783) derives block edges from actual step dependencies |
| R06 incomplete custody | LIVE — retired files skipped via `if loc is None: continue` | **ALREADY FIXED, one residual defect** | `validate_historical_custody` (line 520) enumerates `S_historical` from `git ls-tree` at pinned revisions `89f9f6c3`/`837c094e`, set-compares against the manifest (partition), verifies retired files' original blobs, requires retired ⇒ `canonical_sha256=null`. Run here: partition held (17 manifest entries = 16 historical + 1 untouched). Residual: destination hash comparison is encoding-naive — see Residual Defect A |
| R07 text-mode byte comparison | LIVE — `MD_PATH.read_text` at old line 340 | **ALREADY FIXED** | `check_bytes_identical` (line 906): `read_bytes() == rendered.encode("utf-8")` |
| R08 vocabulary policing as gate | LIVE — `FORBIDDEN_WORDS_RE` gate, old lines 55/191 | **ALREADY FIXED** | `advisory_lexical_lint` (line 256) is warning-only and strips fenced code, inline code, quoted and blockquote lines (the exclusion the old comment falsely claimed); admission is governed by `validate_structured_claim_hygiene` (line 335): per-status evidence requirements for PROVED / PYTHON_EXACT_CHECKED / LEAN_CHECKED_REPORTED / FINITE_EXPERIMENT / CONDITIONAL_THEOREM / CONJECTURE / UNRESOLVED, refuted entries require counterexample + `refuted_control` lifecycle |

## Residual defects found by this verification pass (still live at `e1b7fa44`)

- **Defect A — CRLF-pinned hashes fail on LF checkouts (validator portability).**
  Running `validate_and_render_next_50.py --check` on this Linux checkout
  (Python 3.12.3, Pydantic 2.14.4) produced exactly 8 errors, all SHA-256
  mismatches: the Woland registry and 7 destination files
  (`two_ship_qmgr.md`, `two_ship_qmgr_2.md`, `OneConstant.lean`,
  `D1Separation.lean`, `d1_spec.md`, `d1_receipt.md`,
  `two_ships_walks_iv/prompt.md`). Every one is an encoding artifact: the
  recorded hashes are the CRLF (Windows checkout) encodings; the git blobs are
  LF and byte-identical (verified: CRLF-expansion of each local file reproduces
  the recorded hash exactly; original-blob custody checks, which are already
  encoding-aware, pass). The destination and registry comparisons are
  encoding-naive. Repair is validator-side (accept LF or CRLF form with the
  encoding recorded); the manifest's recorded hashes are historical evidence
  and are NOT rewritten.
- **Defect B — `nano_execution_adapter.py` does not exist.** The rendered
  `003_next_50.md` §5 already names it as "the authoritative execution
  projection", but no such file is in the tree. The stock
  `omega_engine_nano` runner (`code/prompts.py: load_plan`) parses only a
  4-column table, hardcodes a 20-step campaign, hardcoded `DEPENDENCIES` and
  blind steps {4, 16}; it cannot consume the Next 50 contract. R08 is
  therefore still live: the adapter must be built, and the projection loss
  (ker p ⊄ ker d for the stock runner) stated exactly.
- **Defect C — no regression test suite.** No positive/negative fixtures exist
  for the validator (self-dep, forward dep, duplicate ID, missing dep). R02's
  fixture requirement is still live.
- **Defect D — claim-state vocabulary mismatch with PR #2015.** Ledgers 002/006
  declare `claim_state_protocol: "pr2015-compatible-v1"` with lifecycle states
  {active, challenged, superseded, repaired, unresolved, refuted_control}.
  PR #2015's actual state machine (`experiments/sg0/omega_engine_nano/code/claims.py`
  at its head `4773f151`) uses {proposed, challenged, repaired, checked,
  eligible, superseded} and blocks resurrection of superseded claims by
  statement hash. The systems agree on the load-bearing rules (superseded /
  unresolved cannot authorize promotion; superseded content cannot silently
  reappear) but the vocabularies are NOT identical; "compatible" is a mapping,
  not an identity. The mapping is recorded explicitly in the adapter (R08/R10)
  rather than unifying the vocabularies by fiat.
- **Defect E — R09/R11 deliverables absent.** No machine-readable adaptive
  outcome vocabulary / stride-record schema exists yet (the YAML carries an
  adaptive-stride *contract* in prose form), and no owner-level promotion
  ledger exists. Both are built in Phase 2 of this sprint.

## Verification environment

- Python 3.12.3; venv with Pydantic 2.14.4, PyYAML, SymPy 1.14.0 (system
  Python has no Pydantic; SymPy here is 1.14.0 in the venv vs 1.12 system —
  the original `presentation_check.py` run used Python 3.14.2 + SymPy 1.14.0).
- Zero paid model calls; zero Lean compilation; historical files untouched.
