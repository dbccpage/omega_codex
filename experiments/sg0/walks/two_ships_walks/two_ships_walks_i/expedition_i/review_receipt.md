# PR #1980 — Review Receipt (Expedition I)

AuthorityEffect: None

Review of head `08152ce9729bd43bb5628919c34033903cbeb665` (pre-repair),
performed 2027-01-01 after Jeremy's explicit approval to process the cloned
repository content. Raw evidence files (`TR-*/prompt.txt`, `response.md`,
`raw.json`, `record.json`, `usage.json`, and `ledger.jsonl`) were **not**
modified. Repairs touched only the derived surfaces `results.md`,
`summary.json`, `../plan.md`, this receipt, and the PR body.

## Mechanically verified at the pre-repair head

- Inventory: 104 files in this directory — 20 rounds × 5 files
  (`prompt.txt`, `raw.json`, `record.json`, `response.md`, `usage.json`)
  plus `ledger.jsonl`, `plan.md`, `results.md`, `summary.json`. The PR's
  105th file is `../plan.md` (see repair 3). Every round directory has the
  identical file set; `usage.json` and `record.json` key sets are identical
  across all 20 rounds.
- PR diff vs merge-base `22e3409a931efa6075da462b3f92f74f60acf1c1`: 105
  files, all additions (A), no modifications or deletions outside this
  campaign. Existing `two_ships_walk` and `regge_walk` material is untouched
  by this PR. (A diff against the `main` tip `14c5051` instead shows 364
  entries because the branch parent predates later `main` work; the PR
  comparison base is the merge-base.)
- Ledger: 40 lines = 20 `reserve` + 20 `settle`, events 1–40. Every line's
  `sha256` recomputes exactly as sha256 of the canonical JSON (sorted keys,
  `separators=(',',':')`) of the line without its `sha256` field — 40/40
  match. The `parent` chain is unbroken (each line's parent is the previous
  line's `sha256`; the first is null). `summary.json`'s
  `source_ledger_sha256` equals the sha256 of `ledger.jsonl` bytes.
- Per round: `record.json`'s `response_sha256` equals sha256 of
  `response.md` bytes (20/20); `response.md` equals the provider content in
  `raw.json`; `raw.json`'s embedded reservation/settlement equal the ledger
  reserve/settle lines; ledger settle tokens/cost equal `usage.json`;
  `prompt.txt` reproduces the ledger request system+prompt (system up to a
  trailing newline).
- Counts recounted from `record.json`: 19 answered, 1 malformed (TR-003,
  raw response `{"type":"json_object"}` preserved verbatim, proposal null,
  parse diagnostic recorded, excluded from answered counts everywhere).
  Host statuses: 11 checked, 7 refused, 1 unverified (TR-008, proposal
  `check` is null), 1 not run (TR-003).
- **Checker replay (recomputed, not asserted):** every proposed payload was
  re-run through the pre-existing host checker
  `experiments/sg0/verify.py` (`run_check`, fin/all kinds only) at the
  pre-repair head. All 19 recorded outcomes reproduced exactly, including
  detail strings: 11 checked (9 pass, 2 fail — TR-011 countermodel,
  TR-015 `fail[1] is true`), 7 refused with identical refusal details.
  The checker's finite self-test also passes (`self_test(require_lean=False)`
  returned no failures). Negative controls: flipping one payload entry in
  TR-006 changed the replay from pass to error; flipping one byte of
  TR-006 `response.md` broke its recorded sha256; altering one ledger cost
  broke that line's recomputed hash. The checker and the hash chain can fail.
- Tokens/cost, exact decimal arithmetic from `usage.json`: 21,263 input and
  162,758 output tokens; known cost sums to exactly $0.0331748502 over 19
  records. TR-003's cost is null (unknown), counted in
  `missing_cost_records: 1`, never treated as zero.
- Models: all 20 `usage.json` records show `model_requested` and
  `model_served` = `deepseek/deepseek-v4.1-flash-1214`, provider
  `openrouter`. These are recorded provider receipts, not independently
  verified provider identity.
- Secrets/junk scan over the campaign files: no API keys, tokens, `.env`
  content, absolute local paths, binaries, or scripts. This PR contains no
  `.py`/`.sh` files; nothing in it calls a network or a live model on replay.

## Repairs made

1. **"Passed" overclaim (PR body).** The body said "11 host checks passed".
   11 rounds were *checked*; 2 of them failed (TR-011, TR-015). `results.md`
   and `summary.json` now state the 9 pass / 2 fail split explicitly.
2. **Cross-examination count and round IDs.** Body and `results.md` said
   "four" cross-examination assignments, and `summary.json`'s protocol note
   named rounds TS-005/TS-010/TS-015/TS-020. The actual cross-examination
   rounds are five: TR-004, TR-008, TR-012, TR-016, TR-020 (basin counts are
   5 per basin). All three surfaces corrected.
3. **Duplicate plan.** `../plan.md` was byte-identical to `plan.md` here
   (sha256 `2204182f4e3c156a8bec390a6e385f6f160030ed7880c82a41187f7b1447972e`).
   The outer copy is now a pointer stub naming this file as the single owner.
4. **Host-status accounting.** Body and `results.md` listed 11+7+1 = 19
   host outcomes for 20 calls, silently omitting TR-003's not-run status.
   `results.md` now has a "Host not run" row; `summary.json` already carried
   `not_run: 1` and now also carries `host_checked_outcomes` and a non-empty
   `limitations` list.
5. **"Replayed" wording (PR body).** "20 calls completed and replayed" is
   replaced with what the tree establishes: 20 calls recorded as
   reserve+settle ledger pairs; the *check payloads* were replayed by this
   review (above).

## Fences — what this review does not establish

- No conclusion in this campaign is promoted: the rounds' statements are
  model proposals whose finite payloads were checked only within each
  record's stated scope; the prose inferences beside them are unchecked.
  Nothing here is DERIVED in the Two Ships D-obstruction ledger sense, and
  nothing here changes the standing statuses (D0 established-insufficient,
  D1/D2 OPEN, D3/D5 partial, D4 OPEN / NOT DERIVED, D6 OPEN). The campaign
  does not claim a quantum-gravitational unification or a common carrier,
  and this review found no surface claiming one.
- The plan table's QM/GR-flavoured assignments for rounds 6–20 were, by the
  prompts' own fixed terms, executed as attacks on the Aleph/Aperion
  two-rule presentation question; the responses address that question, not
  the geometric/quantum deliverables the table names. That gap is recorded
  here, not repaired — rewriting either the plan or the responses would
  falsify the record.
- Provider identity, token counts and costs rest on the recorded
  `usage.json`/ledger receipts; the hash chain proves internal consistency
  of the record as committed, not that the original run happened as recorded.
- CI status is reported in the PR body as observed at read-back only.
