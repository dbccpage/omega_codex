# Long-horizon v4 — M2a + M3 bounded staging report

Demo: `atlas/documentation/long_horizon_v4_pilot/m2a_m3/demo.py`
(Python stdlib only, dry-run by default). This report, the demo, its
committed synthetic fixture, and its tests all live in
`atlas/documentation/long_horizon_v4_pilot/m2a_m3/`.

Two input modes, never conflated:

- **Default (clean checkout): synthetic fixture.**
  `m2a_m3/fixture/manifest.json` + `m2a_m3/fixture/raw/...` — 9 small
  files (5,094 bytes total), each labelled synthetic in its own text,
  paths mirroring the real-pin layout so every stage executes. Fixture
  counts are fixture counts. They do not reproduce, replace, or review
  the real-pin results below.
- **Opt-in real-pin mode: `--data-dir DIR`.** DIR contains
  `fetch_manifest.json` + `raw/...` fetched at pin
  `35f96c06c7cbf825f10268437195fbb3448cf0f4` (procedure below). The
  fetched tree (~9.8 MB, dominated by the 9.1 MB claim map) is not
  committed with this demo; that absence is exactly why the fixture is
  the default. Passing the pin as `--revision` against the fixture is
  refused: the fixture is synthetic and unpinned.

**The 526 real-pin assertion units stay unreviewed.** Nothing in the
fixture run reviews, promotes, or recounts them.

## Commands (from a clean checkout)

```bash
cd atlas/documentation/long_horizon_v4_pilot/m2a_m3
python3 demo.py                                        # dry-run: rehash inputs, validate containment, write nothing
python3 demo.py --apply --out out_root/out_a --interrupt-after 2   # exit 3
python3 demo.py --apply --out out_root/out_a           # resume from checkpoint
python3 demo.py --apply --out out_root/out_b           # fresh rerun
# canonical_hashes.json: out_root/out_a (interrupted+resumed) == out_root/out_b (fresh), all 9 files
python3 -m unittest discover -s tests -v               # repair test suite
```

Rollback: `rm -rf out_root` — nothing outside `--out` is written.
Reference repairs are preview-only even with `--apply`. Canonical
outputs contain no timestamps and no absolute paths.

## Repair of the PR #1590 review findings

- **Missing inputs (was: demo read `../data/raw` +
  `../data/fetch_manifest.json`, absent from the PR; report said
  `code/demo.py`).** Default input is now the committed fixture beside
  `demo.py`; paths and commands in this report are corrected to
  `atlas/documentation/long_horizon_v4_pilot/m2a_m3/`. Real-pin input
  remains available via `--data-dir`.
- **Cache key was the manifest digest only, with no rehash of source
  bytes and no parser/params.** Every manifest-listed file is now
  rehashed (sha256 + size) before any run, resume, or cache reuse;
  mismatch, missing file, duplicate entry, or a manifest path escaping
  `raw/` aborts with exit 2 before anything is written or reused. The
  checkpoint/cache key binds parser version (`m2m3-segmenter/1.0`),
  manifest digest, every verified file hash, and the effective
  parameters (`--revision`, `--paper`, `--release`, `--policy`, mode).
  Any change invalidates the checkpoint and removes stale stage and
  canonical outputs instead of reusing them. Search and link
  verification consult only manifest-listed files, so unmanifested
  bytes in the tree can neither affect output nor verify a repair
  target. (Retained from the original: text search skips files over
  2 MB, e.g. the real claim map; rehashing does not skip them.)
- **`--out` was arbitrary, containment unenforced.** `--out` must now
  resolve inside the staging root — default
  `m2a_m3/out_root/`, or `--staging-root DIR` — unless
  `--allow-external-out` is passed explicitly. `--out` inside the input
  data directory is always refused. Dry-run validates containment too
  and creates nothing on rejection.

Tests (`m2a_m3/tests/test_demo.py`, stdlib `unittest`, 10 tests, each
running from a clean copy of `demo.py` + `fixture/`): clean-checkout
dry-run writes nothing and default `--apply` succeeds with synthetic
labelling; interrupt/resume canonical-hash equality; stale-byte
tampering refuses resume (checkpoint untouched) and a
manifest-updated byte change invalidates the cache and recomputes;
containment rejection (apply and dry-run), `--allow-external-out`,
explicit `--staging-root`, and input-dir refusal; cache key binds
parser version, manifest digest, verified hashes, and each parameter;
manifest path escape and pin-claim-against-fixture rejection.

## Fixture run (synthetic; what a clean checkout produces)

- Bounded region: fixture `paper.md` lines 1–45, 1,708/1,708 bytes in
  29 contiguous spans (paragraph 4, list_item 2, table_row 3,
  equation 1, heading 4, whitespace 13, code_fence 1), uncovered
  intervals `[]`.
- Assertions: **14 fixture units, all `unreviewed`, `synthetic: true`**
  — not the 526 real-pin units.
- Reconciliation: fixture ledger 20 rows / 20 unique IDs; 6 IDs
  mentioned in scope, 3 matched exact (DA-01, DA-07, ONE-ENC-02),
  TS-01/TS-03/TS-04 mentioned with no exact ledger row, 17 ledger-only.
  The 13 gap IDs behave structurally as in the real run (TS family in
  bounded region + review; ANA001/ANA002 exact IDs only after
  `## Part II`, ledger match by broader group label only). Duplicate
  `## Part VI` headings are present in the fixture ledger and detected.
  All §5.5-style check strings and six-case traces are prefixed
  `SYNTHETIC FIXTURE analogue:` in fixture output.
- Links: 14 captured, 11 active, 9 verified-target against the fixture
  manifest, 2 active-unverified (not in manifest ≠ proven broken),
  1 historical, 2 anchor/external; **4 repair previews**, each target
  verified in the manifest.

## Real-pin run (historical; reproduce via `--data-dir`)

Pin `35f96c06c7cbf825f10268437195fbb3448cf0f4`. Sequential fetch of 13
files, no 429 encountered, sha256 each in `fetch_manifest.json`. No
repository write. During this repair the repaired demo was re-run
against the previously fetched tree: counts below reproduced exactly
(526 units, 415 spans, 653 active links, 8 repair previews); canonical
hashes differ from the original run only because outputs now carry
mode/params labelling and the renamed
`active_unverified_not_in_manifest` link class.

Fetch procedure (sequential, one file at a time; stop on 429):

```bash
PIN=35f96c06c7cbf825f10268437195fbb3448cf0f4
mkdir -p data/raw
# for each PATH below, sequentially:
#   curl -fsSL "https://raw.githubusercontent.com/dbccpage/omega_codex/$PIN/$PATH" -o "data/raw/$PATH"
# then write data/fetch_manifest.json:
#   {"pin": "$PIN", "files": [{"path": PATH, "bytes": N, "sha256": HEX}, ...]}
# and run:
python3 demo.py --data-dir data --apply --out out_root/out_real
```

The 13 fetched paths: `atlas/ANA-000-ONE-ALEPH/{paper.md,
paper_claim_ledger.md, CONSOLIDATION_LEDGER.md, differential_audit.md,
paper_change_log.md}`, `atlas/ANA-300-TFQM/docs/ir/review.md`,
`fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean`,
`atlas/documentation/anomalon_cosmos/{README.md,
canonical_aleph_alignment.md}`,
`atlas/documentation/claims_and_dag/{README.md, atlas_claim_map.yaml}`,
`dag/README.md`, `dag/v2/README.md`. The demo rehashes all 13 against
the manifest before running; a manifest that does not match the bytes
on disk is refused, so the manifest must be generated from the fetched
bytes, not copied from this report.

### M2a — bounded audit (real pin)

- Region: `atlas/ANA-000-ONE-ALEPH/paper.md` lines 1–622 (introduction,
  two-ship TS-01/03/04, Finite future kernels, Part I; boundary before
  `## Part II`), 47,869 bytes, region sha256
  `6ce3a030eb63c2408e05689ffd29dfd32d9f5d5abd0c9336a5e9dd1ce06ed6f2`.
- Segmentation: 415 contiguous spans, 47,869/47,869 bytes, uncovered
  intervals `[]`, parser `m2m3-segmenter/1.0`. Kinds: paragraph 131,
  list_item 42, table_row 20, equation 8, heading 31, whitespace 181,
  code_fence 2. Headings/whitespace/code accounted, not counted as
  claims. Excluded-span audit = those 214 non-assertive spans, each
  with byte span + sha256 in `spans.jsonl`; second-pass sample review:
  parser only — **no human sign-off invented**.
- Assertions: 526 units, all `unreviewed`, `reviewed_resolution: null`.
  Clause splitting is heuristic (sentence / equation / table-row); a
  filled status column certifies nothing.
  **526/526 dispositions still require review.**
- Reconciliation: ledger 135 rows parsed / 130 unique IDs; 21 IDs
  mentioned in scope (incl. heading-carried), 18 matched exact in
  ledger, TS-01/TS-03/TS-04 mentioned but **no exact ledger row**,
  112 ledger-only IDs. Accepted registrations 0; verifications by this
  demo 0. Detection / disposition / registration / verification counted
  separately.
- 13 gaps, individually (`reconcile.json:gaps13`): TS-01/03/04 in
  bounded paper + ANA-300 review, not in ANA-000 ledger exact;
  ANA001-{FR,FRM,CNT,ALG,RB}-01 and
  ANA002-{GRAM-01,GRAM-02,ROW-01,HOR-01,ENDO-01} exact only in paper
  Parts VII/VIII (outside bounded region; targeted check), ledger match
  by broader group label only — identity not assumed. TS-02 exists in
  the ANA-300 review (PAPER_PROOF/SPECIALIZATION); not invented here.
- §5.5 checks (`reconcile.json:section5_5_checks`): two `## Part VI`
  headings in ledger (lines 264 IR Ledger, 335 Pre-Genesis) — duplicate
  numbering retained; `code/one` Rust absent, Rust names historical
  receipt only; ONE-EXT-LATER claim survives (absorbed into
  `lean4/One/Core.lean`), discrepancy is stale links; DA-10 historical
  receipt not authority, CI replay separate; DA-11 historical only, no
  current owner; ONE-ENC-02 Lean/Rust twelve-reading parity
  **unverified** (neither test reads the other; ledger: tables not
  diffed); IRL-M08 vs IRL-E01 same declaration
  `c04_boolean_blocking_quotient`, ledger itself flags duplication;
  IRL-A01 novelty REDISCOVERED (Słomiński), not claimed novel.
- DA-04 parent retained, six children separated (shape /
  row-equivalence / uniqueness-open / existence-unproved /
  algorithm-unverified / verification-soundness-proved-completeness-
  unproved). No forced count beyond what the ledger text separates.

### M3 — executable demonstration (real pin)

Six real cases (`six_cases.json`, each traced manuscript → occurrence →
unit → claim/open proposal → context → inference → artifact/custody →
release → regenerated ledger entry, with reverse lookup):
C1 `exposed(r)`/class ℛ definition → ONE-ENC-02; C2 TS-01
clause-by-clause ANA-000 vs ANA-300 (+ IndependentComparison.lean read;
TwoShipMemory.lean not fetched, binding unverified here); C3 joint
inference `sameFuture_joint`/DA-01 grouped premises vs candidate edges
(attestation statement-level, owner not fetched — PARTIAL); C4 DA-04
obligations; C5 DA-07 countermodel vs DA-01 positive greatest,
distinct posets; C6 IRL-E10 4,800-presentation finite check vs general
interval conjecture, independently visible. In fixture mode the same
six traces are emitted as labelled synthetic analogues.

Reference repairs (real pin): 697 links captured from fetched docs; 653
active, 77 verified-target, 576 active-unverified (not in manifest ≠
proven broken), 114 root-escaping as written. **8 repair previews
only**, each target verified in the manifest: old
`atlas/papers/006…/review.md` → `../ANA-300-TFQM/docs/ir/review.md`
(×3, anchors kept) and over-escaped IndependentComparison.lean links →
correct relative path (×5). No repair invented for unverified targets
(e.g. TwoShipMemory.lean, check_two_ship_memory.py). Historical links
untouched. Non-link textual mentions not counted as actionable
references.

Mutations + relocation fixtures (`synthetic_fixtures.json`, all
labelled `synthetic: true`, kept separate from real evidence): premise /
definition / evidence / location mutations with affected vs unaffected;
pre/post-#1586 alias, relocated-changed-bytes, ambiguous two-to-one,
historical path-bound receipt, deliberately broken active link.

## Gates Q01–Q16 (`gates.json`)

Q01–Q16 **PARTIAL** in canonical output, each with denominator and
exact missing witness in `gates.json` (Q07/Q08/Q11 finite synthetic
controls; Q13 manifest-sample only; Q16 denominator = active links in
the manifest set, full selected-tree resolution absent). Q15
(interrupt/resume/stale-byte/containment) is PARTIAL in `gates.json`
by design — canonical output must be resume-path-independent for hash
equality — and its PASS evidence is the test suite above, which
asserts interrupt → resume → canonical hash equality, stale-byte
refusal, and containment rejection from a clean copy. No gate claims
full ANA-666 coverage; `ANA-000-ONE-ALEPH` is a directory identity, not
registration evidence. Stopping rule observed: end after M3
comparison.

## Fences / next

Unreviewed: all 526 real-pin units (fixture units are synthetic and
separate). Not in the real-pin manifest (therefore unverified here):
TwoShipMemory.lean, Future.lean, NormalForms, PFP016, full atlas/dag
tree, DAG JSON/YAML (only READMEs + claim map fetched; YAML not parsed
— no stdlib YAML), PostgreSQL. Next command for a reviewer: disposition
units in the real-pin `assertions.jsonl`; next fetch batch (sequential,
429-fenced) would be the named Lean owners above.
