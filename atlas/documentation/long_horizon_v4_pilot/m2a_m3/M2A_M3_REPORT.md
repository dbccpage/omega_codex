# Long-horizon v4 — M2a + M3 bounded staging report

Pin `35f96c06c7cbf825f10268437195fbb3448cf0f4` (prompt Appendix A). Sequential
fetch of 13 files, no 429 encountered (`data/fetch_manifest.json`, sha256 each).
No push, no repository write. Dry-run is the demo default; `--apply` writes
only under the chosen staging `--out`. Reference repairs are preview-only.

## M2a — bounded audit

- Region: `atlas/ANA-000-ONE-ALEPH/paper.md` lines 1–622 (introduction,
  two-ship TS-01/03/04, Finite future kernels, Part I; boundary before
  `## Part II`), 47,869 bytes, region sha256
  `6ce3a030eb63c2408e05689ffd29dfd32d9f5d5abd0c9336a5e9dd1ce06ed6f2`.
- Segmentation (`out_a/segmentation_manifest.json`, `spans.jsonl`): 415
  contiguous spans, 47,869/47,869 bytes, uncovered intervals `[]`, parser
  `m2m3-segmenter/1.0`. Kinds: paragraph 131, list_item 42, table_row 20,
  equation 8, heading 31, whitespace 181, code_fence 2. Headings/whitespace/
  code accounted, not counted as claims. Excluded-span audit = those 214
  non-assertive spans, each with byte span + sha256 in `spans.jsonl`;
  second-pass sample review: parser only — **no human sign-off invented**.
- Assertions (`out_a/assertions.jsonl`): 526 units, all `unreviewed`,
  `reviewed_resolution: null`. Clause splitting is heuristic (sentence /
  equation / table-row); a filled status column certifies nothing.
  **526/526 dispositions still require review.**
- Reconciliation (`out_a/reconcile.json`): ledger 135 rows parsed / 130
  unique IDs; 21 IDs mentioned in scope (incl. heading-carried), 18 matched
  exact in ledger, TS-01/TS-03/TS-04 mentioned but **no exact ledger row**,
  112 ledger-only IDs. Accepted registrations 0; verifications by this demo 0.
  Detection / disposition / registration / verification counted separately.
- 13 gaps, individually (`reconcile.json:gaps13`): TS-01/03/04 in bounded
  paper + ANA-300 review, not in ANA-000 ledger exact; ANA001-{FR,FRM,CNT,
  ALG,RB}-01 and ANA002-{GRAM-01,GRAM-02,ROW-01,HOR-01,ENDO-01} exact only
  in paper Parts VII/VIII (outside bounded region; targeted check), ledger
  match by broader group label only — identity not assumed. TS-02 exists in
  the ANA-300 review (PAPER_PROOF/SPECIALIZATION); not invented here.
- §5.5 checks (`reconcile.json:section5_5_checks`): two `## Part VI`
  headings in ledger (lines 264 IR Ledger, 335 Pre-Genesis) — duplicate
  numbering retained; `code/one` Rust absent, Rust names historical receipt
  only; ONE-EXT-LATER claim survives (absorbed into `lean4/One/Core.lean`),
  discrepancy is stale links; DA-10 historical receipt not authority, CI
  replay separate; DA-11 historical only, no current owner; ONE-ENC-02
  Lean/Rust twelve-reading parity **unverified** (neither test reads the
  other; ledger: tables not diffed); IRL-M08 vs IRL-E01 same declaration
  `c04_boolean_blocking_quotient`, ledger itself flags duplication;
  IRL-A01 novelty REDISCOVERED (Słomiński), not claimed novel.
- DA-04 parent retained, six children separated (shape / row-equivalence /
  uniqueness-open / existence-unproved / algorithm-unverified /
  verification-soundness-proved-completeness-unproved). No forced count
  beyond what the ledger text separates.

## M3 — executable demonstration

`code/demo.py`, Python stdlib only. Commands:

```bash
python3 code/demo.py                                   # dry-run, writes nothing (verified)
python3 code/demo.py --apply --out out_a --interrupt-after 2   # exit 3
python3 code/demo.py --apply --out out_a               # resume from checkpoint
python3 code/demo.py --apply --out out_b               # fresh rerun
# canonical_hashes.json: out_a (interrupted+resumed) == out_b (fresh), all 9 files
```

Rollback: `rm -rf out_a out_b` — nothing outside staging was written.
Checkpoint keyed by input-manifest digest; canonical outputs contain no
timestamps.

Six real cases (`out_a/six_cases.json`, each traced manuscript → occurrence
→ unit → claim/open proposal → context → inference → artifact/custody →
release → regenerated ledger entry, with reverse lookup):
C1 `exposed(r)`/class ℛ definition → ONE-ENC-02; C2 TS-01 clause-by-clause
ANA-000 vs ANA-300 (+ IndependentComparison.lean read; TwoShipMemory.lean
not fetched, binding unverified here); C3 joint inference
`sameFuture_joint`/DA-01 grouped premises vs candidate edges (attestation
statement-level, owner not fetched — PARTIAL); C4 DA-04 obligations;
C5 DA-07 countermodel vs DA-01 positive greatest, distinct posets;
C6 IRL-E10 4,800-presentation finite check vs general interval conjecture,
independently visible.

Reference repairs: 697 links captured from fetched docs; 653 active, 77
verified-target, 576 active-unverified (not fetched ≠ proven broken), 114
root-escaping as written. **8 repair previews only**, each target verified
fetched at pin: old `atlas/papers/006…/review.md` → `../ANA-300-TFQM/docs/ir/review.md`
(×3, anchors kept) and over-escaped IndependentComparison.lean links →
correct relative path (×5). No repair invented for unverified targets
(e.g. TwoShipMemory.lean, check_two_ship_memory.py). Historical links
untouched. Non-link textual mentions not counted as actionable references.

Mutations + relocation fixtures (`out_a/synthetic_fixtures.json`, all
labelled `synthetic: true`, kept separate from real evidence): premise /
definition / evidence / location mutations with affected vs unaffected;
pre/post-#1586 alias, relocated-changed-bytes, ambiguous two-to-one,
historical path-bound receipt, deliberately broken active link.

## Gates Q01–Q16 (`out_a/gates.json`)

Q15 **PASS** (interrupt → resume → canonical hash equality, actually run).
Q01–Q14, Q16 **PARTIAL** each with denominator and exact missing witness in
`gates.json` (Q07/Q08/Q11 finite synthetic controls; Q13 fetched-sample
only; Q16 denominator 653 active links, full selected-tree resolution
absent). No gate claims full ANA-666 coverage; `ANA-000-ONE-ALEPH` is a
directory identity, not registration evidence. Stopping rule observed:
end after M3 comparison.

## Fences / next

Unreviewed: all 526 units. Not fetched (therefore unverified here):
TwoShipMemory.lean, Future.lean, NormalForms, PFP016, full atlas/dag tree,
DAG JSON/YAML (only READMEs + claim map fetched; YAML not parsed — no
stdlib YAML), PostgreSQL. Next command for a reviewer: disposition units
in `assertions.jsonl`; next fetch batch (sequential, 429-fenced) would be
the named Lean owners above.
