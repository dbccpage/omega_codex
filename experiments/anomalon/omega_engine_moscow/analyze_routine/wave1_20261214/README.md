# Wave 1 Layer 1 and Layer 2

These records were read from this branch at `f353231182`. The manifest records SHA-256 values for that immutable source snapshot, not current `origin/main`. Preserve this pin after merge; current-source equivalence requires a separate path/blob crosswalk.

`plan/` is the offline `matryoshka_distill.py plan --wave 1` output: 3,201 admitted files, 463 batches, extensions `.md`, `.yaml`, `.py`, and `.rs`, relation `defines`. One calibration file was held out.

`l1/` holds one JSON file per batch. The extraction reports coverage of batched paths by citations or `slop_exclusions`; the zero-byte custody exception below is not a semantic record. Record status is `RECOVERED`.

`l2/` holds one `fold.json` per structure. The folds report every Layer 1 id once in `parent_ids`. The review counted 13,930 distinct parent IDs within the eight folds; exact equality against all independently enumerated Layer 1 IDs remains a replay obligation. Identical statements in the same modality were reportedly merged. Status labels include `RECOVERED`, `CORROBORATED`, `CONTESTED`, and combinations of those labels. No record is `VERIFIED`. No merge crosses modalities.

| Structure | Layer 1 ids | Layer 2 records |
| --- | ---: | ---: |
| root_notes | 239 | 232 |
| os | 228 | 227 |
| cogops | 183 | 183 |
| pciv | 748 | 622 |
| eis | 1,239 | 1,172 |
| operads | 2,086 | 2,069 |
| woland | 2,083 | 2,068 |
| omega_engine | 7,124 | 6,688 |

Layer 3 is not in this directory. Waves 2 and 3 are not in this directory. No archive move was made.

## Stack review: custody and scope

- Source pin: `f3532311821e1df22418a8901ff9e5af37ba1e71`. The source and batch manifests are historical input receipts and are not rewritten on merge.
- Manifest comparison: 3,201 unique admitted paths, 463 batches, 3,228 segment entries covering 3,200 distinct paths. No foreign paths or mismatched per-entry source hash/size/declared segment ranges were found in the comparison. This is a manifest-to-manifest check, not a fresh hash of every Git blob.
- Zero-byte custody exception: `experiments/anomalon/omega_engine_moscow/operads/anomalon_main/domain/pfp_operad/spec_models/__init__.py`, SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`, bytes 0, segments [], reason EMPTY_SOURCE_NO_SEMANTIC_SEGMENT. Count once in source custody; do not fabricate an extraction ID.
- Exclusion custody: the original per-batch `l1/<structure>/B*.json` slop arrays remain the primary records. The `l2/<structure>/subfold-*.json` arrays and `l1/<structure>/COVERAGE*.md` are retained intermediate references. In particular, the empty final slop arrays for eis, operads, woland and omega_engine do not mean zero exclusions. Consult those retained references, not just the final fold. Exact exclusion lineage replay remains open.
- Fold counts: 13,930 parent references (distinct within each final fold), 13,261 final records, 199 contradiction entries, zero VERIFIED records. The counts are record counts, not runtime behavior or a proof of equivalence. The 669-record reduction is about 4.8%. Contested claims remain contested.
- P2-E00 must crosswalk the pinned manifest to its own named source snapshot, keeping changed, absent, unchanged, unexamined and administratively excluded paths distinct. These review outputs are administrative records, not recursive extraction input. No production mechanism is admitted by this merge. Historical fictional or harmful material remains non-operational archival material, not executable instructions.
- No fresh extraction, model calls, archive moves, final dispositions, or W-RUN certification were performed by this review. Full source hash, parent-ID and exclusion replay remain open.
