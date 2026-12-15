# Wave 1 Layer 1 and Layer 2

These records were read from this branch at `f353231182`. The `sha256` values match the file bytes at that commit. They do not match `origin/main`.

`plan/` is the offline `matryoshka_distill.py plan --wave 1` output: 3,201 admitted files, 463 batches, extensions `.md`, `.yaml`, `.py`, and `.rs`, relation `defines`. One calibration file was held out.

`l1/` holds one JSON file per batch. Every admitted path is cited or listed in `slop_exclusions`. Record status is `RECOVERED`.

`l2/` holds one `fold.json` per structure. Every Layer 1 id appears once, in `parent_ids`. Identical statements in the same modality were merged. Status is `RECOVERED` or `CORROBORATED`. No record is `VERIFIED`. No merge crosses modalities.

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
