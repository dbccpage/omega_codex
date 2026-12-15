# Preserved measurements

AuthorityEffect: None.

These figures are the PR 1390 baseline named by the campaign assignment. They were not recomputed. No estate extraction and no Math corpus ingestion was run for ALEPH-IR-006.

| Measurement | Result |
|---|---:|
| Aleph modules classified | 939 |
| Successfully exported | 544 |
| Failed | 237 |
| Blocked | 158 |
| Extracted declarations | 45,527 |
| Extracted theorem bodies | 18,180 |
| Raw JSONL storage | about 1.48 GB |
| Shard digest mismatches | 0 |
| Verified mathematical equivalences in that run | 0 |
| Math Lean files awaiting | 190,773 |

Four-module Ball account reported with that baseline:

| Measurement | Result |
|---|---:|
| Declarations | 172 |
| Raw bytes | 567,793 |
| Packed bytes | 284,716 |
| Storage reduction | 49.85% |
| Record reconstruction | reported exact |

The production repair at `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb` was checked on a one-declaration fixture by `python ballc.py`, twice, with identical archive bytes and identical unpack. That fixture is not the four-module Ball and does not replace the table above.

`tests/test_production_defects.py` at the same revision records ten regressions. Those tests do not classify 939 modules.
