# lean_estate

One application for `fm/lean`: source inventory, processing register, digestion batches, math refresh.
AuthorityEffect: None. Source level only; no Lean build, no kernel checking.

Run from `fm/code` (PowerShell and bash alike, standard library only):

```
python -m lean_estate inventory
python -m lean_estate batch --id ALG-001 --prefix Math/Gln/ForMathlib/Algebra --prefix Math/Gln/ForMathlib/LinearAlgebra
python -m lean_estate refresh -math-openai -dry-run     # same as python refresh_math_repos.py
python -m pytest tests/test_lean_estate.py tests/test_refresh_math_repos.py
```

## Layers (dependencies point inward)

| Layer | Holds |
|---|---|
| `domain` | records, collections, processing states, sync history, batch rules |
| `use_cases` | build inventory, select batch, refresh math; `ports.py` |
| `infrastructure` | repositories (JSONL shards, history shards), SQLite scratch, scanner, git, AlephIR import parser, provenance, meter |
| `entrypoints` | CLI and composition root; `../refresh_math_repos.py` is the other entrypoint |

## Outputs under `fm/lean`

| File | Holds |
|---|---|
| `_lean_tree.json` | index: collections (provenance, license), shard list with digests |
| `_lean_tree/**.jsonl.gz` | one record per Lean file; `_duplicates.jsonl.gz` exact duplicates |
| `_lean_processing.json` | non-default states; everything else is `SOURCE_INDEXED` |
| `_lean_summary.json` | counts, reconciliation, changes since last run, resources |
| `_lean_batches/<id>.json` | batch manifest |

Read a shard: `python -c "import gzip,sys;print(gzip.open(sys.argv[1],'rt').read())" ../lean/_lean_tree/Aleph.jsonl.gz`

`"unknown"` = not established; `null` = known absent; `[]` = known empty.
