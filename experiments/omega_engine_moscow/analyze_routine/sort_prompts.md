# Sort prompts — Moscow file table

Copy these prompts unchanged. Cheap models run Pass A and Pass B. A stronger model runs Pass C only on the rows those passes refuse.

Input table: `experiments/anomalon/omega_engine_moscow/_omega_engine_files.tsv`

Columns already filled: `name`, `location` (directory under `omega_engine_moscow`), `type`.

Counts at the time this pack was written: 64,098 files.

| type | files |
| --- | ---: |
| WOLAND | 3,287 |
| PCIV | 591 |
| SYMBOL_GAME | 26,792 |
| EIS | 744 |
| COGOPS | 495 |
| OMEGA_ENGINE | 15,691 |
| GOVT | 9,921 |
| ANACOUNCILS | 48 |
| RUST | 498 |
| PYTHON | 5,361 |
| MISC | 670 |

Do not re-classify `type` unless Pass B is looking at a `MISC` row. The type is a prior guess from the path and the first ten lines.

`pass_prompts_moscow.md` is a different job. It extracts claims from an older 2,622-file corpus. Do not mix its schema into these calls.

## What “structure” means

Each file is placed on one structure it **defines**, or on one structure it is **derived from**. It is not both.

- `defines` — the file is a spec, interface, plan, type, lesson source, or package boundary for that structure. Later files are supposed to follow it.
- `derived_from` — the file is a copy, receipt, log, notebook, lesson rendering, test fixture, or note produced from an earlier structure.
- `unplaced` — the path and name are not enough. Do not guess a structure.

Allowed `structure` values:

| structure | use when the path or name sits in |
| --- | --- |
| `woland` | `woland`, `01_woland_v0000` |
| `pciv` | `prompt_civilization_pciv` |
| `symbol_game` | `the_symbol_game`, `symbol_game` |
| `eis` | `epistemic_immune_system_eis` |
| `cogops` | `cognitive_operations_cogops` |
| `govt` | `government`, `governance` |
| `anacouncils` | a council record, not a generic governance file |
| `omega_engine` | `00_omega_engine`, or `anomalon-main/omega_engine/` |
| `operads` | `omega_engine_operads`, `pfp_operads` |
| `pfp` | `omega_engine_pfp` |
| `operations` | `omega_engine_operations` |
| `applications` | `omega_engine_applications` |
| `os` | `omega_engine_operating_system` |
| `rust_copy` | `_rust_code` |
| `agents` | `anomalon-main/.agents` or `anomalon-main/_ic` |
| `root_notes` | a file directly in `omega_engine_moscow` |
| `unplaced` | none of the above is clear |

`relation` is only `defines`, `derived_from`, or `unplaced`.

Relation hints, still only from the path and the file name:

- `defines`: `spec`, `plan`, `architecture`, `contract`, `interface`, `schema`, `protocol`, `adr`, `lesson_00`, `README` at a package root, `Cargo.toml`, `pyproject.toml`.
- `derived_from`: `receipt`, `evidence`, `log`, `fixture`, `example`, `snapshot`, `notebook`, `historical`, `copy`, `_rust_code`, `tests/` output JSON, `runs/`.
- A test *source* (`test_*.py`, `*_test.rs`) is `defines` only when it is the check the package claims. Otherwise `derived_from`. If the name does not say which, use `unplaced`.

## Batch rule

One call, one type, one directory prefix. About 200 TSV rows, or fewer if the rows are long. Never mix `SYMBOL_GAME` with `GOVT`. Never send the whole table.

Order for cheap models:

1. `ANACOUNCILS`, `COGOPS`, `PCIV`, `EIS`, `RUST` (small).
2. `WOLAND`, `PYTHON`.
3. `GOVT`, `OMEGA_ENGINE`.
4. `SYMBOL_GAME` last. It is 26,792 files, mostly `the_symbol_game`. Split by the next folder under that root.
5. `MISC` is Pass B, not Pass A.

Paste the STATE block at the top of every call. Temperature 0. If the model returns prose outside the TSV, discard the call and resend the same prompt.

## STATE

```
TABLE: experiments/anomalon/omega_engine_moscow/_omega_engine_files.tsv
ROOT: experiments/anomalon/omega_engine_moscow
JOB: place each row on the structure it defines, or the structure it is derived from.
DO NOT: open file bodies in Pass A. Do not invent a structure value. Do not move files.
DO NOT: treat a passing note, a receipt, or a notebook as a theorem or a production claim.
AUTHORITY: None.
OUTPUT: TSV only, header included, one row per input row.
COLUMNS: name	location	type	structure	relation	because
because: at most 12 words, citing the path token that decided it. No new facts.
```

## Pass A — cheap model, path only

Attach only the slice of `_omega_engine_files.tsv` for this batch. Do not attach file bodies.

```
{STATE}

You are sorting batch {BATCH_ID} ({TYPE}, {N} rows).
The rows are the only evidence. Do not open the files they name.

For every input row, emit one output row:
name	location	type	structure	relation	because

Rules:
1. Keep name, location, and type exactly as given.
2. structure is one of: woland, pciv, symbol_game, eis, cogops, govt, anacouncils, omega_engine, operads, pfp, operations, applications, os, rust_copy, agents, root_notes, unplaced.
3. relation is defines, derived_from, or unplaced.
4. If structure is unplaced, relation is unplaced.
5. A file under _rust_code is rust_copy and derived_from, unless its name is Cargo.toml or README.md, in which case relation is defines.
6. A file under anomalon-main/.agents or anomalon-main/_ic is agents. Skills and patterns are defines. Hook logs and receipts are derived_from.
7. Do not use the old type label as the structure when a more specific folder is in location. Example: type OMEGA_ENGINE and location .../omega_engine_pfp/... becomes structure pfp.
8. Emit every input row. Do not drop rows. Do not add rows.
9. No prose before or after the table.
```

Stop the batch if more than 15 percent of rows are `unplaced` for a reason other than an empty location. Split that batch by the next path segment and run Pass A again.

## Pass B — cheap model, only the refused rows

Input: Pass A rows whose `structure` or `relation` is `unplaced`, plus every original row whose `type` is `MISC`.

For this pass only, the model may read the first 30 lines of each file. It still may not summarize the file.

```
{STATE}

You are sorting the refused rows in batch {BATCH_ID} ({N} files).
For each file, read at most the first 30 lines. Then emit the same TSV.

Extra rules:
1. A front-matter or heading that names a structure beats the folder name.
2. If the first 30 lines name a source path, relation is derived_from and because quotes that path in 12 words or fewer.
3. If the first 30 lines say this file is the spec, plan, or contract for a structure, relation is defines.
4. If the first 30 lines do not name a structure, keep unplaced. Do not infer one from the prose topic.
5. type stays as given, except a MISC row may keep type MISC. Do not invent a new type column value.
6. No prose outside the table.
```

## Pass C — stronger model, folder plan only

Run this once, after Pass B. Attach the combined TSV, not the file bodies. The model proposes a directory plan. It does not move files.

```
{STATE}

Attached is the sorted table after Pass B.
Propose a folder plan for omega_engine_moscow. Do not move or rewrite files.

Emit three TSV tables, in this order, with a one-line title before each.

Table 1, counts:
structure	relation	files

Table 2, proposed folders:
structure	relation	proposed_folder	row_count
proposed_folder is a single relative directory under omega_engine_moscow/sorted/.
Use only the structure and relation values. Do not invent a third axis.

Table 3, conflicts:
name	location	reason
Include a row only when two Pass A/B rows would assign the same relative path, or when a defines file and a derived_from file share a basename in one structure.
reason is at most 12 words.

Then stop. Do not write the dossiers. Do not resolve a conflict by deleting a file.
```

## What not to send the cheap models

- `corpus_extract.jsonl`, `corpus_condensation_playbook.pdf`, and `pass_prompts_moscow.md`. Those belong to the claim-extraction pipeline.
- Whole-file bodies, notebooks, logs, or ZIP files.
- A request to merge, delete, or “clean up” the tree.
- A request to decide which copy is canonical. Pass C only lists basename clashes.

## Hand-off check before Pass C

The combined table is ready for Pass C when:

- its row count equals 64,098
- `name`, `location`, and `type` still match `_omega_engine_files.tsv`
- every `structure` and `relation` is in the lists above
- `unplaced` rows from Pass B were not filled in by a later edit
