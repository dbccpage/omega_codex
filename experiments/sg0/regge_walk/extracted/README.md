# Regge Walk extraction (AuthorityEffect: None)

One file per prompt, antibody and operad from the walk in `..`. Regenerate with `python3 extract.py`.

| Folder | Files | Contents |
|---|---|---|
| `prompts/` | 50 | RW-001 to RW-030 research prompts; RW-031 to RW-040 research (`main`) and evaluator (`eval`) prompts |
| `antibodies/` | 112 | 90 from step records, 8 from the Expedition II directive, 1 ledger-notation, 10 from the later review, 3 from the second walk |
| `operads/` | 93 | 76 from step records, 8 from the directive, 9 `OP-RW2` from the later review |

## Keys

- The first line of each YAML file is `sha256`, the SHA-256 of the prompt text. It equals the hash of the original prompt file. It is not a hash of the YAML file, which cannot contain its own hash.
- The first key of each JSON file is `prompt_sha256`. `fk_basis` says how the link was made.
- `prompt_sha256` is `null` for 22 files that no single prompt produced (13 antibodies, 9 operads). Where the review cited steps, `cited_prompt_sha256` lists their prompts.
- A name reported by several steps gets one file per report, because each has its own wording and prompt. File slugs then end in `-2`, `-3`, and so on.

The shortened copies in `summary.json`, `summary_run1.json` and the `AB-RW` / `OP-RW` entries of `antibodies_and_operads.md` repeat the step records and are not extracted again.
