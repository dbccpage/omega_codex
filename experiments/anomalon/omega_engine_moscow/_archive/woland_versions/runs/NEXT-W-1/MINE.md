# NEXT-W-1 mine across v001, v002, and v003

**AuthorityEffect:** None
**authorized_by:** null

The recorded trace file `anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json` was sent to the three local binaries. No socket was opened. `.env` was not read. No model was called. No prompt template file was loaded. `NEXT-W-1` stays OPEN. This note does not state a count of mutually unbiased bases.

## What changed

v001 `mine-operads` returned the same three ids already on disk. v002 and v003 have no `mine-operads` command, so they returned no ids. v003 also refuses the stage names `PROPOSE` and `CHECK` as tape letters, and it refuses the template slug `operad_compressed` as a tape letter.

| Call | Exit | Operad ids | Error |
| --- | --- | --- | --- |
| v001 `mine-operads` on the recorded traces | 0 | the three ids below | |
| v001 `mine-operads` with `prompt_template_id` on the body | 1 | none | `extra property: prompt_template_id` |
| v001 `mine-operads` with `prompt_template_id` on the first trace | 1 | none | `extra property: prompt_template_id` |
| v001 `screen` with an empty body | 1 | none | `missing property: antibodies` |
| v002 `mine-operads` | 1 | none | `unknown command: mine-operads` |
| v002 `screen` | 1 | none | `unknown command: screen` |
| v003 `mine-operads` | 1 | none | `unknown command: mine-operads` |
| v003 `screen` | 1 | none | `unknown command: screen` |
| v003 tape letters `PROPOSE`, `CHECK` | 1 | none | `NOT_TAPE_V001_STAGE token=PROPOSE operad_id_emitted=false` |
| v003 tape letter `operad_compressed` | 1 | none | `CLOSED_ALPHABET token=operad_compressed operad_id_emitted=false` |

The empty `screen` call shows that the command exists on v001 and that this pass did not supply antibodies. It is not a new antibody result. The candidate flags from the v001 analysis stay where they were.

## Operad ids from v001

| operad_id | stages | colours | traces | outcome_count |
| --- | --- | --- | --- | --- |
| `op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e` | PROPOSE | Prompt → Audit | 4 | 0 |
| `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9` | PROPOSE | Prompt → Claim | 1 | 0 |
| `op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546` | PROPOSE, CHECK | four Audit and one Claim → Audit | 1 host check, arity 5 | 1 |

`v001_operad_ids_match_recorded` is true. The machine output is `mine_compare.json`. `replay.py` rebuilds every stdin envelope in that record, plus the attachment fixture, and checks the exit, the error, and the ids against `replay_manifest.json`. Each call records its input sha256. v001 and v002 name source revision `9eaab0dad50a3e6357452515cb1575e5a39ee203`. v003 names source revision `94fe5fbdafd4e017acf8611b9e60d489a10e3531`. The binary sha256 is the local debug executable from the recorded run. A later rebuild can hash differently. The replay checks the exits, the errors, and the ids.

## Prompt templates

The trace file has no `prompt_template_id`. v001 rejects that key before mining. The catalog inspected for the design note is anomalon `9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e`, under `omega_engine_pfp/infrastructure/yaml/prompts`, `stages`, and `modes`. Those files were not copied and were not sent to a model. The finite-QM profile id `omega.pfp.finite-qm.prompt-template.v2` was read as a catalog header. It is not stamped onto these traces.

## Claim boundary

Supports: a fresh v001 mine of the recorded traces returns the same three ids. v002 and v003 return `unknown command` for `mine-operads` and for `screen`.

Does not support: cross-version mining equivalence, a templated mine, a new antibody screen, a tape on these operads, or a closed derivation. An unsupported command and an equivalent mine result are different observations.

Narrowest defensible claim: v001 reproduces the three recorded operad IDs. v002 and v003 do not implement `mine-operads`, so this run does not establish cross-version mining equivalence. None of these calls loaded a prompt template. v003's `tape` command is a separate letter-fixture operation and is not a mine of these traces.

Next test: v004, the two-signal quarantine record in `experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md`. That version is not built here. The prompt-template gate remains a later milestone in `anomalon/omega_engine/woland_versions/roadmap_v004_v100.md`.
