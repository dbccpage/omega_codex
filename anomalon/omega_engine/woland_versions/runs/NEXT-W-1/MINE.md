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

`v001_operad_ids_match_recorded` is true. The machine output is `mine_compare.json`.

## Prompt templates

The trace file has no `prompt_template_id`. v001 rejects that key before mining. The catalog inspected for the design note is anomalon `9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e`, under `omega_engine_pfp/infrastructure/yaml/prompts`, `stages`, and `modes`. Those files were not copied and were not sent to a model. The finite-QM profile id `omega.pfp.finite-qm.prompt-template.v2` was read as a catalog header. It is not stamped onto these traces.

## Claim boundary

Supports: a fresh v001 mine of the recorded traces returns the same three ids, and v002 and v003 emit no operad id for that body.

Does not support: a templated mine, a new antibody screen, a tape on these operads, a closed derivation, or a change in the operad set between versions.

Narrowest defensible claim: on this trace file the operad ids do not change, because only v001 mines them and it mines the same three.

Next test: the prompt-template gate in `anomalon/omega_engine/woland_versions/roadmap_v004_v100.md` at v011. That version is not built here. v004 remains the next signed capability and is not built here either.
