# Woland v001 review packet

**AuthorityEffect:** None. `authorized_by` is null. A seat transcript is run data.

## 1. Templates

Files: `anomalon/omega_engine/woland_v001/templates/prompt_{construct,discriminate,check,critique,integrate}.md` and the matching `response_*.schema.json`.

Each prompt names that seat's inputs and quotes the four fences: where the argument breaks in d = 4 and in d = 5; no projection-only or moment-only argument; no Welch k = 1 / k = 2 confusion; no claim beyond "no common unbiased ray for an exact triple".

Dry-run pairs (canned fixture, one round):

| Seat | Prompt input | Response |
| --- | --- | --- |
| Construct | Task bytes. Colour `Claim`. | `tr-construct`. `projection_only` false. `claim_bound` is the exact-triple sentence. |
| Discriminate | Task bytes only. Colour `Counterexample`. | `tr-discriminate`. `conflated_pair` empty. `welch_k` `unset`. |
| Check | Sealed proposal JSON and the intake digest. Colour `Audit`. | `passed` true. `target_trace_ids` `tr-construct`, `tr-discriminate`. |
| Critique | Candidate id and the Check record. Colour `Audit`. | `bound_trace_id` `tr-construct`. One objection, `asks_check` false. |
| Integrate | Sealed candidate, Check, Critique, digests, round index. Colour `Claim`. | `decision` `stop`. Revised text is the canned lemma sentence plus the dry-run obstruction. |

## 2. Stages

One round. `INTAKE` stop `continue` (6276 bytes). `PROPOSE` stop `both seats valid`. `CHECK` stop `validated`, `passed` true. `CRITIQUE` stop `validated`. `INTEGRATE` stop `decision stop`. `MINE` wrote both jsonl files. `SEAL` stop `sealed`. `sealed` records that both proposal seats validated and the receipt was written after `MINE`.

## 3. Operads

`outcome_count` is how many traces in the group had Check `passed` true. It is a count. The ratio below is that count over the group size.

| id | colours in → out | outcome / traces |
| --- | --- | --- |
| `op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9` | Prompt → Claim, `PROPOSE` | 0/1 |
| `op_edaadbc81175517c6be5e78a71933c783cd267525110d1619282ab052f63882f` | Prompt → Counterexample, `PROPOSE` | 0/1 |
| `op_03843c75853b4342f5395f267c8574d525315dfb213f7ec85d5d3b75c48d979e` | Claim, Counterexample → Audit, `PROPOSE CHECK` | 1/1 |
| `op_2af86a6d3a1e4301467d47a60d02143b493991842b7024abe88fb66bffae67e1` | Audit → Audit, `CHECK CRITIQUE` | 0/1 |
| `op_5dcf55a760eb1589b1683efee8e727804890d69f7403fccb00170ce027d299b9` | Audit → Claim, `CRITIQUE INTEGRATE` | 0/1 |

## 4. Antibodies

Kept 0. Dropped 0. The canned Construct and Discriminate rows had `projection_only` false, `moment_only` false, and `welch_k` `unset`, so the host emitted no candidate. `screen` still ran with `clean_panel.jsonl` (three rows).

## 5. MUB

Status: `no progress`. The Integrate text restates the common-ray sentence for an exact triple and says the dry-run did not produce an argument for the d = 4 and d = 5 fences. No live model was called, so no fence violation was observed in model text. A swarm transcript does not establish any mathematics.

## 6. Commands

| Command | Exit |
| --- | --- |
| `cargo test --offline` in `src/rust/omega_engine/woland_v001` | 0. Library tests 2 passed. Binary falsifiers 5 passed, including undeclared colour, float `0.0`, benign-control drop, and non-integer cost. |
| `python 3.14.2 -m pytest` on `anomalon/omega_engine/woland/test_providers.py` and `anomalon/omega_engine/woland_v001/test_dry_run.py` | 0. 10 passed. `py -3.12` resolves under `WindowsApps`, so that interpreter was not used. |
| CLI `--dry-run` on `08_one_ray_torus.md` | 0. Receipt `status` `sealed`, `calls` 0, `cost_usd` integer 0, `authority_effect` `None`, `authorized_by` null. |
| Live run | Not started. |

## 7. What was cut, and v002

The live run was not started. This worktree root has no `.env`, so the loader saw no `NVIDIA_API_KEY`, `GEMINI_API_KEY`, or `OPENROUTER_API_KEY`. The command that did run is the CLI dry-run above.

The antibody-regex proposer is behind `--propose-antibody`, default off. Dry-run rejects that flag. It was not used. Fugu has an adapter (`FUGU_API_KEY`, `FUGU_BASE_URL`) and is absent from the checked-in tier lists. A quota response is a recorded skip, then the next id, and Fugu is not called again in that router. Gemini and OpenRouter are on the lists under `GEMINI_MODEL_*` and `OPENROUTER_MODEL_*`. Those names were not set here.

v002 should change first: the three budget states at integer spend 0. That is the budget item v001 leaves to v002.

## Claim boundary

Supports: a dry-run of the MUB prompt file through the v001 stage list; a receipt with integer `cost_usd` 0 and `calls` 0; Rust refusals for an undeclared colour, a float in a hashed field, a self-matching antibody, and a non-zero cost.

Does not support: a solution of the one-ray statement, a live model answer, a Fugu quota observation in this run, or closure of any `OBS-*`, `RQ-WOL-04`, or `DX1` row.

Narrowest defensible claim: one offline dry-run sealed a zero-call receipt after both proposal seats validated, and the binary tests refused the four falsifiers named above.

Next test: put a repo-root `.env` in place and run one live command on the same prompt, with Fugu still off the tier list, then read the receipt's requested and returned model ids.
