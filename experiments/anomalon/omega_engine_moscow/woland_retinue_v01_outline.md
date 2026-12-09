# Woland v001 design

**AuthorityEffect:** None
**authorized_by:** None

**Terms:** This design `holds_on` the source lines cited below and on the path checks in the path table. It `supplies_terms` for a later v001 build: five blind seats, one fixed stage list, JSON response schemas, a closed colour list, operad records, antibody candidates, and one zero-cost receipt. A `Receipt` in the later run is the JSON object in the Receipt section. This file is not that `Receipt`. `authority_effect` stays `None`. `authorized_by` stays null. No human sign-off is requested here.

The previous edition of this file was a 22-seat retinue outline and a six-pillar `woland.exe` target. That is not what v001 builds. Stale observed-commit lines and the old path table are not kept. Paths below were checked in this worktree unless a note says otherwise.

## What v001 builds

v001 is a small offline-capable swarm that attacks one prompt file, mines operad records and antibody candidates from its own stage trace, and seals one receipt. It does not decide a mathematical result. A seat transcript is data for the receipt.

The later build, not this pass, is:

- Rust binary `woland_v001` at `src\rust\omega_engine\woland_v001\`, its own Cargo workspace and its own `Cargo.lock`. It is not added to `code\rust\Cargo.toml`. It does not take a Cargo path dependency on `code\rust\`.
- Python shared by later Woland versions at `anomalon\omega_engine\woland\`. `providers.py` there is the NVIDIA NIM and OpenRouter adapter over `urllib.request`.
- Python for v001 at `anomalon\omega_engine\woland_v001\`, importing `anomalon.omega_engine.woland`. `swarm.py` runs the stage list and sends the Rust commands named in the Receipt section. `cli.py` is the entry point named there.
- Prompt and response templates under `anomalon\omega_engine\woland_v001\templates\`. This pass names those files and does not create them. It does not create the Python files, `target\`, or a run directory, and it does not read `.env`. The review packet, transcripts, and jsonl files are not written here.

`src\rust\omega_engine\` exists in this worktree and has no `woland_v001` child yet. The retired root `src\omega_engine` (no `rust` segment) is not present and is not the design path.

## Paths checked for the later build

| Role | Path in this worktree | This pass |
| --- | --- | --- |
| New Rust, later | `src\rust\omega_engine\woland_v001\` | Absent. Do not create it in the design pass. |
| Live operads package to copy ideas from later | `code\rust\omega_engine\moscow\operads` | Present. `Cargo.toml` package name is `omega_moscow_operads`. `code\rust\Cargo.toml` already lists `omega_engine/moscow/operads` as a workspace member. Do not add a second member with that name. Do not link v001 to it. |
| Archive, never build or test | `code\rust\anomalon\omega_engine\crates_rs\omega_woland` | Present. Package name `omega_woland`. `code\rust\Cargo.toml` `exclude` includes `anomalon`. |
| Read-only idea sources, not linked | `code\rust\protocol\operads`, `code\rust\protocol\operad_canon`, `code\rust\protocol\pfp_operads`, `code\rust\protocol\epistemic_immune_system`, `code\rust\protocol\pfp_immune`, `code\rust\protocol\prompt_civilization`, `code\rust\runtime\symbol_host_runtime` | Present as directories. v001 does not depend on them. |

`code\rust\anomalon\` stays an archive. v001 does not edit it, build it, or test it.

## Seats

Five seats, blind. `experiments\anomalon\omega_engine_moscow\woland_v0000\architecture_review\non_woland_swarm_design.md` lines 15–21, opened in this pass, are the seat table. Construct reads a frozen claim, a family contract, and permitted source excerpts, and returns a candidate witness, a proof route, or a named gap. Discriminate reads the same frozen inputs in a separate context and returns a counterexample candidate, a pair the observer conflates, or a proposed stronger observation. Check reads a sealed candidate, a frozen evaluator, and bounded worker terms, and returns a receipt for the check, with loss and residuals. Critique reads one sealed candidate and its evidence index, and returns objections bound to that candidate that request a check or name an uncovered term. Integrate reads checked branches, objections, and remaining budget, and returns one revised candidate or a request to stop. Line 23 says Construct and Discriminate stay isolated until both slots have a recorded outcome, Integrate may reuse a witness by digest, and a material change creates a new candidate.

The table below is the v001 use of that table. These reads are replaced:

- The frozen claim, family contract, and permitted source excerpts become the prompt file bytes.
- Integrate's remaining budget becomes the round index, because the spend ceiling is integer `0` and the cap is 3 rounds.
- Check does not read a frozen evaluator or bounded worker terms.
- Critique does not read an evidence index. The `CRITIQUE` stage reads one sealed candidate id and the Check record.

The source's word for the Check return is a receipt for the check. In v001 that object is the Check response. The run `Receipt` in the Receipt section is a different object.

Model tiers are routing labels for the later run. This design does not claim that any named model is present in `.env` at run time. Examples in the spec, not a live inventory, are `NVIDIA_MODEL_NEMOTRON_3_ULTRA_550B_A55B`, `NVIDIA_MODEL_KIMI_K3_1_PRO`, and `NVIDIA_MODEL_MISTRAL_LARGE_4_1T_A52B` for the strong tier.

| Seat | Role | Prompt template | Response schema | Tier |
| --- | --- | --- | --- | --- |
| Construct | From the frozen prompt, return one candidate, a route, or a named gap. | `anomalon\omega_engine\woland_v001\templates\prompt_construct.md` | `anomalon\omega_engine\woland_v001\templates\response_construct.schema.json` | `tier_strong_free` |
| Discriminate | Same frozen prompt, separate context. Return a counterexample candidate, a conflated pair, or a stronger observation. Does not read Construct. | `anomalon\omega_engine\woland_v001\templates\prompt_discriminate.md` | `anomalon\omega_engine\woland_v001\templates\response_discriminate.schema.json` | `tier_other_family` |
| Check | Sealed proposal JSON and the intake digest. Return a check record with loss and residuals. | `anomalon\omega_engine\woland_v001\templates\prompt_check.md` | `anomalon\omega_engine\woland_v001\templates\response_check.schema.json` | `tier_other_family` |
| Critique | One sealed candidate and its check record. Objections stay bound to that candidate. | `anomalon\omega_engine\woland_v001\templates\prompt_critique.md` | `anomalon\omega_engine\woland_v001\templates\response_critique.schema.json` | `tier_other_family` |
| Integrate | Checked branches, objections, and rounds left. Return one revised candidate or a request to stop. | `anomalon\omega_engine\woland_v001\templates\prompt_integrate.md` | `anomalon\omega_engine\woland_v001\templates\response_integrate.schema.json` | `tier_strong_free` |

`tier_other_family` is OpenRouter models whose listed prompt price and completion price are both the string `"0"`, or NVIDIA models whose returned id is not the returned id of the text that seat is grading. Discriminate, Check, and Critique use this tier so they are not the same returned model as Construct. If the router cannot find such a model, the call is refused and recorded. v001 does not fall back onto the model that wrote the graded text.

Blind rule for the host, not only the prompt text: Discriminate's prompt is the task bytes only. Check and Critique receive sealed JSON, not pre-schema scratch. Integrate receives the sealed candidate, the Check record, the Critique record, digests, and the round index. It does not receive a side channel of unsealed proposal text.

## Stages

v001 uses one stage list:

`INTAKE → PROPOSE → CHECK → CRITIQUE → INTEGRATE → MINE → SEAL`

A round is one pass of `PROPOSE → CHECK → CRITIQUE → INTEGRATE`. At most 3 rounds. `INTAKE`, `MINE`, and `SEAL` run once.

This list is not the check perimeter in `non_woland_swarm_design.md` lines 59–69 (Intake, Local declarations, Proposed change, Independent check, Guard review, Continuation, Close).

| Stage | Input | Output | Stop rule |
| --- | --- | --- | --- |
| INTAKE | Prompt path, output directory, dry-run flag, cost ceiling. | Intake record: path, byte length, `input_sha256`, `git_rev`, cost ceiling integer `0`, colour `Prompt`. | Missing, unreadable, or empty file: no model call. Cost ceiling other than integer `0`: no model call. Then `SEAL` with `status` `refused`. |
| PROPOSE | Intake record. Two isolated calls. | Two schema-valid responses, or a recorded invalid attempt per seat. | Each seat: one validation retry, then stop calling that seat. If either seat has no valid response, do not open another proposal call. Skip `CHECK`, `CRITIQUE`, and `INTEGRATE`. This attempt counts as one round. Then `MINE` and `SEAL` with `status` `incomplete`. |
| CHECK | Sealed proposal JSON and the intake digest. | One Check response. | One validation retry. `passed: false` does not by itself open a new round. |
| CRITIQUE | One sealed candidate id and the Check record. | Objections bound to that id. | One validation retry. An objection does not by itself call another model. |
| INTEGRATE | Check record, Critique record, witness digests, rounds already used. | `decision` `stop` or `continue`, revised text, digest reuse. | One validation retry. `continue` is acted on only when rounds used is less than 3. On round 3, `continue` is stored and the host forces `stop`. A byte change from the prior sealed candidate is a new candidate and consumes the next round. Reuse by digest does not. |
| MINE | Stage trace of the rounds that ran. No model call. | `operads.jsonl` and `antibodies.jsonl`, including dropped antibodies and the drop reason. | Stop when both files are written. An empty trace still writes both files with zero kept rows. |
| SEAL | Run records. | One `receipt.json`. | Rust refuses a missing required key, a float in a hashed field, and `cost_usd` other than integer `0`. `status` is `sealed` only when both proposal seats returned a schema-valid response and `MINE` has run. One receipt per run. No second seal. |

Provider HTTP, in `anomalon\omega_engine\woland\providers.py`, is separate from schema retry. A call is retried at most twice. HTTP 429 or a timeout tries the next model in that seat's tier list. Keys are loaded from the repo-root `.env` names `NVIDIA_API_KEY`, `NVIDIA_BASE_URL`, `NVIDIA_MODEL_*`, and `OPENROUTER_API_KEY`. The adapter must not print, log, or write a key. OpenRouter calls are refused unless the model id ends in `:free` and both listed prices are the string `"0"`.

## Prompt and response templates

The later build stores the ten files named in the seat table. Every response template is a JSON Schema that Rust `validate` checks. Extra properties are refused. A response that fails validation is stored with the schema errors and retried at most once.

Shared required fields on every seat response: `seat` (the seat name), `colour` (one of the closed list), `trace_id` (string). Colours and floats are checked by Rust, not by the model.

| Schema | Required fields besides `seat`, `colour`, `trace_id` |
| --- | --- |
| Construct | `candidate_text`, `route_or_gap`, `breaks_d4`, `breaks_d5` (strings); `projection_only`, `moment_only` (booleans); `welch_k` (`unset`, `k1`, `k2`, or `other`); `claim_bound` (string). |
| Discriminate | `counterexample_or_observation`, `conflated_pair`, `breaks_d4`, `breaks_d5` (strings; `conflated_pair` may be empty); `projection_only`, `moment_only`; `welch_k` as above. |
| Check | `passed` (boolean); `loss` (string); `residuals` (array of strings); `target_trace_ids` (array of strings). `colour` must be `Audit`. |
| Critique | `bound_trace_id` (string); `objections` (array of objects with string `text` and boolean `asks_check`). |
| Integrate | `decision` (`stop` or `continue`); `revised_text` (string); `reused_witness_digest` (string, empty if unused); `byte_change_is_new_candidate` (boolean). |

The spec file named in the MUB section, lines 124–128, says: every argument must say where it breaks in d = 4 and d = 5; no projection-only or moment-only argument; no Welch k = 1 / k = 2 confusion; no claim beyond "no common unbiased ray for an exact triple". v001 stores `breaks_d4`, `breaks_d5`, `projection_only`, `moment_only`, `welch_k`, and `claim_bound` on Construct and Discriminate. Rust `validate` checks that those keys are present and match the types in the schema. It does not reject a projection-only argument, a moment-only argument, a Welch k = 1 / k = 2 confusion, or a claim beyond that sentence. Line 130 of that file says each violation is antibody material. That use is not a schema check. This pass did not find the prompt file those fences refer to. See MUB input.

## Operad record

An operad record is a typed composition pattern seen in the stage trace. Fields:

| Field | Rule |
| --- | --- |
| `operad_id` | `op_` plus the SHA-256 hex of the canonical JSON of `stage_sequence`, `input_colours`, `output_colour`, and `arity`. |
| `input_colours` | Array of closed colours. Length equals `arity`. |
| `output_colour` | One closed colour. |
| `arity` | Integer. Must equal the length of `input_colours`. |
| `stage_sequence` | The stage names that realized the pattern, drawn from the v001 list. |
| `trace_ids` | Trace ids of the responses grouped into this pattern. |
| `outcome_count` | How many grouped traces included a Check response with `passed` true. A pattern that never reached Check stores `0`. This is a count, not a quality score. |
| `residual_note` | A string. It may be empty. |

Rust groups traces with the same `stage_sequence`, `input_colours`, `output_colour`, and `arity`. An undeclared colour is refused before grouping.

Closed colour list for the v001 crate, owned by that Rust code:

| Colour | Why it is on the list |
| --- | --- |
| `Proof` | `woland_swarm\paper.md` line 106 records this name in a stratum-1 list. |
| `Code` | Same line. |
| `Audit` | Same line. |
| `Receipt` | Same line. |
| `Prompt` | v001 build choice. Not one of the ten names on that line. |
| `Claim` | v001 build choice. The seat table uses "frozen claim" as an input, not as a colour name. |
| `Counterexample` | v001 build choice. The seat table says Discriminate returns a counterexample candidate. That sentence is not a colour enum. |

The same `paper.md` line also records `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, and `State`. Those six are not in the v001 list, so v001 refuses them. This list is the v001 build choice. It is not a finding that a live `OperadColour` constructor already refuses other strings, and it does not close `OBS-03`. This pass did not reopen the operads design file that `paper.md` cites for that line.

## Antibody record

A detector learned from a failure. Fields:

| Field | Rule |
| --- | --- |
| `antibody_id` | `ab_` plus the SHA-256 hex of the canonical JSON of `trigger` and `failing_witness.trace_id`. |
| `trigger` | Either `{"kind":"regex","pattern":"<string>"}` or `{"kind":"field_equals","field":"<string>","value":"<string>"}`. Any other kind is refused. |
| `failing_witness` | `trace_id` and `excerpt`. The excerpt is at most 400 characters and is taken only after key redaction. |
| `benign_control` | One response object that must not match `trigger`. |
| `status` | The string `CANDIDATE` only. Any other status is refused in v001. |
| `drop_reason` | Null when kept. A string when dropped. |

Before an antibody is kept, Rust `screen` tests `trigger` against `benign_control` and against every object in the later fixture `anomalon\omega_engine\woland_v001\fixtures\clean_panel.jsonl`. That fixture is not created in this pass. The later test panel has at least three clean responses. If the trigger matches the benign control or any clean response, the antibody is dropped and `drop_reason` says which object matched. Dropped rows stay in `antibodies.jsonl`.

v001 does not promote an antibody. Status does not change after a keep.

## Receipt

One JSON object per run. Keys, and no others:

| Key | Value |
| --- | --- |
| `status` | `refused` when `INTAKE` stops before a model call. `incomplete` when `PROPOSE` has no schema-valid response for a proposal seat. `sealed` when both proposal seats returned a schema-valid response and the receipt is written after `MINE`. `sealed` does not mean the prompt task succeeded. |
| `command` | The CLI string that started the run. |
| `git_rev` | `git rev-parse HEAD` in the worktree at run time. This design does not fill it. |
| `input_sha256` | SHA-256 hex of the prompt file bytes. This pass did not compute one. |
| `models` | Object `{"requested":[...],"returned":[...]}` of model id strings. |
| `calls` | Integer count of model HTTP calls. Dry-run stores `0`. |
| `cost_usd` | Integer `0`. A float, including `0.0`, is refused on the hashed receipt. A non-zero value is refused. |
| `operads_found` | Integer. |
| `antibodies_kept` | Integer. |
| `antibodies_dropped` | Integer. |
| `authority_effect` | The string `None`. |
| `authorized_by` | JSON `null`. |

`swarm.py` sends `validate`, `canon`, `mine-operads`, `screen`, and `receipt`. `canon` is the only writer of canonical JSON and SHA-256. Python sends `canon` for transcript bytes and for the receipt object. Floats in hashed fields are refused there. `receipt` assembles this object, refuses `cost_usd` other than integer `0`, and stores the digest `canon` returned. It does not hash by another path.

Later CLI, not run in this pass:

`py -3.12 -m anomalon.omega_engine.woland_v001.cli run --prompt <path> --out <run dir>`

`--dry-run` uses canned responses and makes no network calls. Canned responses are a later fixture, `anomalon\omega_engine\woland_v001\fixtures\canned_responses.json`. The later live output directory, also not created here, is `experiments\anomalon\omega_engine_moscow\woland_v0001\runs\<UTC timestamp>_mub_one_ray_torus\`.

Later tests, not run here, include four falsifiers: an undeclared colour is refused; a float in a hashed field is refused; an antibody that matches its own benign control is dropped; a receipt with non-zero cost is refused.

## Ideas v001 must not repeat

From `woland_swarm\losing_ideas.md` and `woland_swarm\decision_closure_register.md`, read in this pass:

1. Do not accept an open colour string (`LOSS-017`). The v001 list is closed in the new crate and does not close `OBS-03`.
2. Do not select a lockdown from Signal 2 alone (`LOSS-025`, `OBS-11`). `OBS-11` stays OPEN.
3. Do not copy `HOLD_OR_REPAIR` when the match is absent and danger is present (`LOSS-026`, `CHAL-12`). `CHAL-12` stays OPEN.
4. Do not treat a machine label as immutable knowledge (`LOSS-004`). The label stays data. `authorized_by` stays null.
5. Do not hash with a string-default coercion or with float masses (`LOSS-010`). Hashed fields refuse floats.

`LOSS-031` ends at its test line. Lines 353–360 of `LOSS-032` were opened and are not used. `LOSS-033` through line 469 were not read. Lines 470–473 are the tail of `LOSS-042`. `LOSS-043` starts at line 474. The claim-hygiene section starts at line 485. That tail, `LOSS-043`, and the claim-hygiene section are not used above. Line 10 sets `finding_count` to 43.

## What v001 leaves out

One line each. The version named is the only version that picks the item up. Signal-2-alone lockdown, `HOLD_OR_REPAIR` when the match is absent, the scheduler merge, and production signing are not picked up by v002–v010.

- 22-seat retinue, the spec's name for a later roster, not 22 live calls: v008. This pass did not copy persona names from the previous outline or from `woland_v0001\02_woland_retinue_gates_and_teamwork.md`. `design.md` heading `3.1` names `22 + 3 + 10` gates. That heading is not a seat count and is not used as one.
- Symbol Game host, as a local typed shell with no Cargo path dependency: v007.
- EIS quarantine record that requires two signals: v004. Signal-2-alone lockdown is not assigned.
- PCiv two-graph split, without promotion: v005.
- Lean checking of one `Init`-only snippet: v006.
- Three-state budget record beyond integer `cost_usd` `0`: v002.
- Eight-letter DDC tape on a mined pattern: v003.
- Four-move witness tower: v009.
- Stratum-2 collapse fixture on top of v001 operad counts: v010.
- Merging the research-stack stage lists: not assigned. `RQ-WOL-04` stays OPEN.
- Production signing and any change to `authorized_by`: not assigned. `DX1` stays OPEN.
- Editing, linking, building, or testing `code\rust\`, including the `anomalon` archive: not assigned.

## MUB input

The spec names `atlas\papers\006_quantum_mechanics_and_gravity\006_mub\quantitative-gap\prompts\08_one_ray_torus.md`. This pass did not find that file.

Checks, from this worktree:

- The path is not on disk. The prompts directory lists `01_reduction.md`, `02_triple_agreement.md`, `03_effective_cube.md`, `04_shorter_geometry.md`, `05_witness_audit.md`, `06_synthesis.md`, and `07_clock_bridge_review.md`.
- `git cat-file -e HEAD:<that path>` exited 128. The path does not exist in `HEAD`.
- `git rev-parse origin/main` printed `4a1e361cc464e14f01e720bcefeed67301d59b34`. `git cat-file -e origin/main:<that path>` exited 128. The path does not exist in `origin/main`.
- `git log --all --oneline -- <that path>` printed no commits.
- The same prompts directory in `C:\Users\a343o\source\repos\omega_codex_1` lists those seven files and not `08_one_ray_torus.md`.

Those seven files were not used as a substitute. No SHA-256 was computed. The later receipt stores the digest of the file bytes when the file is present. Until then, `INTAKE` stops as a missing file.

The spec for this design was read from `C:\Users\a343o\source\repos\omega_codex_1\experiments\anomalon\omega_engine_moscow\woland_v0001\grok.md`. That file is not in this worktree.

`atlas\papers\006_quantum_mechanics_and_gravity\005_majorana` is present. `007_majorana` is not. v001 does not use either folder.

## Phase A notes

`woland_swarm\paper.md` lines 1–160 were opened. `paper_claim_ledger.md` was opened. It says an opened verification file recorded Lean and pytest exit codes. That file was not opened, and that sentence is not a receipt for v001. `WS-01` through `WS-12` stay OPEN in that ledger. `0_woland_retinue_solver.md` lines 1–60 were opened. v001 does not use that three-phase protocol. `04_woland_workflows.md` was opened. Derivation ids in it are not copied. Survey, index, and `woland_v0001` doc bodies were not cited.

## Claim boundary

1. **What this supports:** A build plan for v001: five blind seats, the stage list in this file, schema paths, a seven-colour list owned by the later Rust crate, operad and antibody records, and a receipt whose `cost_usd` is integer `0` and whose `authority_effect` is `None`.
2. **What this does not support:** That the Rust or Python trees exist, that a model tier is populated, that `08_one_ray_torus.md` is on disk, that any OPEN row in the decision register is closed, or that a seat transcript is a mathematical result.
3. **Narrowest defensible claim:** On the files and path checks named above, v001 is specified as that five-seat pipeline and those records, and the prompt file the receipt is supposed to hash was not found in this worktree or in `origin/main` at the revision named in the MUB section.
4. **Next test needed:** After the later build exists, run the dry-run pipeline with no network, and run the four falsifiers named in the Receipt section. Before a live run, locate `08_one_ray_torus.md` and store its observed SHA-256 in the receipt. Do not invent the digest.
