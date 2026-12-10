# Woland v001 design

**AuthorityEffect:** None
**authorized_by:** None

**Terms:** This design `holds_on` the source lines cited below and on the path checks in the path table. It `supplies_terms` for a later v001 build: five blind seats, one fixed stage list, JSON response schemas, a closed colour list, operad records, antibody candidates, and one zero-cost receipt. A `Receipt` in the later run is the JSON object in the Receipt section. This file is not that `Receipt`. `authority_effect` stays `None`. `authorized_by` stays null. No human sign-off is requested here.

The previous edition of this file was a 22-seat retinue outline and a six-pillar `woland.exe` target. That is not what v001 builds. Stale observed-commit lines and the old path table are not kept. Paths below were checked in this worktree unless a note says otherwise.

## What v001 builds

v001 is a small offline-capable swarm that attacks one prompt file, mines operad records and antibody candidates from its own stage trace, and seals one receipt. It does not decide a mathematical result. A seat transcript is data for the receipt.

The later build, not this pass, is:

- Rust binary `woland_v001` at `src\rust\omega_engine\woland_v001\`, its own Cargo workspace and its own `Cargo.lock`. It is not added to `code\rust\Cargo.toml`. It does not take a Cargo path dependency on `code\rust\`.
- Python shared by later Woland versions at `anomalon\omega_engine\woland\`. `providers.py` there is the NVIDIA NIM, Gemini, OpenRouter, and Fugu adapter over `urllib.request`. The checked-in tier lists do not name Fugu.
- Python for v001 at `anomalon\omega_engine\woland_v001\`, importing `anomalon.omega_engine.woland`. `swarm.py` runs the stage list and sends the Rust commands named in the Receipt section. `cli.py` is the entry point named there.
- Prompt and response templates under `anomalon\omega_engine\woland_v001\templates\`. This pass names those files and does not create them. It does not create the Python files, `target\`, or a run directory, and it does not read `.env`. The review packet, transcripts, and jsonl files are not written here.

The design pass found `src\rust\omega_engine\` with no `woland_v001` child. That crate and `anomalon\omega_engine\woland_v001\` are on main now. A null `input_sha256`, `refusal_reason`, `unchecked_candidate_sha256`, and the failing-witness match before negative selection are not implemented there. This document does not edit that crate. The retired root `src\omega_engine` (no `rust` segment) is not the design path.

## Paths checked for the later build

| Role | Path in this worktree | This pass |
| --- | --- | --- |
| New Rust | `src\rust\omega_engine\woland_v001\` | Absent in the design pass. Present on main after the v001 build. This document does not edit that crate. |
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
| INTAKE | Prompt path, output directory, dry-run flag, cost ceiling. | Intake record: path, byte length, `input_sha256`, `git_rev`, cost ceiling integer `0`, colour `Prompt`. | Apply the first matching stop, then `SEAL` with `status` `refused` and no model call. Missing file: `input_sha256` is JSON null and `refusal_reason` is `missing`. Unreadable file: `input_sha256` is JSON null and `refusal_reason` is `unreadable`. Empty but readable file: `input_sha256` is the SHA-256 of those bytes and `refusal_reason` is `empty`. Any other file whose cost ceiling is not integer `0`: `input_sha256` keeps the digest of the bytes just read and `refusal_reason` is `cost_ceiling`. |
| PROPOSE | Intake record on round 1. Two isolated calls. A continuation does not call this stage. | Two schema-valid responses, or a recorded invalid attempt per seat. | Each seat: one validation retry, then stop calling that seat. If either seat has no valid response, retain the failed attempts or the routing refusal. Do not open another proposal call. Skip `CHECK`, `CRITIQUE`, and `INTEGRATE`. This attempt counts as one round. Then `MINE` and `SEAL` with `status` `incomplete`. |
| CHECK | On round 1, the sealed proposal JSON and the intake digest. On a continuation, the pending candidate and its digest. | One Check response. | One validation retry. If the seat still has no schema-valid response, retain the failed attempts or the routing refusal, skip `CRITIQUE` and `INTEGRATE`, do not open another round, then `MINE` and `SEAL` with `status` `incomplete`. `passed: false` does not by itself open a new round. |
| CRITIQUE | The candidate id Check read, and the Check record. On a continuation, that id is the pending candidate. | Objections bound to that id. | One validation retry. If the seat still has no schema-valid response, retain the failed attempts or the routing refusal, skip `INTEGRATE`, do not open another round, then `MINE` and `SEAL` with `status` `incomplete`. An objection does not by itself call another model. |
| INTEGRATE | Check record, Critique record, witness digests, rounds already used. On a continuation, those records are about the pending candidate. | `decision` `stop` or `continue`, revised text, digest reuse. | One validation retry. If the seat still has no schema-valid response, retain the failed attempts or the routing refusal, store no pending candidate, do not open another round, then `MINE` and `SEAL` with `status` `incomplete`. A schema-valid response follows the pending-candidate rule below. |
| MINE | Stage trace of the rounds that ran. No model call. | `operads.jsonl` and `antibodies.jsonl`, including dropped antibodies and the drop reason. | Stop when both files are written. An empty trace still writes both files with zero kept rows. |
| SEAL | Run records. | One `receipt.json`. | Rust refuses a missing required key, a float in a hashed field, and `cost_usd` other than integer `0`. `status` is `sealed` only when both proposal seats, Check, Critique, and Integrate each returned a schema-valid response and `MINE` has run. An unchecked pending candidate does not by itself change `sealed` to `incomplete`. One receipt per run. No second seal. |

Pending candidate. When Integrate is schema-valid and the SHA-256 of `revised_text` differs from the candidate Check read, that revision is the pending candidate and that digest identifies it. The same digest again does not create a pending candidate and does not consume the next round. `continue` is acted on only when rounds used is less than 3. That continuation does not call `PROPOSE` and does not start new proposals from the original intake. `CHECK`, `CRITIQUE`, and `INTEGRATE` read the pending candidate and its digest. On round 3, `continue` is stored and the host forces `stop`. When the host stops, a pending candidate that Check did not read is stored in `unchecked_candidate_sha256`, including a revision left by the round-3 stop. That field is separate from seat-exhaustion `incomplete`. A stop with no unchecked revision stores JSON null.

Provider HTTP, in `anomalon\omega_engine\woland\providers.py`, is separate from schema retry. A call is retried at most twice. HTTP 429 or a timeout tries the next model in that seat's tier list. Keys are loaded from the repo-root `.env` names `NVIDIA_API_KEY`, `NVIDIA_BASE_URL`, `NVIDIA_MODEL_*`, `GEMINI_API_KEY`, and `OPENROUTER_API_KEY`. The adapter must not print, log, or write a key. OpenRouter calls are refused unless the model id ends in `:free` and both listed prices are the string `"0"`.

## Prompt and response templates

The later build stores the ten files named in the seat table. Every response template is a JSON Schema that Rust `validate` checks. Extra properties are refused. A response that fails validation is stored with the schema errors and retried at most once.

Shared required fields on every seat response: `seat` (the seat name), `colour` (one of the closed list), `trace_id` (string). Colours and floats are checked by Rust, not by the model.

| Schema | Required fields besides `seat`, `colour`, `trace_id` |
| --- | --- |
| Construct | `candidate_text`, `route_or_gap`, `breaks_d4`, `breaks_d5` (strings); `projection_only`, `moment_only` (booleans); `welch_k` (`unset`, `k1`, `k2`, or `other`); `claim_bound` (string). |
| Discriminate | `counterexample_or_observation`, `conflated_pair`, `breaks_d4`, `breaks_d5`, `claim_bound` (strings; `conflated_pair` may be empty); `projection_only`, `moment_only`; `welch_k` as above. |
| Check | `passed` (boolean); `loss` (string); `residuals` (array of strings); `target_trace_ids` (array of strings). `colour` must be `Audit`. |
| Critique | `bound_trace_id` (string); `objections` (array of objects with string `text` and boolean `asks_check`). |
| Integrate | `decision` (`stop` or `continue`); `revised_text` (string); `reused_witness_digest` (string, empty if unused); `byte_change_is_new_candidate` (boolean). |

`grok.md` lines 124–128 say: every argument must say where it breaks in d = 4 and d = 5; no projection-only or moment-only argument; no Welch k = 1 / k = 2 confusion; no claim beyond "no common unbiased ray for an exact triple". v001 stores `breaks_d4`, `breaks_d5`, `projection_only`, `moment_only`, `welch_k`, and `claim_bound` on Construct and Discriminate. Rust `validate` checks that those keys are present and match the types in the schema. It does not reject a projection-only argument, a moment-only argument, a Welch k = 1 / k = 2 confusion, or a claim beyond that sentence. Line 130 of that file says each violation is antibody material. That use is not a schema check. The prompt file those fences refer to is the blob named in the MUB section.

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
| `antibody_id` | `ab_` plus the SHA-256 hex of the canonical JSON of the object with keys `trace_id` (the failing witness trace id) and `trigger`. |
| `trigger` | Either `{"kind":"regex","pattern":"<string>"}` or `{"kind":"field_equals","field":"<string>","value":"<string>"}`. Any other kind is refused. |
| `failing_witness` | `trace_id` and `excerpt`. The excerpt is at most 400 characters and is taken only after key redaction. |
| `benign_control` | One response object that must not match `trigger`. |
| `status` | The string `CANDIDATE` only. Any other status is refused in v001. |
| `drop_reason` | Null when kept. A string when dropped. |

Before an antibody is kept, screening has two steps, and a failure at either step drops the candidate with a recorded `drop_reason`. Dropped rows stay in `antibodies.jsonl`.

1. The trigger must match the full response identified by `failing_witness.trace_id`. If that response is absent, or the trigger does not match it, `drop_reason` is `failing_witness_unmatched`. The trigger `{"kind":"field_equals","field":"seat","value":"NeverASeat"}` fails this step when the failing witness has any other `seat`, because the trigger does not match that response.
2. Rust `screen` then tests `trigger` against `benign_control` and against every object in the later fixture `anomalon\omega_engine\woland_v001\fixtures\clean_panel.jsonl`. That fixture is not created in this pass. The later test panel has at least three clean responses. If the trigger matches the benign control or any clean response, `drop_reason` names the object that matched.

The crate already on main runs only step 2. This document adds step 1. This pass does not edit that crate.

v001 does not promote an antibody. Status does not change after a keep.

## Receipt

One JSON object per run. Keys, and no others:

| Key | Value |
| --- | --- |
| `status` | `refused` when `INTAKE` stops before a model call. `incomplete` when any required seat has no schema-valid response after its validation retry: either proposal seat, Check, Critique, or Integrate. The failed attempts or the routing refusal are retained, dependent seats are skipped, and `MINE` still runs before `SEAL`. `sealed` when both proposal seats, Check, Critique, and Integrate each returned a schema-valid response and the receipt is written after `MINE`. An unchecked pending candidate does not by itself make the status `incomplete`. `sealed` does not mean the prompt task succeeded. |
| `command` | The CLI string that started the run. |
| `git_rev` | `git rev-parse HEAD` in the worktree at run time. This design does not fill it. |
| `input_sha256` | SHA-256 hex of the prompt bytes once those bytes have been read, including a readable empty file. JSON null when the path is missing or unreadable. A cost-ceiling refusal after a successful read keeps the digest. |
| `refusal_reason` | JSON null unless `status` is `refused`. Then one of `missing`, `unreadable`, `empty`, or `cost_ceiling`. |
| `unchecked_candidate_sha256` | JSON null unless Integrate produced a revised digest that Check never received, including when round 3 forces stop. Then the SHA-256 hex of that `revised_text`. |
| `models` | Object `{"requested":[...],"returned":[...]}` of model id strings. |
| `calls` | Integer count of model HTTP calls. Dry-run stores `0`. |
| `cost_usd` | Integer `0`. A float, including `0.0`, is refused on the hashed receipt. A non-zero value is refused. |
| `operads_found` | Integer. |
| `antibodies_kept` | Integer. |
| `antibodies_dropped` | Integer. |
| `authority_effect` | The string `None`. |
| `authorized_by` | JSON `null`. |

The receipt command already on main requires `input_sha256` to be a string, empty or 64 lowercase hex characters, and it refuses keys outside the previous set. JSON null, `refusal_reason`, and `unchecked_candidate_sha256` are part of this contract and are not accepted by that command yet. This pass does not edit the crate.

`swarm.py` sends `validate`, `canon`, `mine-operads`, `screen`, and `receipt`. `canon` is the only writer of canonical JSON and SHA-256. Python sends `canon` for transcript bytes and for the receipt object. Floats in hashed fields are refused there. `receipt` assembles this object, refuses `cost_usd` other than integer `0`, and stores the digest `canon` returned. It does not hash by another path.

Later CLI, not run in this pass:

`py -3.12 -m anomalon.omega_engine.woland_v001.cli run --prompt <path> --out <run dir>`

`--dry-run` uses canned responses and makes no network calls. Canned responses are a later fixture, `anomalon\omega_engine\woland_v001\fixtures\canned_responses.json`. The later live output directory, also not created here, is `experiments\anomalon\omega_engine_moscow\woland_v0001\runs\<UTC timestamp>_mub_one_ray_torus\`.

Later tests, not run here, include these falsifiers: an undeclared colour is refused; a float in a hashed field is refused; an antibody that matches its own benign control is dropped; an antibody whose trigger does not match the response named by `failing_witness.trace_id` is dropped, including `{"kind":"field_equals","field":"seat","value":"NeverASeat"}` against a witness with another seat; a receipt with non-zero cost is refused; a missing path stored with a non-null `input_sha256` is refused; an empty readable file whose `input_sha256` is not the SHA-256 of the zero-length byte string is refused.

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

The spec names `atlas\papers\006_quantum_mechanics_and_gravity\006_mub\quantitative-gap\prompts\08_one_ray_torus.md`.

At head `d11e45445535eed4fa2493bd90187c7a9bc2d27f` and at base `ac736f273d646e1454642652abbc60c36ff56416`, that path is present. Both revisions hold the same blob: 6276 bytes, SHA-256 `2b13ef3e3217d258826ebfc221fdaa24e43d888a43de8b932187c4106f5b0c04`. `experiments\anomalon\omega_engine_moscow\woland_v0001\grok.md` is present at both revisions. A later `INTAKE` can read the prompt and store that digest. This paragraph records the observed blob. It is not a live receipt.

Checks from an earlier worktree stay here as history. They do not block this revision:

- `git rev-parse origin/main` in that worktree printed `4a1e361cc464e14f01e720bcefeed67301d59b34`. `git cat-file -e` on the prompt path exited 128 for that revision and for that worktree's `HEAD`.
- `git log --all --oneline -- <that path>` printed no commits there.
- The prompts directory listed there had `01_reduction.md` through `07_clock_bridge_review.md` and not `08_one_ray_torus.md`. The same seven names were what `C:\Users\a343o\source\repos\omega_codex_1` listed at that time.
- `grok.md` was not in that worktree. The design text was read from `C:\Users\a343o\source\repos\omega_codex_1\experiments\anomalon\omega_engine_moscow\woland_v0001\grok.md`.

Those seven files were not used as a substitute prompt.

`atlas\papers\006_quantum_mechanics_and_gravity\005_majorana` is present. `007_majorana` is not. v001 does not use either folder.

## Phase A notes

`woland_swarm\paper.md` lines 1–160 were opened. `paper_claim_ledger.md` was opened. It says an opened verification file recorded Lean and pytest exit codes. That file was not opened, and that sentence is not a receipt for v001. `WS-01` through `WS-12` stay OPEN in that ledger. `0_woland_retinue_solver.md` lines 1–60 were opened. v001 does not use that three-phase protocol. `04_woland_workflows.md` was opened. Derivation ids in it are not copied. Survey, index, and `woland_v0001` doc bodies were not cited.

## Claim boundary

1. **What this supports:** A build plan for v001: five blind seats, the stage list in this file, schema paths, a seven-colour list owned by the later Rust crate, operad and antibody records, a receipt whose `cost_usd` is integer `0` and whose `authority_effect` is `None`, and the prompt blob named in the MUB section at the two revisions named there.
2. **What this does not support:** That the receipt command already on main accepts a null `input_sha256` or the two new keys, that the screen command already on main matches `failing_witness.trace_id` before negative selection, that any OPEN row in the decision register is closed, or that a seat transcript is a mathematical result.
3. **Narrowest defensible claim:** On the files named above, v001 is specified as that five-seat pipeline and those records, and the prompt file at head `d11e45445535eed4fa2493bd90187c7a9bc2d27f` and base `ac736f273d646e1454642652abbc60c36ff56416` is the 6276-byte blob whose SHA-256 is `2b13ef3e3217d258826ebfc221fdaa24e43d888a43de8b932187c4106f5b0c04`.
4. **Next test needed:** After the crate accepts this receipt contract, run the dry-run pipeline with no network and the falsifiers named in the Receipt section: a missing path stores null and `refusal_reason` `missing`; an empty readable file stores the empty-bytes digest and `refusal_reason` `empty`; a cost-ceiling refusal after a successful read keeps the digest; Check, Critique, or Integrate exhaustion reaches `MINE` and `SEAL` with `status` `incomplete`; a continuation checks the pending candidate; a round-3 stop records an unchecked revision digest; the `NeverASeat` trigger is dropped because it misses its failing witness.
