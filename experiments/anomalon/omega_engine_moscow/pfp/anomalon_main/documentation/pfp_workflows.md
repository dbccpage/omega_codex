# PFP Workflows

AuthorityEffect: None.
Date: 2026-11-15.
Source: `dbccpage/proposal_fidelity_protocol_pfp` at `bf3fbf7387eaf2da46cba1a5e0bc78887ed7b7f6`, the merge of PFP PR #126 (operad kernel `pfp_operad`, immune host `pfp_immune`, 19 upstream + 22 Layers 4-8 Rust `HostedFamily` workflows in anomalon, WF55-WF57, and WF52-WF54 offline controls).

This page lists every PFP workflow (WF1-WF57), what it does, and whether it
actually runs in the public PFP repository and here in anomalon. A workflow is
marked as running only where a command was executed and its result is quoted
below.

Rule: all data inside PFP except the incoming seed prompt is typed. Every model
call states its answer contract as a strict structured-output schema, never as
prompt text, and the relay checks that the schema sent is the one the task
digest binds.

## Status register

```yaml
{
  "document_id": "omega-engine-pfp.workflow-status",
  "version": "1.5.0",
  "executable": true,
  "authority_effect": "None",
  "driver": "woland pfp-workflows {list | check-all | run WF..}",
  "code": "omega_engine_pfp/workflows (WF1-WF5 runners, families/ for WF6-WF49, WF51, WF55-WF57, and wf52_offline..wf54_offline)",
  "native_hosts": ["omega_symbol_game", "pfp_operad", "pfp_immune"],
  "provenance": "omega_engine_pfp/workflows/SOURCE.json (149 files, source and ported sha256)",
  "offline_check_2026_11_15": {"workflows": 56, "workflows_ok": 56, "cases": 297, "mismatches": 0, "spent_microusd": 0},
  "family_fixtures_2026_11_15": {"PFP": "48 families, 266 fixtures, 0 mismatches (19 HostedFamily)", "anomalon": "48 families, 266 fixtures, 0 mismatches (41 HostedFamily; Layers 4-8 ported with 9,400 parity cases)"},
  "offline_controls_2026_11_15": {"WF52": "6 cases", "WF53": "5 cases", "WF54": "10 cases"},
  "live_2026_11_13": {"model": "deepseek/deepseek-v4-flash-0731", "WF1": "HOST_ACCEPTED", "WF2": "PROVIDER_COMPLETED, rejected WF2_OPERAD_STRUCTURE", "WF3": "PROVIDER_COMPLETED, rejected TASK_ENVELOPE", "WF4": "HOST_ACCEPTED, LGGR ZeroDefectResidual", "WF5": "HOST_ACCEPTED, LGGR ZeroDefectResidual", "spend_usd": "about 0.004 including probes"},
  "not_ported": {"WF50": "PFP repository hygiene; it edits the PFP repository itself"}
}
```

## What "fully implemented" means here

A workflow is **fully implemented** in a repository when all three hold:

1. Its code is in the repository and runs end to end offline.
2. Offline, its accepted path is accepted and its adversarial control is refused
   by the host check.
3. A live model run through that repository's own transport reached a host
   verdict. A refusal for budget, schema or transport is not a live run.

**Partial** means 1 and 2 hold but 3 does not.

## How to run

```bash
python -m omega_engine_woland.entrypoints.cli pfp-workflows list
python -m omega_engine_woland.entrypoints.cli pfp-workflows check-all
python -m omega_engine_woland.entrypoints.cli pfp-workflows run WF4 WF29
```

All three are offline and make no model call. WF1-WF5 run their accepted path
and one control through the shipped scripted gateways in `wf000N/scripted.py`
(`scripted_calls` counts their replies; their scripted cost is zero); WF6-WF49
run every recorded fixture under a zero-spend budget.

Each WF1-WF5 case declares what it must show before it runs
(`SEGREGATED_EXPECTATIONS` in `omega_engine_woland/use_cases/pfp_workflows.py`),
and its `verdict` is reported in the same terms, so a case is `ok` only on exact
equality:

| Case | Must show |
| --- | --- |
| every accepted path | `status=HOST_ACCEPTED`, replay `replay_verified is True` with the same status |
| WF1, WF2 wrong total | `status=PROVIDER_COMPLETED`, `failure_class=CERTIFICATE` (the task certificate failed), verified replay |
| WF3 bad mining | `status=TYPED_REFUSAL`, `failure_class=WF3_MINING_SCREEN_FAILED`, `solver_calls=0`, no sealed run |
| WF4, WF5 unanimous wrong total | `status=TYPED_REFUSAL`, `task_correct=False`, `lggr.verdict_name=NegativeGluingDefect_LocalGreenGlobalRed`, verified replay |

An infrastructure error, a missing status or field, or a replay without
`replay_verified: true` is a mismatch, and the command exits 1.

The commands also run from an installed wheel: the workflow schemas, examples,
catalogues and grammar are package data, and the driver imports no test
module (`omega_engine_woland/tests/test_pfp_workflows_installed.py`).

Three native Rust host binaries back the offline workflow checks and prefer
`target/release` over `target/debug` in `omega_engine/crates_rs`:

- `omega_symbol_game` (`OMEGA_SYMBOL_GAME_HOST`) for MSS-N tower parsing, LGGR, and prompt-civilization host operations;
- `pfp_operad` (`PFP_OPERAD_BIN`) for operad kernel validation (`check`, `laws`, `ledger`, `judge`, `envelope`, `mining`, `grounding`, `typing`, `reuse`, `witness`, `witness-turn`, `trial`, `run`, `repair`) and the `HostedFamily` subcommands (`family next`, `family judge`);
- `pfp_immune` (`PFP_IMMUNE_BIN`) for thymus screening, two-signal admission, lineage taint, exact `BigRational` clonal selection, and exclusion scoring.

Rebuild with `cargo build --release -p omega_symbol_game -p pfp_operads -p pfp_immune` in `omega_engine/crates_rs`, or point the environment variables above at fresh binaries.

A live WF1-WF5 run uses the workflow's own runner, which calls OpenRouter
through Woland's `OearsLlmGateway` and the Rust provider relay:

```bash
PFP_REASONING=off python -m omega_engine_pfp.workflows.wf0001 run \
  omega_engine_pfp/workflows/wf0001/examples/integer_sum.task.json \
  --output runs/wf1-live --model deepseek/deepseek-v4-flash-0731 \
  --max-output-tokens 3000 --max-estimated-cost-microusd 4999 --env-file .env
```

`deepseek/deepseek-v4.1-flash` now lists $1.20 per million output tokens; with
the 2x reservation it exceeds the 4,999 micro-USD run cap before any call
(`ESTIMATED_BUDGET_EXCEEDED`). Use `deepseek/deepseek-v4-flash-0731` ($0.30).

## WF1-WF5: segregated runners

| WF | What it does | PFP | Anomalon |
| --- | --- | --- | --- |
| WF1 | One solver, one typed reply to a basic P* prompt, checked by the task checker. | **Full.** Offline tests; live accepted 2026-11-06 (before typed output). | **Full.** Offline accepted, wrong total rejected (`CERTIFICATE`); live accepted 2026-11-13 with strict structured output. |
| WF2 | WF1 plus the full slot catalogue; keeps every operad candidate and DDC move the reply emits. | **Full.** Live accepted 2026-11-06 (schema then sent as system text). | **Full.** Offline accepted and rejected. Live 2026-11-13: the relay admitted the typed turn; the host rejected the model's operad structure (`WF2_OPERAD_STRUCTURE`, $0.00077). |
| WF3 | One bounded mining call, screened and frozen as an attachment, then one solver. | **Partial.** Live run 2026-11-06 refused at its 1,300-token solver limit. | **Full.** Offline accepted (2 scripted calls); bad mining is refused after the miner runs (1 call) and before any solver. Live 2026-11-13: miner and solver both admitted; the solver's total was right (38) but its `$ref`'d slot objects came back as strings, so the host rejected it (`TASK_ENVELOPE`). DeepSeek's strict mode does not appear to enforce schemas reached through `$ref`. |
| WF4 | One miner, five concurrent solvers, deterministic selection, LGGR global check. | **Full.** Live accepted 2026-11-06. | **Full.** Offline accepted (6 scripted calls, 5 concurrent); unanimous wrong answers give `TYPED_REFUSAL`, Δ = -1. Live accepted 2026-11-13: six typed calls, LGGR `ZeroDefectResidual`. |
| WF5 | Checked full-seed packet rewrite, then the WF4 structure over the rewritten seed. | **Partial.** Live miner refused on strict schema 2026-11-06. | **Full.** Offline accepted and rejected; the rewrite is parsed by the native MSS-N tower. Live accepted 2026-11-13: six typed calls, LGGR `ZeroDefectResidual`. |

The PFP column's live results predate typed output; the typed code has run live
only through this repository's relay (2026-11-13). In PFP it is covered by 590
offline tests.

**Typed turns and the relay.** Every WF1-WF5 call sends its prepared turn's exact
response schema as strict `json_schema` (`workflow_tasks.typed_response_format`).
Woland's provider codec (`provider_response_schema`) projects it for the provider
and lifts the answer's `$defs` to the envelope root, so its `#/$defs/...`
references still resolve after `$id` is dropped.

The provider relay (`omega_woland::providers::transport`) sends a POST only when it
can account for every instruction the provider will see:

- **Shape.** The conversation is system text, then exactly one user message, with
  nothing after it. That means OpenAI-compatible `messages` holding system messages
  then one user message, or an Anthropic top-level `system` with one user message.
  A second user turn, an assistant prefill, any other role, non-text content, and
  top-level text such as `tools`, `functions`, `prompt`, `instructions` or
  `plugins` are refused.
- **Envelope.** The user message is a PFP envelope whose `input_sha256` the relay
  recomputes. Two forms are admitted. The first is the six-field envelope with
  `answer_schema` inside it (WF1 uses this). The second is a typed envelope of five
  fields: Woland hands the relay the declared answer schema next to the request
  (`pfp_answer_schema`, never sent), and the relay recomputes the digest with it.
- **Typed output.** A typed envelope's structured output must be the closed
  response envelope, binding the same `task_id`, `attempt_id` and `input_sha256`
  as string constants and carrying the declared answer schema or Woland's
  provider projection of it. A six-field envelope sent with a separate declaration
  must carry that same schema, so the digest and the wire check have one source.
  References are compared by what they resolve to: the relay builds the only
  admissible forms from the declared schema, either the answer as declared or
  projected, or its `$defs` lifted to the envelope root with its `$id` dropped. It
  compares the root `$defs` whole, so no root definition can retype an answer. A
  reference other than a local `#/$defs/...` one, a dynamic reference, an anchor,
  or a reference under a nested `$id` is refused. A nested `$id` with no reference
  under it changes nothing and is admitted (WF2 labels its task result that way). It must also be enforced by the provider: OpenAI
  `json_schema` with `strict: true`, plus `provider.require_parameters: true` on a
  routed provider such as OpenRouter, or Anthropic `output_config.format`. A schema
  that is only declared is refused.
- **Custody.** After the envelope the user message may carry only bounded repair
  guidance (at most 8 KiB). The system text and guidance are not judged, but the
  relay returns their SHA-256 with the user text's as `pfp_custody` beside
  `pfp_binding`. So the claim is exact: the envelope is verified, and every other
  instruction the provider sees is bound by digest.

A zero-spend probe through the real relay (each POST pointed at a closed local port)
admits the first call of every workflow, and the live runs above admitted every
miner and solver call.

## WF6-WF49, WF51, and WF55-WF57: workflow families

Each family has a host check, at least one positive fixture and at least one
adversarial fixture. Proposers are fixture replies; a live proposer can be
passed to `family.execute(..., proposer=...)`, but no live campaign has been
run in either repository, so none of these is fully implemented.

Forty-one families (`WF6, WF7, WF8, WF9, WF10, WF11, WF12, WF13, WF15, WF16, WF17, WF18, WF20, WF21, WF22, WF23, WF24, WF25, WF26, WF27, WF28, WF29, WF30, WF31, WF32, WF33, WF34, WF35, WF36, WF37, WF38, WF39, WF40, WF42, WF43, WF44, WF45, WF46, WF47, WF48, WF49`) run as `HostedFamily` delegates through the Rust `pfp_operad family` kernel (`next` / `judge`), including all twenty-two Layers 4-8 R4 target families (`WF6, WF8, WF12, WF15, WF16, WF17, WF18, WF21, WF22, WF23, WF28, WF29, WF34, WF35, WF36, WF37, WF39, WF42, WF43, WF44, WF48, WF49`) verified over 9,400 randomized and adversarial parity cases, while `WF55`, `WF56`, and `WF57` execute against `pfp_operad` (`trial`, `run`, `repair`) and the four immune/exclusion ledger families (`WF14, WF19, WF41, WF51`) run on the anomalon engines (`omega_engine_epistemic_immune_system`, `omega_engine_prompt_civilization`, `omega_engine_operads`, `pfp_immune`).

| WF | Name | Layer | Builds on | What it does | Fixtures | PFP | Anomalon |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| WF6 | Dialect sweep | 4 | WF5 | Pose each item in k query-preserving dialects; one checker grades every reply. | 5 | Partial | Partial |
| WF7 | Typed refusal | 1 | WF1 | Solve A x = b exactly, or refuse with the code the rank test predicts. | 6 | Partial | Partial |
| WF8 | Staged sealed packets | 4 | WF2, WF5 | Run declared stages; seal each packet before the next stage reads it. | 5 | Partial | Partial |
| WF9 | Bounded check-and-repair | 2 | WF2 | Check, return only the typed residual, allow at most L repairs. | 3 | Partial | Partial |
| WF10 | Local-to-global obstruction certificate | 3 | WF4, WF9 | Glue local sections of an edge cochain, or certify the obstruction. | 6 | Partial | Partial |
| WF11 | Dual-certificate synthesis | 3 | WF3, WF9 | Certify an LP optimum with an exact dual, or infeasibility with a Farkas vector. | 6 | Partial | Partial |
| WF12 | Mechanism-control arms | 5 | WF6, WF3 | Run a mechanism arm against matched null and random controls. | 4 | Partial | Partial |
| WF13 | Exact-domain capsule battery | 2 | WF1, WF7 | Run exact-domain capsules, each judged by its own registered checker. | 5 | Partial | Partial |
| WF14 | Immune failure classification | 6 | WF7, WF12 | Classify refused runs into epitopes; admit detector rules only on two signals. | 5 | Partial | Partial |
| WF15 | Adversary tribunal | 7 | WF4, WF14 | Prosecutor and defender commit before reveal; only the model check rules. | 4 | Partial | Partial |
| WF16 | Substrate crosswalk | 4 | WF5, WF10 | Map one task between two substrates; require the same verdict in both. | 5 | Partial | Partial |
| WF17 | Witnessed-difference programme | 4 | WF10, WF11 | A difference needs a separating formula; an equivalence needs a bisimulation. | 5 | Partial | Partial |
| WF18 | Dossier replay campaign | 6 | WF6, WF12 | Replay a frozen dossier with zero model calls; every grade must reproduce. | 5 | Partial | Partial |
| WF19 | Failure-derived rule transfer | 7 | WF12, WF14 | Rules from training failures are admitted only if they transfer to held-out tasks. | 6 | Partial | Partial |
| WF20 | Derivation loop with lift grants | 8 | WF9, WF10, WF19 | WF9's repair loop with structural lift grants when the defect stalls. | 4 | Partial | Partial |
| WF21 | Structural prompt rewriting | 4 | WF5 | Rewrite only outside protected fences, then solve the rewritten prompt. | 5 | Partial | Partial |
| WF22 | Certified cost ladder | 7 | WF6, WF8, WF18 | Escalate from cheap to expensive arms only after a host refusal, on one budget. | 4 | Partial | Partial |
| WF23 | Judge-packet custody audit | 4 | WF11 | Audit file hashes, answer-free participant bytes, sealed checker and tags. | 7 | Partial | Partial |
| WF24 | Pinned-token operational scratchpad | 2 | WF2 | Loop holonomy with pinned edge tokens, an exact scratchpad and two checkers. | 5 | Partial | Partial |
| WF25 | Hierarchical decimation | 3 | WF24 | Decimate a cochain graph without changing any cycle residual. | 4 | Partial | Partial |
| WF26 | Multi-round antibody dialogue | 7 | WF9, WF14 | Each classified failure becomes a typed negative constraint for later rounds. | 3 | Partial | Partial |
| WF27 | Hinted retraction with a stationary-loop detector | 3 | WF9 | WF9 with answer-free structural hints and a stationary-loop stop. | 6 | Partial | Partial |
| WF28 | Eight-role audit dialogue | 8 | WF15 | Eight roles in fixed order repair a potential; only the host defect decides. | 4 | Partial | Partial |
| WF29 | Checker synthesis scored by mutation kill rate | 4 | WF11 | Score a checker by mutation kill rate after it passes every valid case. | 4 | Partial | Partial |
| WF30 | Constraint-forcing anti-recitation | 1 | WF1 | A sorting network under constraints a memorised network breaks. | 3 | Partial | Partial |
| WF31 | Multi-agent tournament with held-out cross-validation | 1 | WF1 | Proposers fit a public share; the host scores a sealed held-out share. | 3 | Partial | Partial |
| WF32 | Claim-scoped receipt | 2 | WF1, WF2 | Admit each atomic claim only through its own checker and evidence digest. | 9 | Partial | Partial |
| WF33 | Recursive re-entry with shared fuel | 9 | WF9, WF20 | Split a repair into child derivations sharing one fuel counter and budget. | 5 | Partial | Partial |
| WF34 | Future-faithful compression and bounded context | 8 | WF8, WF22 | Compress a repair history to root, champion, two attempts and evidence refs. | 5 | Partial | Partial |
| WF35 | Proposal-channel comparison | 6 | WF6, WF12 | Compare channels under one fixed check; acceptance depends only on reply bytes. | 5 | Partial | Partial |
| WF36 | Guarded staged slot materialisation | 5 | WF8 | Stage 1 fills typed cochain slots; a guard with one retry gates stage 2. | 7 | Partial | Partial |
| WF37 | Evidence-bound harness evolution | 8 | WF19, WF22 | Replace the harness only on untainted, Pareto-front, confirmed evidence. | 5 | Partial | Partial |
| WF38 | Diagnostic-trace proposal selection | 3 | WF9 | Rank repairs by the host's own defect recomputation, never the model's score. | 3 | Partial | Partial |
| WF39 | Authority firewall gate | 5 | WF1, WF23 | Accept a reply only when every guard in the vector passes. | 7 | Partial | Partial |
| WF40 | Restart boundary after exhausted repair | 9 | WF9, WF20 | After repair ends with a positive residual, take the boundary action the cochain admits. | 7 | Partial | Partial |
| WF41 | Detector adequacy and two-signal admission | 7 | WF14 | Admit a detector only with a complete calibration record and two signals. | 6 | Partial | Partial |
| WF42 | Reasoning-trace validation | 5 | WF10, WF21 | Extract a claim graph from a trace and certify it or its obstruction. | 6 | Partial | Partial |
| WF43 | Gate-honesty and answer-free leak audit | 5 | WF23 | Replay answer-free probes; refuse a gate that lets one pass. | 6 | Partial | Partial |
| WF44 | Exact certificate presets | 4 | WF11, WF10 | Type-check a certificate against a registered exact schema, then evaluate. | 8 | Partial | Partial |
| WF45 | Finite terminal selector and plenitude test | 2 | WF7 | Select within a finite family, or name why no unique selection exists. | 6 | Partial | Partial |
| WF46 | Boundary sufficiency and gluing diagnostic | 3 | WF4 | Test whether boundary packets between patch agents decide global consistency. | 4 | Partial | Partial |
| WF47 | Resumable bounded frontier search | 3 | WF9 | Bounded sign-gauge search in deterministic, resumable batches under one ledger. | 5 | Partial | Partial |
| WF48 | Commit-reveal with a hostile mutation gate | 5 | WF11, WF23 | Commit before reveal; two checkers must kill every mutant. | 5 | Partial | Partial |
| WF49 | Query-preservation stage and mode campaign | 8 | WF8, WF22 | Staged sealed packets through mode lanes; a stage passes only if the query is unchanged. | 4 | Partial | Partial |
| WF51 | Exclusion hypotheses with cheapest falsifiers | 7 | WF14, WF31 | Treat every "don't search here" as a hypothesis and spend tests where models disagree. | 8 | Partial | Partial |
| WF55 | Failure ledger with trial-gated rules | 7 | WF1, WF14 | Admit failure-ledger detector rules only after a host-judged trial on held-out cases. | 9 | Partial | Partial |
| WF56 | Host-run operad candidates | 2 | WF2 | Run candidate operad operation bodies inside the Rust `pfp_operad` host against a host judge. | 10 | Partial | Partial |
| WF57 | Host-tested patch repair | 3 | WF9, WF56 | Apply bounded file patches on an isolated working copy and accept only when `pfp_operad repair` passes. | 14 | Partial | Partial |

All 266 family fixtures (48 families) give their expected verdict in both repositories
(`python -m pfp_core.workflow_families check-all` in PFP,
`python -m omega_engine_pfp.workflows.families check-all` here).

## WF52-WF54: offline benchmark and intervention controls

| WF | What it does | Cases | Anomalon |
| --- | --- | ---: | --- |
| WF52 | Exact rational characteristic polynomial wire check, canonical seed-prompt digest check, and six support falsifiers (`wf52_offline/controls.py`). | 6 | **Partial.** Offline controls run under `woland pfp-workflows run WF52` with zero API spend. |
| WF53 | Regulated EIS/PCIV arm vs. injection, thymus conflicting-skill screening, lineage taint propagation, and jailed sealed scenario grading (`wf53_offline/controls.py`). | 5 | **Partial.** Offline controls run under `woland pfp-workflows run WF53` with zero API spend. |
| WF54 | Five-seam LLM intervention controls: sampling quotient/certificate-first, token-trie receipt check, C006 scratchpad + Treg loop stop, two-signal attention gate, and receipt-to-weight triple extraction with 7 contamination refusals (`wf54_offline/controls.py`). | 10 | **Partial.** Offline controls run under `woland pfp-workflows run WF54` with zero API spend. |

## WF50

| WF | What it does | PFP | Anomalon |
| --- | --- | --- | --- |
| WF50 | Repo hygiene: survey names that break the snake_case rule, rename them and fix every reference, delete junk, refresh workflow docs, write a gap report. | **Partial.** On `main` since PR #75 (`90228464`); `hygiene.py survey/apply/residue/rebaseline` and 3 tests pass. Its agent stages (survey, review, execute) are a plan in `workflow.js`, not a recorded run. | **Not ported.** It edits the PFP repository itself and has no subject here. |

## Owners in anomalon

| Concern | Owner |
| --- | --- |
| Task envelope, ingress, P* assembly, task turn | `omega_engine_pfp` (`use_cases/pfp_prompt.py`, `infrastructure/task_turn.py`) |
| Estimated budget and accounting | `omega_engine_pfp/infrastructure/estimated_gateway.py` |
| Provider gateway, relay, LGGR adapter, native budget | `omega_engine_woland` (`infrastructure/providers`, `infrastructure/lggr_adapter.py`) and the Rust `omega_woland` crate |
| MSS-N tower grammar (WF5 rewrite) | `omega_engine_pfp/domain/bounded_contexts/mathematics/tower`, decided natively |
| Operad kernel, `HostedFamily` host, and WF55-WF57 (`pfp_operad`) | `omega_engine/crates_rs/pfp_operads` and `omega_engine_pfp/workflows/operad_host.py` |
| Thymus, danger signals, safe patterns, clonal selection (`pfp_immune`) | `omega_engine_epistemic_immune_system`, `omega_engine/crates_rs/pfp_immune`, and `omega_engine_pfp/workflows/families/immune_host.py` |
| Fenced mutation, lineage, reserves | `omega_engine_prompt_civilization`, through the native host |
| Colour signatures | `omega_engine_operads` |
| Cross-repo convergence manifest and SHA-256 verifier | `omega_engine_pfp/convergence` (`convergence_manifest.json`, `verify.py`) |
| Listing and offline runs of WF1-WF49 and WF51-WF57 | `omega_engine_woland/use_cases/pfp_workflows.py` |

## How the code got here

`omega_engine_pfp/workflows` is a copy of the PFP workflow code at `bf3fbf7387eaf2da46cba1a5e0bc78887ed7b7f6` with import names
mapped onto the anomalon engines (`pfp` -> `omega_engine_pfp`, `adversary` ->
`omega_engine_woland`, `eis`, `pciv`, `operads`, `operations` -> their
`omega_engine_*` owners). Four PFP modules moved inside anomalon and are mapped
by path: `domain/contracts/pfp_runtime.py`, `domain/tower/`, `infrastructure/operad_host.py`, and the three
`infrastructure/workflow_*` modules, which live beside the runners here.

Deliberate adaptations in `port_from_pfp.py`:

- WF5 omits `domain/tower/golden_corpus.py`; anomalon's grammar decides parsing natively.
- PFP's test that the native budget is optional is omitted; here the native budget is the Woland host seam.
- `llm_mechanisms.py` guards optional `torch` imports behind a zero-dependency stub so offline controls run without open-weight tensor packages.
- WF53's `industry_stack` skill fixtures are stored as lowercase `.txt` package data and materialized into a temporary directory at load time so poisoned benchmark fixtures are never scanned as live repository skills, and `sandbox.py` pre-imports `decimal` before arming `sys.addaudithook` for Python 3.11 `namedtuple` bootstrap compatibility.

No run evidence, results, pilots or papers were copied. To re-sync, export the
PFP sources at a commit and run
`python omega_engine_pfp/workflows/port_from_pfp.py EXPORT . COMMIT`; a test
fails if a ported file no longer matches `SOURCE.json`.
