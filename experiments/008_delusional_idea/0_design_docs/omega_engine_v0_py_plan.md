# Plan: `omega_engine_v0.py`, a round engine where models argue and a host checks

AuthorityEffect: None. Nothing here has been run or changed yet. This is a plan.

## Goal

Build a driver that runs one research round as a staged argument between several
models (OpenRouter and NVIDIA free tiers first, other models by your choice). You
supply the user prompt plus any new operads and antibodies. The engine runs the
stages by itself and ends with a consolidator call that writes the **next round's
YAML prompt**, with the new operads and antibodies inlined. Round by round the
record should end one of two ways: a candidate that survives host checks, or a
recorded failure showing where the models stopped improving.

## What I read, and what I take from each

| Source | What it shows | What I reuse |
| --- | --- | --- |
| `SymbolGame.lean` (header, `ReplayResult`, `Terms`, `DemandRewrite`) | A model proposal supplies a candidate; replay checks it. Statements are bound to explicit terms. | Rule: **no model verdict counts. Only host replay does.** |
| `GrammarRewriting.lean`, `rewriting_strategies_gen_wire.md` | Presentation (`supply`) is not admission (`admit_*`). Responses are candidate deltas folded into a regime state. Tied minimal candidates mean branch, not pick. | The round state is a typed record. A candidate becomes state only through an explicit admit step. Ties branch. |
| `yaml/stages/` (controller, 11 stages) | 5 model turns, 6 host turns. Each stage lists `requires`. Retry limit is 3. A model never certifies itself. Stage 11 plans the next seed only when the receipt is `diagnostic_only`. | Stage graph and seat names. Stage 11 is the model for the consolidator. |
| `prompts/finite_qm/workflow.yaml` | P0 mine, P1 derive, P2 host verify (gates G1–G5), P3 repair with bounded failure codes only, P4 challenge, P5 record. | Round skeleton. Repair sees only failure classes, never the expected answer. |
| `prompts/REPR_README.md` and `template_repr_*` | Eight prompt wire forms with measured token cost and validation rate. | Later step: pick the wire form per stage by measurement. |
| `the_master_and_margarita/` (22 seats, `retinue_schedules.yaml`, presets) | Seats, blind versus chain review, quorum rules, tiered model presets. | Seat names. A **blind** schedule so models do not herd. |
| `src/omega_engine_v0/roles/` (researcher, opposer, developer, reviewer, woland) | Separate passes. The opposer returns numbered Keep or Reject. Woland closes with `DISPOSITION`. | Debate protocol and the opposition format. |
| `experiments/nvidia/llm_call.py`, `nvidia.py` | Free-first model registry, keys from `.env`, published max tokens enforced, `--allow-paid` gate, `--resume`. | The provider layer. I will import it, not copy it. |
| `experiments/008_delusional_idea/round_005/` (made earlier) | Split prompts and `crucible_test.py` with 16 passing tests. | Host verify stage, and the Stage 1 / 3 / 4 prompt templates. |

## Architecture (target, reached over Steps 0–10)

```mermaid
flowchart TD
    U["User prompt + new operads + antibodies"] --> S["Round state (YAML)"]
    S --> G["Constructor models (no antibodies)"]
    G --> H["Host harness (code, not an LLM)"]
    H --> O["Opposer models (blind, 3-5 inlined antibodies)"]
    O --> M["Mutator (non-retreat)"]
    M --> H
    H --> W["Woland adjudicator: ACCEPT / REJECT per candidate"]
    W --> C["Consolidator: writes next-round YAML prompt"]
    C --> V["Host YAML round-trip + antibody-definition check"]
    V --> S2["Round N+1 state"]
```

Roles are the PFP seats: Begemot constructs, Koroviev audits, Margarita opposes,
Woland adjudicates, and the host verifies. Which model sits in which seat is
config, not code.

---

## Step 0 (minimal first step): one dry-runnable round

**Aim:** the smallest thing that proves the plumbing, with no network required.

#### [NEW] `experiments/nvidia/omega_engine_v0.py` (single file, standard library only)

- `Seat` records: name, model registry id, prompt file.
- `run_round(round_dir, seats, provider)` runs 4 calls in order:
  1. constructor (prompt from `round_005/stage1_generator.md`),
  2. host harness (calls `round_005/crucible_test.py` through `extract` then `run`),
  3. opposer (`stage3_critic.md`) with the harness receipt inlined,
  4. consolidator, which writes `next_round.yaml`.
- `provider` is an interface. Two implementations: `FakeProvider` (canned replies, used by tests) and `LlmCallProvider`, which wraps `llm_call.call` and refuses non-`free` models unless `--allow-paid`.
- Everything is written to `round_dir/`: raw replies byte for byte, `harness_receipt.json`, `next_round.yaml`, and `round_receipt.json` (model ids, usage, SHA-256 of each file).
- Default is `--dry-run`: it prints the four assembled prompts and sends nothing.
- A host check: `next_round.yaml` must pass `crucible_test.py check-yaml` and contain each required key. Failure ends the round with a typed refusal, never a silent repair.

#### [NEW] `experiments/nvidia/tests/test_omega_engine_v0.py`

- Fake-provider round runs end to end and writes all artifacts.
- The consolidator output with broken YAML gives a refusal terminal.
- A metered model without `--allow-paid` is refused before any call.
- Raw replies are preserved unmodified.

**Exit criterion:** the tests pass offline, and `--dry-run` on the Round 005 crucible prints the four prompts. One optional live round on a single free model happens only if you say so.

**Not claimed at Step 0:** any research result, any debate between models, or any judgement of model quality.

---

## Later stages (each is its own reviewable slice)

| # | Stage | What is added | Check that it worked |
| --- | --- | --- | --- |
| 1 | **State files** | `state.yaml` per round: operons, dead ends, antibody definitions (text, never bare IDs), portfolio slots, budget. Schema and loader. | Round-trip test. A bare `ABxxx` reference without a definition fails. |
| 2 | **Stage graph from YAML** | Read `requires` and `executor` (model or host) from a stage file shaped like `controller.yaml`. Host stages are code, and a model cannot be assigned to one. | Graph test like `test_stage_dependency_graph.py`. A stage with a missing dependency is refused. |
| 3 | **Opposition and adjudication** | Two or more opposers, blind view, numbered Keep or Reject (v0 `02-opposer` format). Woland closes with a typed `DISPOSITION`. A Reject needs a runnable counter-witness that the host replays. | An opposer's assertion with no witness has no effect on the result. |
| 4 | **Consolidator and next-round YAML** | Consolidator proposes operons, dead ends and antibodies. The host validates them: parse, definitions present, at most N inlined antibodies per stage, no duplicate of an existing dead end. | Fuzz test on malformed consolidator output. |
| 5 | **Round loop and terminals** | Multi-round controller with budget, retry limit 3, and terminals borrowed from stage 9 and 10 (`VERIFIED`, `OPEN_OBSTRUCTION`, `DIAGNOSTIC_ONLY`, `STALLED`). Stall rule: no new checked operon and no portfolio change over K rounds. | Replay from the saved receipts reproduces the same terminal. |
| 6 | **Host verifiers per crucible** | Plug-in checkers beyond `crucible_test.py`: exact rational/algebraic checks, Lean replay where a statement is formal. | Each checker has negative controls, as the round_005 tests do. |
| 7 | **Archive, mutagens, sanctuary** | 3-slot portfolio (alien wildcard, coupler, boundary anchor). Mutagen list per round. A new idea gets a 2-round sanctuary before the full antibody set applies. | A seeded idea that fails an antibody at round 1 survives to round 3 in the sanctuary and is then judged. |
| 8 | **Model roster and routing** | Per-seat model assignment through presets (as in `retinue_presets.yaml`). Free-tier fallback, rate-limit backoff, per-call cost ledger, empty-content (hidden reasoning) detection. | Provider-failure tests with the fake provider. Optional live smoke test. |
| 9 | **Ablation of the engine itself** | Same crucible, same models: monolithic prompt versus the split round. Fixed external scoring. At least 3 seeds per arm. | A table of host-checked outcomes with counts. This is the first real test of the "immune-separated" claim. |
| 10 | **Atlas, receipts and a Rust gate** | Round receipts bound to the atlas claim ledger. Port the terminal and disposition gate to a tested Rust crate, since prose and Python are not enforcement here. | `cargo test` on the crate. Atlas card check. |

I suggest we implement Step 0, review its output, and then choose the order of
Steps 1–4, since 3 and 4 carry most of the design risk.

---

## Claim discipline for what this can show

- **Supports:** whether a staged, host-checked loop yields checked candidates, or stalls, for the models and budget used.
- **Does not support:** a statement about what LLMs in general can or cannot do, or about the physics a candidate describes. A stall across several free models shows no improvement under this setup. It does not show a limit.
- **Narrowest defensible claim for the "L2 ceiling" question:** "under these prompts, these models, and this budget, no checked improvement appeared in K rounds."
- **Next test needed:** Step 9, because without it we cannot tell whether the split design or the harness is responsible for any gain.

## Model roster (from you, 2026-12-24)

Keys are in `.env`. The engine will read the roster from a `roster.yaml`, not from code. It will never print keys.

| Provider | Free (default) | Paid (needs `--allow-paid`) |
| --- | --- | --- |
| OpenRouter | `recursive/flint-v1.1:free`, `particle-ai/particle-1:free`, `nvidia/nemotron-3-ultra-550b-a55b:free`, `nvidia/nemotron-3.5-super-vl:free`, `prime-intellect/intellect-4:free` | `upstage/solar-pro-4-contributor`, `qwen/qwen4-35b-a3b`, `tencent/hy4.1-flash`, `deepseek/deepseek-v4.1-flash-1214`, `mistralai/mistral-5-flash` |
| NVIDIA | `poolside/laguna-xs-2.1`, `minimaxai/minimax-m3.1-flash`, `nvidia/nemotron-3.5-super-vl:free`, `nvidia/nemotron-3-ultra-550b-a55b:free`, `z-ai/glm-5.3-flash` | none listed |
| Gemini | `gemini-4-hydrogen`, `gemini-3.8-flash` | none listed |
| Cohere | none | `command-a-plus-05-2026`, `command-a-reasoning-08-2025`, `north-mini-code-1.0` |

Gaps against the existing code, to fix in Step 0 and Step 8:

- `llm_call.REGISTRY` lacks `prime-intellect/intellect-4:free`, `upstage/solar-pro-4-contributor`, `qwen/qwen4-35b-a3b` and `mistralai/mistral-5-flash`. It lists `tencent/hy4-flash` where you wrote `hy4.1-flash`. `nvidia.py` lacks some of these as well. The roster file becomes the single source, and I add the missing rows to it, not to the old registry.
- `llm_call.call` refuses any `max_tokens` other than the provider's published maximum, and it queries `/models` on every call. The engine will cache that lookup per round.
- `GLM-FLASH` is capped at 1024 output tokens in `nvidia.py`. I will give it only short seats (adjudicator verdicts), not constructor or consolidator seats.
- Seats should span different model families, so that debaters do not share one training lineage. Default seat map for Step 0: constructor `nemotron-3-ultra` (NVIDIA), opposer `flint-v1.1` (OpenRouter), consolidator `gemini-4-hydrogen`. A different family for the consolidator than for the constructor is the default.

## Open questions

> [!IMPORTANT]
>
> 1. **Answered:** keys are in `.env`, and the roster is above. Still open: may the consolidator also be a debater? Default in this plan: no, a different model family.
> 2. **File home.** I propose `experiments/nvidia/omega_engine_v0.py`. `src/omega_engine_v0` is already a Rust crate with `roles/*.md`, so a Python file there would collide. Is the experiments location fine for now?
> 3. **First crucible.** Use the Round 005 coupled two-path clock, or a different target for the first live round?
> 4. **Live calls.** Step 0 stays offline. Do you approve a single live free-tier round after it, and a cap on calls per round (I would start at 4)?
> 5. **Host stage authority.** Should the consolidator's proposed antibodies need your sign-off before entering the next round's YAML, or only host validation?

## Verification plan

- **Step 0 automated:** `python -m pytest experiments/nvidia/tests/test_omega_engine_v0.py -q` (targeted, one file), plus the existing `python -m pytest experiments/008_delusional_idea/round_005/tests -q` to confirm the harness is unchanged.
- **Step 0 manual:** `python experiments/nvidia/omega_engine_v0.py --round-dir <dir> --dry-run`, and read the four prompts for leaked antibodies in the constructor prompt.
- No full test sweeps, per the repository rule.
