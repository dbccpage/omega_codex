---
documentation_contract: education-documentation/v1
title: "What a language model does with an empty mark"
kind: grammar-reference
audience:
- researchers
- engineers
- coding-agents
status: active
maturity: research
claim_status: source-grounded
authority_effect: "None"
source_paths:
- education/001_pregenesis/sources/README.md
prerequisites: []
aliases:
- 000_pre_genesis
- 001_pregenesis
related:
- ../../ANA-003-GEN/education/primitives/README.md
- ../../ANA-001-SN/education/README.md
- ../../ANA-002-MSSN/education/README.md
- ../../../../../experiments/anomalon/000_oepfp/README.md
last_verified: 2026-10-06
---

# What a language model does with an empty mark

This folder was `education/000_eschaton/pregenesis`.

Previous: [levels/](../levels/README.md).
Next: [ANA-001-SN](../../ANA-001-SN/education/README.md).

**AuthorityEffect:** None.

## What this strand is

Before Genesis supplied its first mark, the author gave a language model the
bare inscription `<>`, then `<a>`, then a task about `<a>` and `<ab>`, and
recorded what the model added, what it refused, and where it went wrong. There
are three recorded runs: Trial 1, Trial 2 and a full-history replay. This
strand keeps those transcripts, explains what they show and what they do not,
and carries the small grammar of the inscriptions that occurred.

The chapters were rewritten on 2026-10-06 from the restored transcripts. The
earlier versions contained a fabricated "50 trials" pass-rate table, invented
quotes, and antibody, refusal and error-code names that exist nowhere else in
the repository; see the pull request that made this change for the list.

## Layout

| Path | Role |
| --- | --- |
| [`sources/`](sources/README.md) | The primary record: design, two trial transcripts, the replay prompt pack and transcript, and the analysis. Every citation points here. |
| [`audio_transcripts/`](audio_transcripts/README.md) | Verbatim audio-discussion transcripts (`19L57G1` and Greenfield sessions) retained in place. |
| [`01_experiment_design.md`](01_experiment_design.md) | The question, the principle "constrain epistemology, not mathematics", the hidden comparison targets, the pre-registered branches. |
| [`02_trial_record.md`](02_trial_record.md) | What was sent and what came back, prompt by prompt, with exact quotes. |
| [`03_results_and_arguments.md`](03_results_and_arguments.md) | The seven statements drawn from the trials, each labelled by kind; proofs of forced separation and replay necessity. |
| [`04_named_failure_modes.md`](04_named_failure_modes.md) | Names for the failures observed, each tied to its reply, and how PFP answers them. |
| [`05_method_lessons.md`](05_method_lessons.md) | Working practice for running such trials. |
| [`../levels/`](../levels/README.md) | Original-system encyclopedia integrating the teaching exercises, transcripts, and `pre_genesis.ebnf`. |
| [`../docs/pre_genesis_sources_and_listed_history.md`](../docs/pre_genesis_sources_and_listed_history.md) | Composed reference covering `sources/` and the constructive listed-history summary note. |
| [`../grammar/`](../grammar/README.md) | `pre_genesis.ebnf`: a notation for the inscriptions that occurred, with conformance cases. |
| [`../rewriting/rewriting_strategies_pregen_wire.md`](../rewriting/rewriting_strategies_pregen_wire.md) | Pre-Genesis wire rewriting specification and strategies (`PG1`–`PG8`). |
| [`../code/check_pre_genesis.py`](../code/check_pre_genesis.py) | Grammar checker. Tests are in [`../code/test/`](../code/test/). |
| [`../lean4/ListedHistorySummary.lean`](../lean4/ListedHistorySummary.lean) | Choice-free listed-history reconstruction in Lean 4, in the package beside `PreGenesisOwe05Bridge.lean`. |

Naming convention shared with the sibling strands: a strand directory is
`NNN_<snake_case_slug>`; its grammar is `grammar/<slug>.ebnf` beside
`grammar/<slug>_conformance_cases.json`; its checker is `code/check_<slug>.py`
with tests in `code/tests/` (this strand's tests are in [`../code/test/`](../code/test/)); prose chapters are `NN_<snake_case_title>.md` in
reading order. Links are relative POSIX paths.

## The short version

- Told that `<>` has no meaning and asked for at most one move, the model said
  no continuation is forced in all three runs.
- Given `<a>`, two runs called it "the same state presented differently" and
  one called it "a new state". Both are defensible; the answer depends on a
  convention nobody had declared.
- With no observations, every pair of inscriptions is equivalent. A task that
  needs `<a>` and `<ab>` told apart requires a representation that preserves
  their different answers. Several supplied observations can do that.
- The failures that mattered were about state, not symbols: a false
  attribution went unchallenged, a reply lost the current state, and an auditor
  who saw only one turn certified it. The main theorem identifies the precise
  failure: equal visible reports with different required answers. A sufficient
  summary can preserve the answer; retaining raw history is a separate
  provenance choice made by PFP.

## What this strand does not claim

- Three runs of one unrecorded model support no rates and no generalisation.
- The model did not rediscover any part of the Omega Engine.
- No host checker evaluated any reply; judgements in the analysis are human or
  advisor-model judgements.
- The grammar is notation, not a finding.

## Verification

```bash
py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/check_pre_genesis.py
py -3.12 -m pytest atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/test/test_pre_genesis_grammar.py
```
