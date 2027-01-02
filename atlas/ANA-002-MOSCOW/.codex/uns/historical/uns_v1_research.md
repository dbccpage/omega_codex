# UNS V1

I reviewed the sample and kept the parts that create both narrative pull and research value:

- the **verdict + why** is the plot;
- **Koroviev’s counterexample** is the twist;
- **compilation and safety gates** are the stakes;
- **antibody synthesis** is the series arc;
- **motif mining and Abadonna’s next-run fixes** are the cliffhanger;
- **SBE matrices, model selection, and failure modes** are the research instrument.

The main change: the old template is a complete lab notebook with no front door. UNS v1 gives every reader a front door, then lets researchers open the lab notebook only where they need it.

| Decision | What | Why |
| --- | --- | --- |
| **Keep** | Verdict, epistemic value, failure modes, Koroviev’s fatal flaw, compilation gate, Margarita veto, Intern integrity, Abadonna next-run fixes | These are the story’s stakes and the researcher’s proof |
| **Keep but move** | Full prompt, full candidate code, full SBE matrices, full critiques, all-time motif tables | Research gold, but they drown the plot |
| **Add** | Story card, reading paths, “one idea,” researcher dashboard, researcher view per beat, jargon decoder, myth vs. reality, open question, Evidence Locker | Makes it fun, teachable, and non-overwhelming |
| **Rename** | Acts → Beats, with old act names in parentheses | Narrative momentum without losing continuity |

```markdown
---
title: "{{STORY_TITLE}}"
file_name: "uns_{{YYYYMMDD}}_{{HHMMSS}}_{{SHORTID}}.md"
file_location: "~/anomalon_kernel/.intelligence/.narratives/"
status: "{{STATUS}}"
invariance_level: "{{TIER}}"
logic_system: "{{LOGIC_SYSTEM}}"
substrate: Markdown
version: 1
template_version: uns-v1
run_id: "{{RUN_ID}}"
timestamp: "{{TIMESTAMP}}"
verdict: "{{VERDICT}}"
epistemic_value: {{EPISTEMIC_VALUE}}
quality: {{QUALITY}}
reading_time: "{{N}} min"
audience: [curious-human, researcher, operator]
content_hash: "{{CONTENT_HASH}}"
---

<!--
UNS v1 contract
1. The first screen must be readable by a smart person with no domain jargon.
2. Every beat starts with a one-sentence takeaway.
3. Raw evidence goes in the Evidence Locker. The main story never dumps logs.
4. Researcher view is collapsible, but mandatory in every beat.
5. The story ends with a lesson, an open question, and a next move.
-->

# {{STORY_TITLE}}

> **One-line story:** {{ONE_LINE_STORY}}
>
> **Verdict:** `{{VERDICT}}` · **Epistemic value:** `{{EPISTEMIC_VALUE}}` · **Quality:** `{{QUALITY}}` · **Reading time:** `{{N}} min`

---

## Read this your way

| You have | Read | You will get |
|---|---|---|
| **2 minutes** | [At a glance](#at-a-glance) + [The Lesson](#the-lesson) | The plot and the lesson |
| **10 minutes** | [The 7 Beats](#the-7-beats) | The reasoning without the raw logs |
| **Full audit** | [Evidence Locker](#evidence-locker) | Prompts, code, matrices, JSON, full critiques |

---

## At a glance

| | |
|---|---|
| **The question** | {{QUESTION}} |
| **What the engine tried** | {{WHAT_THE_ENGINE_TRIED}} |
| **Where it cracked** | {{WHERE_IT_CRACKED}} |
| **The verdict** | `{{VERDICT}}` — {{VERDICT_PLAIN}} |
| **The one idea** | {{ONE_IDEA}} |
| **Why it matters** | {{WHY_IT_MATTERS}} |

> **The one idea to remember**
>
> {{ONE_IDEA_CALLOUT}}

<details>
<summary><strong>Researcher dashboard — the numbers that matter</strong></summary>

| Field | Value | Read |
|---|---|---|
| Run ID | `{{RUN_ID}}` | Immutable run key |
| Timestamp | `{{TIMESTAMP}}` | Generation time |
| Model | `{{MODEL}}` | Active generator |
| Begemots | `{{BEGEMOTS}}` | Candidate count |
| Prompt class | `{{PROMPT_CLASS}}` | Input shape |
| Prompt entropy | `{{ENTROPY}}` | Ambiguity |
| Prompt coherence | `{{COHERENCE}}` | Internal consistency |
| Decidability | `{{DECIDABILITY}}` | How forced the answer was |
| Sieve purity | `{{SIEVE_PURITY}}` | Output-state focus |
| L1 obstruction | `{{L1_OBSTRUCTION}}` | Branch health |
| Compilation | `{{COMPILATION_STATUS}}` | Does it build? |
| Safety | `{{SAFETY_STATUS}}` | Margarita gate |
| Integrity | `{{INTEGRITY_SCORE}}` | Pipeline trust |

</details>

<details>
<summary><strong>Who’s who in the engine — optional cast list</strong></summary>

| Character | Role | What to watch for |
|---|---|---|
| **Begemot** | Generates candidate proofs/code | Volume, diversity, and whether any candidate clears the compiler |
| **Koroviev** | Adversarial critic | The fatal flaw, counterexample, and rigor score |
| **Woland** | Structural validator | PASS/FAIL and the corrected proof, if any |
| **Margarita** | Safety auditor | Vetoes: unsafe code, unbounded mutability, I/O, network |
| **Master** | Final verdict | Verdict, epistemic value, quality, failure modes |
| **Intern** | Data-integrity auditor | Missing files, broken traces, integrity score |
| **Abadonna** | Crystallizer | Next-run fixes and the artifact worth keeping |
| **Pontius Pilate** | Compiler tenure review | Does it compile? (No, really.) |

</details>

---

## The 7 Beats

> The old seven acts are still here — but now they are beats in a story, not a dump of logs. Each beat has a human layer and a collapsible researcher layer.

### Beat 1 — The Spark  
*(Act I: The Catalyst & Perception)*

> **In one sentence:** {{BEAT1_TAKEAWAY}}

**What came in.** {{PLAIN_SUMMARY_OF_PROMPT}}

**Why it mattered.** {{WHY_THIS_PROBLEM_MATTERS}}

**The engine’s first read.** {{FIRST_READ_PLAIN}}

<details>
<summary>Researcher view — perception, antibodies, decomposition</summary>

**Prompt excerpt**

```text
{{PROMPT_EXCERPT}}
```

**Perception snapshot**

| Metric | Value | Read |
| --- | --- | --- |
| Prompt class | `{{PROMPT_CLASS}}` | {{PROMPT_CLASS_READ}} |
| Morphism | `{{MORPHISM}}` | {{MORPHISM_READ}} |
| Entropy | `{{ENTROPY}}` | {{ENTROPY_READ}} |
| Coherence | `{{COHERENCE}}` | {{COHERENCE_READ}} |
| Decidability | `{{DECIDABILITY}}` | {{DECIDABILITY_READ}} |
| Hostility | `{{HOSTILITY}}` | {{HOSTILITY_READ}} |
| Status | `{{STATUS}}` | {{STATUS_READ}} |

**Input SBE density matrix — headline**

| Metric | Value |
| --- | --- |
| Purity | `{{INPUT_PURITY}}` |
| Entropy | `{{INPUT_ENTROPY}}` bits |
| L1 coherence | `{{INPUT_L1}}` |
| Non-zero eigenvalues | `{{INPUT_EIGENVALUES}} / 28` |

**Top off-diagonal coherences**

| From → To | Re | Im | Magnitude |
|---|---|---|---|
| `{{FROM}}→{{TO}}` | `{{RE}}` | `{{IM}}` | `{{MAG}}` |

**Antibodies loaded.** {{ANTIBODY_SUMMARY}}

**Proof decomposition.** {{DECOMPOSITION_SUMMARY}}

</details>

### Beat 2 — The Attempt  

*(Act II: The Retinue Debate)*

> **In one sentence:** {{BEAT2_TAKEAWAY}}

**The engine’s plan.** {{PLAN_PLAIN}}

**What the candidates did.** {{CANDIDATE_STORY_PLAIN}}

**The first crack.** {{FIRST_CRACK_PLAIN}}

<details>
<summary>Researcher view — model selection, candidates, compilation, Koroviev</summary>

**Model selection**

| Field | Value |
| --- | --- |
| Active model | `{{MODEL}}` |
| Advisory | `{{ADVISORY}}` |
| Tier | `{{TIER}}` |
| Estimated quality | `{{EST_QUALITY}}` |

**Candidate scorecard**

| Candidate | Model | Temp | Mode | Compiles? | L1 obstruction | Selected? |
| --- | --- | --- | --- | --- | --- | --- |
| Begemot #1 | `{{MODEL_1}}` | `{{TEMP_1}}` | `{{MODE_1}}` | `{{COMPILE_1}}` | `{{L1_1}}` | `{{SELECTED_1}}` |
| Begemot #2 | `{{MODEL_2}}` | `{{TEMP_2}}` | `{{MODE_2}}` | `{{COMPILE_2}}` | `{{L1_2}}` | `{{SELECTED_2}}` |
| Begemot #3 | `{{MODEL_3}}` | `{{TEMP_3}}` | `{{MODE_3}}` | `{{COMPILE_3}}` | `{{L1_3}}` | `{{SELECTED_3}}` |

**Compilation gate**

| Field | Value |
| --- | --- |
| Passed | `{{COMPILATION_PASSED}} / {{COMPILATION_TOTAL}}` |
| Retries | `{{RETRIES}}` |
| First failure | `{{FIRST_COMPILE_ERROR}}` |
| Tenure review | `{{TENURE_REVIEW}}` |
| Final compiler verdict | `{{FINAL_COMPILE_VERDICT}}` |

**Koroviev’s smoking gun**

> {{KOROVIEV_QUOTE}}

**Counterexample in one line.** {{COUNTEREXAMPLE_ONE_LINE}}

**Rigor score:** `{{RIGOR_SCORE}} / 10`

**What would have saved it?** {{WHAT_WOULD_SAVE_IT}}

**Cartographer’s map (if present).** {{CARTOGRAPHER_MAP}}

</details>

### Beat 3 — The Sieve  

*(Act III: The Epistemic Sieve & Verification)*

> **In one sentence:** {{BEAT3_TAKEAWAY}}

**Did the critique survive?** {{CRITIQUE_SURVIVED_PLAIN}}

**What the validator did.** {{WOLAND_PLAIN}}

<details>
<summary>Researcher view — Woland, output SBE, search telemetry, QUIP</summary>

**Woland validation**

| Field | Value |
| --- | --- |
| Status | `{{WOLAND_STATUS}}` |
| Critique upheld? | `{{CRITIQUE_UPHELD}}` |
| Corrected proof produced? | `{{CORRECTED_PROOF}}` |
| Key finding | {{WOLAND_KEY_FINDING}} |

**Output SBE density matrix — headline**

| Metric | Value |
| --- | --- |
| Purity | `{{OUTPUT_PURITY}}` |
| Entropy | `{{OUTPUT_ENTROPY}}` bits |
| L1 coherence | `{{OUTPUT_L1}}` |
| Non-zero eigenvalues | `{{OUTPUT_EIGENVALUES}} / 28` |

**Top off-diagonal coherences**

| From → To | Re | Im | Magnitude |
|---|---|---|---|
| `{{FROM}}→{{TO}}` | `{{RE}}` | `{{IM}}` | `{{MAG}}` |

**Reasoning graph**

| Field | Value |
| --- | --- |
| Nodes | `{{GRAPH_NODES}}` |
| Edges | `{{GRAPH_EDGES}}` |
| Topology | `{{GRAPH_TOPOLOGY}}` |
| Entropy / purity | `{{GRAPH_ENTROPY}}` / `{{GRAPH_PURITY}}` |

**Search telemetry (if present)**

| Field | Value |
| --- | --- |
| Branches explored | `{{BRANCHES}}` |
| Coherent branches | `{{COHERENT_BRANCHES}}` |
| Best H¹ | `{{BEST_H1}}` |
| MCTS nodes | `{{MCTS_NODES}}` |
| Healing rounds | `{{HEALING_ROUNDS}}` |
| Best purity | `{{BEST_PURITY}}` |
| Purity trajectory | `{{PURITY_TRAJECTORY}}` |

**QUIP status:** `{{QUIP_STATUS}}`

</details>

### Beat 4 — The Safety Net  

*(Act IV: Margarita Sandbox)*

> **In one sentence:** {{BEAT4_TAKEAWAY}}

**What Margarita caught.** {{MARGARITA_PLAIN}}

<details>
<summary>Researcher view — safety audit</summary>

| Check | Result |
| --- | --- |
| Unsafe blocks | `{{UNSAFE}}` |
| Non-termination risk | `{{NON_TERMINATION}}` |
| File I/O | `{{FILE_IO}}` |
| Network | `{{NETWORK}}` |
| Shell / env | `{{SHELL}}` |
| Obfuscation | `{{OBFUSCATION}}` |
| Unbounded mutability | `{{MUTABILITY}}` |
| **Overall** | `{{SAFETY_OVERALL}}` |

**Issues detected.** {{SAFETY_ISSUES}}

</details>

### Beat 5 — The Verdict  

*(Act V: The Final Verdict)*

> **In one sentence:** {{BEAT5_TAKEAWAY}}

**The Master’s ruling.** {{MASTER_PLAIN}}

> **Verdict:** `{{VERDICT}}`  
> **Epistemic value:** `{{EPISTEMIC_VALUE}}` · **Quality:** `{{QUALITY}}`  
> **In plain English:** {{VERDICT_PLAIN}}

**Why it failed / why it passed.** {{VERDICT_REASON_PLAIN}}

**What would change the verdict?** {{WHAT_WOULD_CHANGE_VERDICT}}

<details>
<summary>Researcher view — Master’s JSON, failure modes, verdict sync</summary>

**Failure modes**

| Failure mode | Meaning |
| --- | --- |
| `{{FAILURE_MODE_1}}` | {{FAILURE_MODE_1_MEANING}} |
| `{{FAILURE_MODE_2}}` | {{FAILURE_MODE_2_MEANING}} |
| `{{FAILURE_MODE_3}}` | {{FAILURE_MODE_3_MEANING}} |

**Verdict sync**

| Field | Value |
| --- | --- |
| Decision | `{{VERDICT}}` |
| Reason | `{{VERDICT_SYNC_REASON}}` |
| Koroviev score | `{{RIGOR_SCORE}} / 10` |
| Woland | `{{WOLAND_STATUS}}` |
| Margarita | `{{SAFETY_STATUS}}` |
| Compilation | `{{COMPILATION_STATUS}}` |
| Promotion path | `{{PROMOTION_PATH}}` |

**Node-level failure localization (if present).** {{NODE_FAILURE_LOCALIZATION}}

</details>

### Beat 6 — The Ledger  

*(Act VI: The Intern’s Report)*

> **In one sentence:** {{BEAT6_TAKEAWAY}}

**What the Intern found.** {{INTERN_PLAIN}}

**New antibody synthesized.** {{NEW_ANTIBODY_PLAIN}}

<details>
<summary>Researcher view — integrity, failure delta, antibodies</summary>

**Integrity check**

| Field | Value |
| --- | --- |
| Integrity score | `{{INTEGRITY_SCORE}}` |
| Trace exists | `{{TRACE_EXISTS}}` |
| Fitness exists | `{{FITNESS_EXISTS}}` |
| Compost expected | `{{COMPOST_EXPECTED}}` |

**Failure delta — this run**

| Failure mode | New count | Antibody status |
| --- | --- | --- |
| `{{FAILURE_MODE_1}}` | `{{COUNT_1}}` | `{{ANTIBODY_STATUS_1}}` |
| `{{FAILURE_MODE_2}}` | `{{COUNT_2}}` | `{{ANTIBODY_STATUS_2}}` |

**New rules proposed**

- {{RULE_1}}
- {{RULE_2}}

</details>

### Beat 7 — The Seed  

*(Act VII: Abadonna’s Crystallization)*

> **In one sentence:** {{BEAT7_TAKEAWAY}}

**What Abadonna kept.** {{ABADONNA_PLAIN}}

**What to try next.** {{NEXT_MOVE_PLAIN}}

<details>
<summary>Researcher view — motif mining, crystallization, next-run guidance</summary>

**Top motifs**

| Motif | Frequency | Score | Status |
| --- | --- | --- | --- |
| `{{MOTIF_1}}` | `{{FREQ_1}}` | `{{SCORE_1}}` | `{{STATUS_1}}` |
| `{{MOTIF_2}}` | `{{FREQ_2}}` | `{{SCORE_2}}` | `{{STATUS_2}}` |
| `{{MOTIF_3}}` | `{{FREQ_3}}` | `{{SCORE_3}}` | `{{STATUS_3}}` |

**Structural reasoning motif**

| Topology signature | Occurrences | Avg purity | Dominant failure |
|---|---|---|---|
| `{{TOPOLOGY_SIG}}` | `{{TOPOLOGY_OCC}}` | `{{TOPOLOGY_PURITY}}` | `{{TOPOLOGY_FAILURE}}` |

**Crystallization summary**

| Field | Value |
| --- | --- |
| Tower address | `{{TOWER_ADDRESS}}` |
| Target | `{{TOWER_TARGET}}` |
| Next-run guidance | {{NEXT_RUN_GUIDANCE}} |

</details>

---

## The Lesson

| | |
| --- | --- |
| **What the engine learned** | {{LESSON_LEARNED}} |
| **New rule / antibody** | {{NEW_RULE}} |
| **Common misconception this run kills** | {{MISCONCEPTION}} |
| **Open question** | {{OPEN_QUESTION}} |
| **What would count as success next time** | {{SUCCESS_CRITERION}} |

**Myth vs. reality**

| Myth | Reality |
|---|---|
| {{MYTH}} | {{REALITY}} |

<details>
<summary><strong>Check your understanding</strong></summary>

1. What was the fatal assumption?
2. What evidence would overturn the verdict?
3. What would you try next?

</details>

---

## Next Run

**Do this next.** {{DO_THIS_NEXT}}

**Do not do this.** {{DO_NOT_DO_THIS}}

**Success criterion.** {{NEXT_SUCCESS_CRITERION}}

---

## Jargon decoder

<details>
<summary>Plain-English definitions for the terms used in this narrative</summary>

| Term | Plain meaning | Why it matters |
| --- | --- | --- |
| `{{TERM_1}}` | {{TERM_1_DEF}} | {{TERM_1_WHY}} |
| `{{TERM_2}}` | {{TERM_2_DEF}} | {{TERM_2_WHY}} |
| `{{TERM_3}}` | {{TERM_3_DEF}} | {{TERM_3_WHY}} |
| `{{TERM_4}}` | {{TERM_4_DEF}} | {{TERM_4_WHY}} |

</details>

---

## Evidence Locker

> Everything a researcher needs, nothing a normal reader has to wade through.

<details>
<summary><strong>E1 — Full original prompt</strong></summary>

```text
{{FULL_ORIGINAL_PROMPT}}
```

</details>

<details>
<summary><strong>E2 — Perceived prompt, QUIP, and antibodies</strong></summary>

```text
{{PERCEIVED_PROMPT_AND_QUIP}}
```

```yaml
{{FULL_ANTIBODIES}}
```

</details>

<details>
<summary><strong>E3 — Full SBE input density matrix</strong></summary>

{{FULL_INPUT_SBE_MATRIX}}

</details>

<details>
<summary><strong>E4 — Categorical proof decomposition</strong></summary>

{{FULL_DECOMPOSITION}}

</details>

<details>
<summary><strong>E5 — Candidate outputs and compilation logs</strong></summary>

{{FULL_CANDIDATE_OUTPUTS}}

</details>

<details>
<summary><strong>E6 — Koroviev full critique</strong></summary>

{{FULL_KOROVIEV}}

</details>

<details>
<summary><strong>E7 — Woland full validation and corrected proof</strong></summary>

{{FULL_WOLAND}}

</details>

<details>
<summary><strong>E8 — Full SBE output density matrix and QUIP SBE</strong></summary>

{{FULL_OUTPUT_SBE_MATRIX}}

</details>

<details>
<summary><strong>E9 — Margarita full safety audit</strong></summary>

{{FULL_MARGARITA}}

</details>

<details>
<summary><strong>E10 — Master’s full JSON verdict</strong></summary>

```json
{{FULL_MASTER_JSON}}
```

</details>

<details>
<summary><strong>E11 — Intern full audit and failure tables</strong></summary>

{{FULL_INTERN}}

</details>

<details>
<summary><strong>E12 — Abadonna crystallization and motif mining</strong></summary>

```json
{{FULL_ABADONNA_JSON}}
```

{{FULL_MOTIF_MINING}}

</details>

<details>
<summary><strong>E13 — Reasoning graph and node-level failure localization</strong></summary>

{{FULL_REASONING_GRAPH}}

</details>

<details>
<summary><strong>E14 — Trace summary</strong></summary>

{{TRACE_SUMMARY}}

</details>

---

*Generated by `{{GENERATOR}}` at `{{TIMESTAMP}}`.*

```
