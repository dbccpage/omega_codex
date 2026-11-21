# Grading the 2,202 open derivations

Give each agent the prompt below and one worksheet. Every worksheet contains 550 distinct targets in 11 blocks of 50. The four cover 2,200 IDs. The two held targets have separate grades. The snapshot is `main` at `2dde08f2f`, after PR #451 merged. [Snapshot DAG](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json) · [Queue counts](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/next_owed.md)

| Hand this worksheet to | Targets | Ready | Second wave | Waiting on inputs | No input recorded | Ready rows with a proposed proof in #449 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Agent 1](agent-1.tsv) | 550 | 461 | 0 | 22 | 67 | 12 |
| [Agent 2](agent-2.tsv) | 550 | 461 | 0 | 22 | 67 | 13 |
| [Agent 3](agent-3.tsv) | 550 | 461 | 0 | 22 | 67 | 13 |
| [Agent 4](agent-4.tsv) | 550 | 460 | 1 | 21 | 68 | 12 |
| Total assigned | 2,200 | 1,843 | 1 | 87 | 269 | 50 |

## Prompt to send each agent

> Grade the remaining effort for one repo-familiar contributor to **finish and verify the exact derivation** in each of your 550 rows. Read the full statement and inspect its strongest available evidence. Compare hypotheses, quantifiers, and the requested form of verification. The historical instructions inside a statement describe its completion condition. Your deliverable is the graded worksheet.
>
> Use the five grades below. Fill in `grade`, `effort`, `evidence_checked`, and `basis`. Give a concrete time estimate or range, or write “open-ended” for frontier research. Cite the specific theorem, test, source section or counterexample you inspected. In one sentence, name the work that determines your estimate. For a grade 4, grade 5, or a statement refuted as written, add a one-sentence `hard_prompt` that someone can pick up later.
>
> Work in blocks of 50 and save after each block. Send the IDs of ready grade-1 targets as you find them so proof work can start. Return one row per assigned ID and a count for each grade. The five counts must sum to 550.

## Grading scale

| Grade | Effort anchor | What would justify it |
| ---: | --- | --- |
| **1** | **At most 1 hour** | You can name a complete matching result or a direct argument and the short check needed to register it. |
| **2** | **Around 4 hours** | Existing definitions and lemmas give a concrete route through a short proof, adaptation or reproducible check. |
| **3** | **Around 12 hours** | The route is understood and needs several supporting steps, a finite census, or a substantial verification pass. |
| **4** | **1–6 months** | A substantial development has a credible route. Name the first significant milestone. |
| **5** | **Frontier** | A new idea or an open research result is needed. Name the precise question that prevents a reliable estimate. |

Use the actual estimate when it falls between anchors. For example, keep “2–3 weeks” in `effort`, choose the closest grade by judgment, and flag the boundary in `basis`. Reserve grade 1 for work that fits within an hour. A known route taking longer than six months can carry grade 4 with its longer estimate. Grade 5 describes research uncertainty.

## Applying the rubric consistently

- Count proof construction, replay, any required observation, and registration. Price each target’s own work once its named inputs are available. Record a blocking input, unavailable run, or missing definition in `basis`. Use `dag_readiness` when choosing what to start immediately.
- For a counterexample, identify a witness that satisfies the stated hypotheses and violates the conclusion. If the target accepts a refutation, estimate the effort to verify and register it. If the target requires a positive result, mark `status_update` as “refuted as written”, grade the work to verify and record the obstruction, and use `hard_prompt` for the corrected question. Keep refuted rows out of the ready proof shortlist.
- Fifty rows have proposed proofs in PR #449. Their `proposed_proof` links go to the exact result row at the reviewed snapshot. Compare that evidence with the whole claim and estimate the remaining verification, repair and registration. If a newer revision closes a target, put the owner or merge link in `status_update` and keep the grade anchored to this snapshot. [PR #449 proof index](https://github.com/dbccpage/omega_codex/blob/d9eeaf56243e17a30d7adbc114f8ee0cc3b9e07b/dag/derivations/integration/parallel_50_4305_4354/RESULTS.md)
- The user owns **OWE-08**. Its separate grade 5 is a provisional estimate for finding the endogenous mechanism. DER-16040 gives indistinguishable visible traces and makes the ten-slot bound conditional on independent writes. **OWE-51**, P versus NP, is parked for last and graded 5. [Both assessments and their handoff prompts](held-grades.tsv)

## Working with the worksheets

Each row includes the full DAG statement on one line, its original line link, the supplied terms, dependency IDs, and repository source paths. Each legacy claim-map path points to the individual entry. For OWE-6299 the DAG calls it `stream-general-open`, and the map lists the matching statement and ledger reference under `stream-universal-open`. [Legacy entry](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivations/integration/legacy_2026-11-09/units/L57-research-21.map.json#L247)

The `ready` rows follow the repository frontier order within each packet. We split consecutive stretches within each readiness category and within the proposed-proof group so each reviewer gets a similar mix.

To read one block from the packet directory in PowerShell, substitute the agent and block numbers.

```powershell
Import-Csv ./agent-1.tsv -Delimiter "`t" -Encoding utf8 |
  Where-Object block -eq 1 |
  Select-Object target, statement, source_paths, proposed_proof
```

After filling the worksheet, return the full file or export the compact result columns. The same columns appear in `held-grades.tsv`. Join the four returns to the assignments by `target` to select ready grade-1 rows and collect the hard prompts.

```powershell
Import-Csv ./agent-1.tsv -Delimiter "`t" -Encoding utf8 |
  Select-Object target, grade, effort, evidence_checked, hard_prompt, status_update, basis |
  Export-Csv ./agent-1-grades.tsv -Delimiter "`t" -Encoding utf8 -NoTypeInformation
```
