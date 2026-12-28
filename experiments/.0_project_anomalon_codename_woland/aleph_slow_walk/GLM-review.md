# GLM 5.3 review and local replay

The five files address a question in [the Anomalon foundation](../the_anomalon_project_foundation_question.md). When a correction worked once, which evidence justifies carrying it to a different presentation?

## What to keep in a review

Fix an operation on natural numbers. Let H mean that applying `op 0` once leaves every number unchanged. Let T mean that applying it twice leaves every number unchanged. H implies T. The converse fails.

| Presentation | H at zero | T at zero | Evidence to retain |
|---|---|---|---|
| Addition | Yes | Yes | Zero is a left identity |
| Maximum | Yes | Yes | Zero is a left identity on naturals |
| Multiplication | No | No | At 1 the result is 0. Moving the identity to 1 changes the question |
| opI | No | Yes | The map exchanges 0 and 1 and fixes all other numbers |

For a review of `opI`, the transfer field should look like this.

```json
{
  "law": "LeftId opI",
  "law_status": "refuted",
  "target": "Target opI",
  "target_status": "supported",
  "witness": "opI_not_leftId uses n = 0. opI_target uses flip_flip for every n."
}
```

A failure of H leaves T open until there is separate evidence. A reusable rule needs a proof of sufficiency, a way to establish its terms on the new input, and a fallback when the terms fail. This is why the review packet asks for two statuses and a witness.

## Review of the five files

- [AnomalonHypothesis.lean](AnomalonHypothesis.lean) establishes the equivalence of T and a disguised involution formulation, strict sufficiency of H, the failure of right identity alone, and the effect of moving the distinguished constant. Of 14 printed axiom reports, 13 were empty and `max_leftId` used `propext`. The source also proves `flip_flip`, outside that printed list.
- [AnomalonTrees.lean](AnomalonTrees.lean) supplies the four concrete cases. The positive laws are theorem types. The false multiplication law enters as the body of a proposition definition with a separate proof of its negation. Retaining this distinction prevents a pattern match from becoming an assertion of truth.
- [driver.py](driver.py) now finds the checkout relative to this folder or via `--repo`, uses the current index modules, accepts an optional pilot and creates its database in memory. It reports local pattern membership separately from the corpus miner’s counts. The original driver assumed a specific machine path and removed an existing scratch database.
- [PDF](Anomalon_假设选择边界_五节交付.pdf) and [Word report](Anomalon_假设选择边界_五节交付.docx) present the same numerical examples and proposed foundation edits. Their five sections distinguish formal results, finite runs and proposals. The supplied files omit the original export and checker receipts. The commands below regenerate the relevant evidence.

Two claims in the reports need narrower wording. The involution example defeats a particular syntactic filter on nested expressions. It leaves open what a restricted grammar can decide. The lemma `refutation_absorbed` says that when T fails, every H already known to imply T fails there as well. That observation alone cannot distinguish those laws. Ranking by coverage on successful targets, checking cost or excluding unsound candidates requires additional evidence or a declared criterion. The experiment supplies the candidate law and the truth table. Automatic discovery of a useful law remains open.

## Reproduce the checks

Run from this folder in a checkout with the repository’s Lean 4.35.0 on PATH. With elan, the export below can also be run with `lean +leanprover/lean4:v4.35.0`. These commands are independent of OpenRouter.

```bash
mkdir -p scratch
lean --version
lean AnomalonHypothesis.lean
lean -o scratch/AnomalonTrees.olean AnomalonTrees.lean
lean --run ../../../fm/lean/AlephIR/ExportIR.lean --include-proofs --module AnomalonTrees scratch/AnomalonTrees.olean > scratch/trees.jsonl 2> scratch/export.log
python driver.py
python driver.py --demands
```

Using repository sources at `11c0a11b`, both Lean files compiled. The export emitted 17 records, zero omissions and artifact digest `49c55b2c1edb8c5c`. The three law trees shared a pattern and restored exactly. Slot 2 varied. The stand-alone run found 17 distinct types and three candidate groups.

The report’s larger run uses a [historical pilot](https://github.com/dbccpage/omega_codex/blob/b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a/omega_engine/alephir/experiments/substitution_compression/results/reference_pilot.jsonl). The current repository lists it among [regenerable outputs](../../../omega_engine/alephir/experiments/substitution_compression/results/REGENERABLE_OUTPUTS.md). If that revision is available locally, run the following.

```bash
git show b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a:omega_engine/alephir/experiments/substitution_compression/results/reference_pilot.jsonl > scratch/pilot.jsonl
python driver.py --pilot scratch/pilot.jsonl
```

The replay used the archived pilot matching the repository’s published SHA-256. It ingested 123 pilot and 17 Anomalon records, yielding 122 distinct types, zero refusals and eight candidate groups.

The three Lean demand checks take the explicit table above as input. The common pattern merged addition and multiplication. Law status alone merged multiplication and opI. The joint report preserved both demands in three classes. This final check measures information retained after the verdicts are supplied. An engine choosing a strategy before solving T still has to obtain evidence for T when H fails.
