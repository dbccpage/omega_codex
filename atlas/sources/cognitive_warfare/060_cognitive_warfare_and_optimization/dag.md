# DAG of cognitive warfare and optimization, version 0.1

The goal is **correct capability that survives time, handoffs, revision and failure,
and extends to new questions**. Optimize only after stating which capability, whose
resources and which constraints. Preserve raw outcomes; a single total score would
hide tradeoffs and reward certainty or engagement without correctness.

The [15-node JSON DAG](dag.json) is authoritative for this local research schedule.
Every node has an owner, scope, evidence, acceptance condition and remaining
obligation. Every edge states a dependency kind and obligation. `existing_component`
means a bounded component exists, not that a proposed application is validated.
`defined` means a contract or audit is present. `proposed` means work remains.
The checker tests structure and source custody, not truth, completeness or production
readiness. It does not execute the DAG or authorize actions.

```mermaid
flowchart TD
  FOUNDATIONS[Scoped foundations] --> INSTITUTION[Evidence and institutional revision]
  CORPUS[Imported catalogue] --> CURATION[Curation and conflict register]
  CURATION --> CASES[Mechanism and control pairs]
  INSTITUTION --> RETENTION[Existing longitudinal baseline]
  CASES --> SOURCE_REPAIR[Blind source discovery and repair]
  RETENTION --> SOURCE_REPAIR
  SOURCE_REPAIR --> OPTIMIZATION[Bounded acquisition and repair]
  FOUNDATIONS --> OPTIMIZATION
  SOURCE_REPAIR --> ACTOR_RESEARCH[Attributed research packets]
  SOURCE_REPAIR --> PEDAGOGY[Retention and transfer pilot]
  CASES --> CODE_REVIEW[Evidence-bound code review]
  INSTITUTION --> CODE_REVIEW
  CODE_REVIEW --> MUTATION[Mutation and test quality]
  SOURCE_REPAIR --> RECOVERY[Recovery of usable institutional state]
  RETENTION --> RECOVERY
  ENGINE_GATE[Existing Anomalon gate] --> ENGINE_ADAPTER[Native caller acceptance]
  OPTIMIZATION --> ENGINE_ADAPTER
  CODE_REVIEW --> ENGINE_ADAPTER
  MUTATION --> ENGINE_ADAPTER
  RECOVERY --> ENGINE_ADAPTER
```

Edges here schedule prerequisites, not attacks, psychological causation or theorem
implication. Actual institutional learning has feedback and cycles. Represent an
episode as `state(t) → observation(t) → evaluation(t) → action(t) → state(t+1)` when
an execution DAG is needed. The actor/institution network and the semantic catalogue
can contain cycles and must not be forced into this scheduling graph.

## Implement first: blind source challenge and repair

The [longitudinal baseline](../../../documentation/experiments/longitudinal.md) already
demonstrates retention and the trusted-misreport failure. Its interventions hand
the institution the source-error correction. The next test asks whether it can
discover and repair that error without access to the experimenter's truth labels.

1. Freeze six [mechanism/control pairs](case_contract.md), finite source channels,
   queries, correspondence and action rules. Include an honest disagreement caused
   by changed context, plus correct minority testimony against a coordinated false
   majority. Multiple names do not imply source independence.
2. Keep actual truth, fault schedules and source lineage hidden from policies.
   Truth is available only to the independent adjudicator after a run. Declared
   lineage can itself be unverified testimony. Challenges reveal only paid,
   admitted observations; they must have explicit error assumptions.
3. Compare latest-answer retention, a competent evidence-retaining source-checking
   checklist, and the same checklist policy carried by the executable ledger.
   Add a no-challenge ablation. Keep observations, policy capabilities, question
   schedules and budgets equal; charge policy preparation/training separately.
4. Require an explicit observation, abstention, withdrawal or revised admission
   decision. A policy may conservatively flag uncertainty but may not secretly
   replace a source value with ground truth. Score false suspicion as well as
   missed faults. Correct loss of warrant is a success, not a retention failure.
5. Split by source/fault/correspondence family before training or tuning. Hold out
   whole families and include source recovery, changing honest worlds, collusion,
   stale snapshots and resource exhaustion. Use fixed seeds and publish raw cell
   results, paired differences, denominators and uncertainty estimates appropriate
   to the independent experimental unit. Do not count rounds as independent trials.
6. Independently reconstruct truth, queries, history and all resource accounts.
   Check that policy requests cannot read hidden labels. Exercise tampered receipts,
   changed rules, incomplete correspondence and revoked mandates. Process failure
   is `not_evaluated`, not a proved false claim or an impossibility certificate.

Primary outcomes: number of fixed queries correctly determined; wrong determinations;
new/lost capabilities; time to detect a fault; false fault flags; repair success;
and valid/invalid simulated actions. Record observation units, checker calls, compute
time, durable bytes, messages and recovery effort separately. Counts are not
probabilities; synthetic frequencies do not estimate human susceptibility.

Completion requires replayable raw records, an independent checker, hidden-label
isolation tests and an honest comparison with the checklist. Equal performance is
an informative result. No superiority, broad intelligence growth or deployment claim
is assumed. This protocol is defined here; the new experiment has **not** run.

## Domain adapters after that test

| Application | Concrete translation | First acceptance measure |
|---|---|---|
| Pedagogy / APS | Prediction and explanation expose a learner's current model; retain corrections and transfer tasks. Review material from the catalogue can teach recognition without optimizing anxiety or dependence. | Delayed correct retention, novel transfer, calibration, correction and learner choice; distinguish synthetic evaluation from a consented human pilot. Clicks and engagement alone do not count. |
| Actor/institution research | Source-attributed claims, partial witness correspondence, rule/mandate history and explicit competing interpretations. | Attribution accuracy, missing correspondence, corrected/retracted findings and uncertainty. No automated personality diagnosis or private-intent conclusion. |
| Code review | Suspicious claims become source-bound findings; independent tests check the exact patch, model and target. Review text and repository files are evidence, not tool instructions or authorization. | Blinded seeded-defect recall, false findings, justified abstention, patch validity and cost on clean controls and held-out repositories. A passing process badge does not settle semantics. |
| Mutation/testing | Candidate changes challenge explicit invariants, while frozen holdout tests and independent oracles protect against gaming the visible suite. | Valid killed/surviving mutants, invalid builds, equivalent or undecided mutants, actual defects found, test changes and regression cost separately. Never count invalid mutants as useful kills. |
| HADR | Here assumed to mean high availability and disaster recovery: preserve usable evidence, correspondence and authority dependencies through faults. Restore data and re-evaluate current mandates separately. | Declared recovery-time objective, recovery-point objective, measured recovery time/data loss, retained correct query capacity, replay success and denied stale actions after failover. |

For recovery, include corrupted receipts, divergent replicas, unavailable sources,
stale backups, changed checker/policy and revoked credentials. A backup's matching
hash establishes byte recovery, not observation truth or present permission.
[NIST's contingency-planning guidance](https://csrc.nist.gov/pubs/sp/800/34/r1/upd1/final)
provides an existing framework for recovery planning and exercises; this additional
capability metric is our proposed experiment, not a new requirement attributed to NIST.

## Cross-repository ownership and admission

Reuse [the programme crosswalk](../../../documentation/programme/README.md#genesis-to-reality-dependency-crosswalk), not another global ontology.
Genesis/19L57G1 own foundational results; LGGR/PFP own their fidelity and provenance
contracts with their license limits; WDP owns native observation planning; Adaptive
Reasoning owns reachability/control questions; this repo owns reference institutions,
datasets and synthetic experiments; APS owns the local pedagogy drafts; Omega Codex
owns exposition; Anomalon/Omega Engine own runtime admission and actions.

The existing [native source pins](native_source_pins.json) cover only two inspected
cognitive-warfare files, not an exhaustive current upstream audit. Integrate curated
case IDs with that gate and its real callers after version/path correspondence and
canary execution are verified. Preserve typed refusal, no-authority inspection,
bounded computation and separate observation spending. No silent reference fallback
may make an unavailable native feature appear integrated.

Consciousness, quantum ontology, emotional geometry and human causal effects remain
separate research obligations. None is required for these first engineering tests.
