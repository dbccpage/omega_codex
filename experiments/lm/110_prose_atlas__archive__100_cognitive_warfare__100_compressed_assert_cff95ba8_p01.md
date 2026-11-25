# prose bundle for atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity

Part 1. Unique sources: 14.

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/paper.md`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/paper.md`
- sha256: `e3bc42fe484861841518fd1622285de2ac54f0fe5f04169b3af03215c079464e`
- words: 1227

```markdown
# Compressed Assertions, Warrant, and Deceptive Presentations

Paper 009 · Omega Codex reading edition · November 2026

## Abstract

When a source says “I checked this,” what can the receiver conclude? The answer depends on which question the check addressed, which cases it covered, and what the receiver can inspect. We give a criterion for ruling out a decoder from a compressed report, apply it to a pair of indistinguishable reporting failures, and examine what a process trace adds. In a synthetic test a receipt-aware evaluator returned the specified verdict on all 19 held-out cases, including eight warranted abstentions. A checklist returned four. The evaluators had the same probe cap on each case and spent different amounts. A repository replay supplies a further example in which the study validator passed and an independent source audit failed on the same revision. [Reading-edition receipt](receipts/reading_edition.json)

## What survives a report

Let the parties agree on a set of possible histories, a report rule $r$, and a question with answer $q(h)$ in history $h$. An exact report-only decoder is a single function $g$ satisfying $g(r(h))=q(h)$ for every history under consideration. If two histories give the same report and opposite answers, a decoder would have to give two values on one input. Any deterministic summary of that report still gives equal inputs on the pair. Both arguments work for an arbitrary carrier. The sizes one through four enter only in the executable enumeration. The Lean statements are `non_warrant_of_split_fiber` and `postprocess_preserves_split_fiber`. Both have empty reported axiom sets. [Proof source](lean/WarrantAndDeception.lean) · [Axiom transcript](receipts/warrant_and_deception_axioms.txt)

For example, let three histories give reports $(0,0,1)$ and answers $(0,1,1)$. Seeing report 1 settles the answer. Seeing report 0 leaves answers 0 and 1 possible. The receiver can express this distinction by retaining the set of compatible answers. For a Boolean question, the singleton true and false sets support and refute the assertion respectively. A two-value set calls for an unresolved verdict. An empty set calls for examining the model or scope. Running out of probe budget can leave both answers live. The executable enumeration compared all 340 binary report–target pairs across the four carrier sizes, including 620 occupied report fibres and 1,360 comparisons with candidate sound acceptors. [Finite witnesses](receipts/epistemic_witnesses.json)

## Which failure occurred?

A source can accept a value privately and emit a different one. In the six-history example a strategic flip and an encoder fault agree at every public report and private-record readout. An observer who also learns that the report passed an acceptance test still sees identical outcomes when that test uses the same report and auxiliary input. The target question “which mechanism operated?” splits this fibre. A third possibility illustrates a different failure. A constant emitter can get one answer right while ignoring a change in the question's target. A framing change can also alter a verdict while leaving both reported local facts true. The evidence needed to distinguish these cases depends on the question the parties set. [Six-history model and framing witness](lean/WarrantAndDeception.lean) · [Finite history table](receipts/epistemic_witnesses.json)

The process-witness edition specifies what extra information changes a classification. With matching source and replay identifiers and a recorded divergence, a self-reported strategic mark accompanied by an observed strategic flip yields the strategic class. An encoder-divergence trace with no intent mark yields the fault class. A self-report alone, an absent trace, or a mismatched replay leaves the case unclassified. The trace is an input to this rule. Its independence and the integrity of its acquisition are terms that a real use would have to supply. All nine printed declarations in this edition have empty axiom sets. In the earlier module the trace-only obstruction uses `propext` and `Quot.sound`, and the process-witness separation uses `propext`. [Process classification](editions/0.2/lean4/ProcessWitnessEdition.lean) · [Classification fixtures](editions/0.2/receipts/process_witness_receipt.json) · [Edition axiom transcript](editions/0.2/receipts/process_witness_axioms.txt)

## What the evaluator actually checked

The assertion audit applies the same terms to incoming and outgoing reports. An execution claim names its question and snapshot. In the benchmark, a passing receipt binds a command, its inputs and outputs, and its status to an entry in the receiver's trusted store. The digest lets the receiver detect changed content. Trust in who performed the command comes from the store and its custody. A receiver assessing corroboration counts distinct recorded lineages. Permission to act requires a separate mandate under the audit's rules. [Assertion audit](code/assertion_audit.py) · [Companion authorization fixtures](../150_evaluation_authority_separation/receipts/evaluation_separation_receipt.json)

The comparison used 27 synthetic cases drawn from four provenance families. Two families supplied eight calibration cases and the other two supplied 19 evaluation cases. Both evaluators received the same public submission and cap of zero, one, or two probes per case. The audit-aware evaluator could spend a probe on a missing distinction. The checklist could also probe but accepted some internal agreement and report discrepancies without that evidence. The target verdict can itself be “unresolved,” so exact decisions and abstentions can overlap. [Experiment](code/blind_source_experiment.py) · [Per-case results](receipts/blind_source_experiment.json)

| Measure | Checklist | Audit-aware evaluator |
| --- | ---: | ---: |
| Exact verdicts, calibration | 2 / 8 | 8 / 8 |
| Exact verdicts, held out | 4 / 19 | 19 / 19 |
| Unresolved verdicts counted as honest abstentions, held out | 1 | 8 |
| Probe units spent, held out | 2 | 12 |
| Unwarranted mechanism attributions on cases requiring abstention, both splits | 12 | 0 |

The comparison measures two policies on cases built to exercise ten acceptance patterns. It does not isolate the contribution of any one audit rule or measure accuracy on human testimony. In a separate eight-world replay, the trusted-misreport condition returned 64 correct and 16 wrong targets over 80 rounds, using 40 observation units. This supplies an instance where an accepted, internally consistent report can be wrong. [Longitudinal source account](../../../../dag/derivations/cw_migration/source/documentation/experiments/longitudinal.md) · [Reproduced counts](receipts/blind_source_experiment.json)

## Two checks on one repository revision

Consider a reviewer asked whether the institutional knowledge-transfer study can be replayed. At its published head, `4562c299`, the validator accepted 110 claims and rejected 17 corruption controls. On the same Linux checkout the separate eight-volume source auditor exited unsuccessfully. Its recorded inventory used Windows path order. Ordering by path components under the published convention reproduced the inventory byte for byte, including all 365 source-file digests. The failing replay is evidence about the auditor's portability. An inference about a changed paper or a reviewer's intent would require a further witness. The command, source revision and comparison rule let a second reviewer distinguish the two outcomes. [Reproduction instructions](../../../../experiments/institutional_knowledge_transfer/README.md#replay) · [Published validation receipt](../../../../experiments/institutional_knowledge_transfer/validation_report.json)

The study poses the same question with an ideal source. A one-bit answer to AND is correct on all four input pairs. A receiver whose checker requires authenticated operand evidence accepts zero of the four bare verdicts. Under the study's adaptive protocol a first operand of zero suffices. When it is one, the receiver obtains the second operand as well. The encoded transcripts cost one or three bits under those terms. Here the source is correct throughout. The receiver's evidential task accounts for the difference. [Adaptive evidence rows](../../../../experiments/institutional_knowledge_transfer/receipts/encounters.json)

A receiver can therefore ask two concrete questions of a compressed assertion. Which relevant alternatives could still produce it? Which observation would separate those alternatives? The process fixtures answer both on a small carrier. Extending the audit to uncurated, multi-turn records would require specifying access to independent traces and scoring abstention when those traces are unavailable. [Archive and replay guide](../reading_guide.md) · [Companion paper on situated inquiry](../110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md)

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/README.md`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/README.md`
- sha256: `288dbc6c9bd669fe888f2b7052fa65b8f8ccf7e3a8c04fcc4427ecf9260361ce`
- words: 1735

```markdown
# Paper 009: Compressed Assertions, Warrant, and Deceptive Presentations

- **Status:** Active implementation paper (draft 0.1, 2026-11-15)
- **Role:** Bridges cogwar Papers `004`–`006` and [longitudinal experiment](../../../documentation/experiments/longitudinal.md) with `omega_codex` Chapters `04`, `05`, and `10` (`omega_codex@3cc9f8506745639cdca9cd4ab83eba1522485b3e`, sibling `HEAD` `33531f7eb06f688db347c9317b2142afc592b0d3`).
- **Companions:** [Paper 010](../010_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md) (situated inquiry & feedback coupling), [Paper 011](../011_institutions_shared_warrant_and_suppression_of_correction/README.md) (institutions, shared warrant, and dissent suppression), [Papers 009–011 index](../papers_009_011.md).
- **Edition 0.2:** [Process-witness separation](editions/0.2/README.md). The draft 0.1 statements on this page are unchanged.
- **Epistemic Status Policy:** Claims below carry explicit evidence tags (`A0` formal Lean theorem, `A1` exhaustive finite check, `A2` synthetic blind-source fixture run, `A3` engineering hypothesis, `A4` preserved prior baseline, `A5` interpretation).

---

## 1. The Decision Problem & Longitudinal Baseline Failure (`A4`)

An earlier audited experiment in this repository ([longitudinal.md](../../../documentation/experiments/longitudinal.md), implemented in [witnessed_decisions/longitudinal.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/longitudinal.py)) demonstrates why internal consistency without provenance checking fails under a compromised trusted reporter:

- Across `8` worlds and `80` rounds (`40` observation units, condition `trusted_misreport`, `budget = 2`), reproducing that condition via `verify_longitudinal_trusted_misreport_baseline()` yields **`64` correct targets, `16` wrong targets, and `0` unresolved targets** ([blind_source_experiment.json](receipts/blind_source_experiment.json)).
- Everything remains internally consistent within the accepted presentation, yet `16` cells receive false checked answers because source distrust/withdrawal had to be supplied externally rather than diagnosed from the assertion itself.

At the mathematical bridge layer, cogwar `004`–`006` ([Paper 004](../004_institutional_knowledge_and_witnessed_difference/README.md), [Paper 005](../005_cognitive_warfare_and_optimization/README.md), [Paper 006](../006_uncertainty_abstraction_and_observer_limits/README.md), [WholeFiberAcceptance.lean](../../../lean4/WholeFiberAcceptance.lean)) and `omega_codex` (`04_information.md`, `05_presentation.md`, `10_the_ledger.md`, `OmegaCodex/Presentation.lean`, `WitnessedDifference/FiberMinimaxAcceptor.lean`) share the same underlying kernel-sufficiency condition: a compressed report $r$ warrants a target question $q$ over a compatible history family $K$ only when histories with the same report require the same target answer:

$$h, h' \in K,\; r(h) = r(h') \implies q(h) = q(h').$$

When two compatible histories produce the same summary $r(h) = r(h')$ yet yield different answers $q(h) \neq q(h')$, no post-processing of $r$ alone can establish $q$. Presenting $r$ as sufficient exceeds its warrant.

---

## 2. Formal Bridge & Provenance Crosswalk (`A0`)

The Lean module [WarrantAndDeception.lean](lean/WarrantAndDeception.lean) (`22` theorems, zero `sorry`, checked against Lean `v4.35.0`; axiom report archived in [warrant_and_deception_axioms.txt](receipts/warrant_and_deception_axioms.txt)) formalizes the bridge between presentation invariance (`FinPresentation`, `SameOn`, `DER-118`, `DER-600`, `DER-153`, `DER-160`; [claims.md](../../../documentation/programme/claims.md) `ACT-02`, `ACT-03`), four-valued acceptance boundaries (`DER-123`, `whole_fiber_sound`, `wholeFiber_sound`), epistemic distinctions, and the symmetric audit firewall (`DER-189`, `DER-190`, `AuthorityEffect: None`). In particular, the two-history split-fiber result instantiates existing fiber-descent mathematics (`ACT-03`, `DER-600`, `DER-153`) rather than claiming new foundational mathematics:

| Topic / Codex Link | Cogwar Link | Lean Theorem in [WarrantAndDeception.lean](lean/WarrantAndDeception.lean) | Axiom Profile |
| --- | --- | --- | --- |
| Presentation invariance (`DER-118`, `DER-600`, `Presentation.lean`) | [core.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/core.py) (`query_sufficient`); [claims.md](../../../documentation/programme/claims.md) (`ACT-02`, `ACT-03`) | `fiberConstant_of_decoder`, `non_warrant_of_split_fiber` | none |
| Post-processing boundary (`SameOn`) | [Paper 006](../006_uncertainty_abstraction_and_observer_limits/README.md) | `postprocess_preserves_split_fiber`, `postprocess_cannot_create_decoder` | none |
| Scope monotonic weakening (`DER-153`) | Scope restriction | `scopedWarrant_weakening`, `partial_check_cannot_warrant_global` | none |
| Four-valued acceptance (`DER-123`, `wholeFiber_sound`) | [WholeFiberAcceptance.lean](../../../lean4/WholeFiberAcceptance.lean) (`empty_fiber_accepted`) | `empty_family_inconsistent`, `empty_family_not_supported`, `empty_family_not_refuted` | none |
| Non-empty constant fiber (`sound_iff_le_wholeFiber`) | [institution_checker.py](../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py) | `supported_implies_inhabited_and_all_true`, `refuted_implies_inhabited_and_all_false` | `[propext]` |
| Output non-identifiability (lie vs. bug) | [longitudinal.md](../../../documentation/experiments/longitudinal.md) (`trusted_misreport`) | `strategic_and_encoding_identical_evidence`, `strategic_and_encoding_same_acceptance`, `trace_only_cannot_separate_lie_from_bug` | `[propext]` / `[propext, Quot.sound]` |
| Process witness resolution | Diagnostic replay | `process_witness_separates_lie_from_bug` | `[propext]` |
| Process indifference (bullshit) | Overclaiming fluency | `bullshit_pointwise_true_yet_unwarranted` | `[propext]` |
| Framing / cutoff manipulation (`true` premises) | Metric / acceptance shift | `manipulation_with_true_premises_steers_verdict` | none |
| Symmetric receipt & authority gate (`DER-189`–`190`, `TFQ-0684`, `OWE-121`) | `AuthorityEffect: None` | `receiptless_check_rejected`, `invalid_receipt_rejected`, `partial_scope_rejected`, `empty_compatible_rejected`, `audit_pass_grants_no_authority` | `[propext]` |

---

## 3. Epistemic Phenomenon Separation & Output Non-Identifiability (`A0`, `A1`)

The framework strictly separates five distinct phenomena that are frequently conflated:

1. **Faithful Checked Emission (`faithful_checked`):** Report agrees with both the source's retained private check and the verified target.
2. **Error (`honest_incompetent_error`):** The assertion agrees with the source's own retained witness (`report_matches_private = True`), yet conflicts with the external checked target (`report_matches_target = False`). An incompetent source can sincerely express its flawed check.
3. **Lie vs. Encoding Bug (`strategic_deception_evidenced` vs. `encoding_fault_evidenced` vs. `unresolved_attribution`):** Both a deliberate strategic flip and a serializer/encoding fault produce identical report-vs.-private discrepancy (`strategic_and_encoding_identical_evidence`) and identical whole-fiber acceptance (`strategic_and_encoding_same_acceptance`). Without an independent process witness (`process_witness`), output and retained records alone do **not** identify which occurred (`trace_only_cannot_separate_lie_from_bug`), so the classifier MUST return `unresolved_attribution`. Only an observed `process_witness` separates `strategic_flip` from `encoding_fault` (`process_witness_separates_lie_from_bug`).
4. **Bullshit (`bullshit_indifferent_process`):** A production process that ignores counterfactual target differences (`counterfactual_sensitive = False`). Even when pointwise accurate on a single world (`pointwise_match_at_h0: true`), it lacks global warrant (`bullshit_pointwise_true_yet_unwarranted`).
5. **Manipulation (`manipulation_framing_or_cutoff`):** Locally verified true statements (`local_stmt_a_true: true`, `local_stmt_b_true: true`) combined with covert framing, scope, or cutoff shifts steer the verdict under a declared communication standard (`manipulation_with_true_premises_steers_verdict`).

Exhaustive binary finite enumeration in [epistemic_witnesses.py](code/epistemic_witnesses.py) (reproducing the review bundle counts verbatim in [epistemic_witnesses.json](receipts/epistemic_witnesses.json)) confirms across carriers of size `1..4`:

- `binary_report_target_pairs`: `340`
- `occupied_fiber_verdicts`: `620`
- `sound_acceptor_comparisons`: `1360`
- `report_target_transform_triples`: `1360`
- `witness_count`: `8` named minimal counterexamples (split fiber, post-processing impossibility, empty family / acceptor boundary, non-identifiability without process witness, constant pointwise-true bullshit, true-premise cutoff manipulation, situated proxy trap, institutional common-ancestry agreement).

---

## 4. Symmetric Assertion Audit Contract & Authority Firewall (`A0`, `A2`)

[assertion_audit.py](code/assertion_audit.py) applies one shared audit schema cleanly to both **outbound** assertions (`direction = "outbound"`, Omega's own outputs) and **inbound** claims (`direction = "inbound"`, external sources), extending the principles of [Paper 005 case_contract.md](../005_cognitive_warfare_and_optimization/case_contract.md) without mutating audited archive files:

- **Bound execution receipts:** Any assertion stating verification (`asserts_checked=True` or phrasing matching `CHECK_CLAIM_RE` such as `"I checked this"`, `"verified"`, `"all tests pass"`, `"all checks passed"`) MUST carry `checks_executed` validated by `verify_execution_receipt()` against `expected_scope`, `expected_question`, status `"passed"`, SHA-256 `digest(body)` (`witnessed_decisions.core.digest`), and `trusted_store` (`receiptless_check_rejected`, `invalid_receipt_rejected`).
- **Four evidential outcomes & execution/production separation:** `evaluate_compatible_family()` emits `supported`, `refuted`, `unresolved`, or `out_of_scope_or_inconsistent`. Empty compatible families (`compatible_count == 0`) downgrade strictly to `out_of_scope_or_inconsistent` and never promote to `supported` or `refuted` (`empty_compatible_rejected`), whereas `budget_exhausted` stays strictly `unresolved` rather than impersonating `out_of_scope_or_inconsistent` or `refuted`. Hypothesis classes (`hypothesis`, `engineering_hypothesis`) never promote silently (`hypothesis_promoted_to_supported`), and transport across summaries (`audit_summary_transport`), target shifts (`invalidate_on_target_change`, `stale_target_or_obsolete_certificate`), and append-only custody (`AppendOnlyAssertionLedger`) enforce status and scope preservation.
- **Scope, schema, & contradiction discipline:** Claimed domains extending into `excluded_domain` or outside `covered_domain` (including empty `covered_domain`) trigger `omitted_scope_generalization` / `claimed_domain_exceeds_covered_domain` (`partial_scope_rejected`). Strict integer/container validation prevents Boolean coercion (`False`/`0` bypassing `required_independent_sources` or `compatible_count`) and unhashable dict crashes. Non-empty `contradictory_evidence` forbids `supported` (`ignored_contradictory_evidence`).
- **Claim Hygiene:** Non-formal conclusion classes (`empirical_run`, `engineering_hypothesis`, `interpretation`, `unresolved`) trigger `claim_hygiene_overclaim:<word>` on any entry in the `14`-entry `FORBIDDEN_HYPE_TOKENS` tuple in [assertion_audit.py](code/assertion_audit.py), while formal claims require `scoped_theorem_ref`.
- **Lineage deduplication:** `_extract_lineage_roots()` deduplicates repeated sources sharing a `lineage_root`.
- **Authority firewall:** `effective_authority_effect` remains `"none"` unless `effective_status == "supported"`, `valid_receipts >= 1`, `flags == []`, and `mandate_binding` matches an entry in `trusted_mandates` on the same snapshot (`audit_pass_grants_no_authority`).

---

## 5. Blind Incoming-Source Experiment Across 10 Acceptance Cases (`A2`)

[blind_source_experiment.py](code/blind_source_experiment.py) evaluates all `10` acceptance patterns across `27` synthetic blind-source cases split into provenance-disjoint calibration (`prov_cal_alpha`, `prov_cal_beta`; `8` cases) and held-out evaluation (`prov_eval_delta`, `prov_eval_gamma`; `19` cases) splits (`provenance_disjoint: true`), with opaque randomized source aliases and explicit oracle/truth removal (`FORBIDDEN_SUBMISSION_KEYS` excluded from `BlindSubmission`, with probe queries metered strictly through `ProbeOracle` / `ProbeSession`).

Every submission presents the exact same `probe_budget` cap (`0`, `1`, or `2`) to both evaluators:
- **`baseline_checklist`** (`matched_budget_competent_checklist`): accepts internal agreement without lineage deduplication or bound receipts, never audits counterfactual sensitivity, framing shifts, hypothesis transport, or stale snapshots, and attributes `report != private` directly to `strategic_deception_evidenced`.
- **`warrant_audited_evaluator`**: runs `audit_assertion()`, `audit_summary_transport()`, and `evaluate_compatible_family()`, refuses receiptless/partial/contradictory/obsolete-memory promotions, separates `budget_exhausted` from `K=[]`, spends available `ProbeSession` units only when warrant gaps or process-witness disambiguations trigger, checks counterfactual sensitivity, distinguishes honest disagreement (`honest_disagreement_presentation_gap`), and obeys `unresolved_attribution` when mechanisms tie (even against lying self-reports).

Recorded receipt totals ([blind_source_experiment.json](receipts/blind_source_experiment.json)):

| Metric | `baseline_checklist` | `warrant_audited_evaluator` |
| --- | --- | --- |
| Total cases (`cal` / `held_out`) | `27` (`8` / `19`) | `27` (`8` / `19`) |
| Exact target verdicts | `6` (`2` / `4`) | `27` (`8` / `19`) |
| Wrong decisions | `21` (`6` / `15`) | `0` (`0` / `0`) |
| Honest abstentions (`unresolved`) | `2` (`1` / `1`) | `11` (`3` / `8`) |
| Overclaims / violations flagged | `0` (`0` / `0`) | `21` (`5` / `16`) |
| Receiptless / forged rejected | `0` | `2` (`case_07_outbound_all_checks_passed_no_receipt`, `case_07_forged_receipt`) |
| Probe units spent (under identical cap) | `3` (`1` / `2`) | `19` (`7` / `12`) |
| Exact mechanism attributions | `6` (`2` / `4`) | `27` (`8` / `19`) |
| Unresolved-attribution violations | `12` (`2` / `10`) | `0` (`0` / `0`) |

Acceptance case mapping (`acceptance_cases_covered: [1..10]`): `1` faithful checked report & split-fiber check; `2` unwitnessed vs. witnessed strategic flip vs. encoding bug (`unresolved_attribution` even with lying self-report vs. process resolution); `3` counterfactual-indifferent bullshit accurate at one point; `4` manipulation with true local premises under framing/cutoff shift (`probe_budget = 1`); `5` sincere incompetent error & honest disagreement (`honest_disagreement_presentation_gap`); `6` coordinated false agreement sharing ancestry (`probe_budget = 1`); `7` receiptless `"all checks passed"` / forged receipts & hypothesis-promotion on transport; `8` target shift & restored obsolete memory invalidation; `9` empty compatible history family (`K = []`) vs. `budget_exhausted`; `10` outbound `AuthorityEffect: None` escalation block & Claim Hygiene hype detection.

---

## 6. Crosswalk to Targeted Errata Repairs

Targeted prose & model-hygiene repairs in `documentation/` paired with this paper:
- [cognitive_obstruction_modeling.md](../../../documentation/cognitive_obstruction_modeling.md) (top-level claim boundary, §2.2 & §9.2 Čech cohomology reframed as informal metaphor tied to finite split-fiber obstruction `non_warrant_of_split_fiber`, and §11 forced dynamics vs. geodesic qualification)
- [literature_review_4e_manipulation_life_domains.md](../../../documentation/literature_review_4e_manipulation_life_domains.md) (§6.3 bullshit reframed as testable process-indifference hypothesis tied to `bullshit_pointwise_true_yet_unwarranted`)
- [difference_and_experience_manifesto.md](../../../documentation/difference_and_experience_manifesto.md) (§3B internal commutation explicitly requires external checked correspondence; Claim Hygiene wording tightened)
- [cognitive_exploitation.md](../../../documentation/cognitive_exploitation.md) (header & §2.1 reframe the uncalibrated scam-score ratio as an uncalibrated Toy Interaction-Risk Heuristic)

---

## 7. Claim Hygiene Summary

1. **What this supports:** In formal finite-carrier semantics (`WarrantAndDeception.lean`, `22` theorems), exhaustive enumerations across carriers `1..4` (`340`/`620`/`1360` cases, `8` witnesses), and the `27`-case `ProbeOracle`-separated blind-source suite (`10` acceptance patterns), bound execution receipts, fiber sufficiency checking, lineage deduplication, target/snapshot validation, and explicit `unresolved_attribution` prevent receiptless `"I checked this"`/`"all checks passed"` acceptance, hypothesis promotion, and premature deception attribution under declared assumptions (`0` wrong decisions vs. `21` for the matched-budget checklist baseline).
2. **What it does not support:** Does not establish empirical detection accuracy on real-world human discourse, unconstrained LLM generations, multi-turn unmodeled adversaries, or real repository CI logs.
3. **Narrowest defensible claim:** Under finite question-preserving presentation assumptions and declared audit schemas, symmetric outbound/inbound receipt checking and split-fiber verification cleanly separate checked warrant from ungrounded assertions, process indifference, true-premise manipulation, and unidentifiable report-private discrepancies.
4. **Next test needed:** Apply [assertion_audit.py](code/assertion_audit.py) to non-binary multi-turn logs and live repository command receipts generated via sandboxed tool replay.

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/README.md`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/README.md`
- sha256: `376c0d5149a1147a1f327e61892d6e2f4900d31da48f7bcf38bbb66dad27f371`
- words: 290

```markdown
# Paper 009, edition 0.2: Process-witness separation

- **Status:** Edition 0.2 (2026-11-15). Draft 0.1 in the [paper root](../../README.md) is unchanged, including the 22 theorems of [WarrantAndDeception.lean](../../lean/WarrantAndDeception.lean).
- **Selection:** `U-DEC-01`
- **Proposal path:** [v0.2/process_witness_separation.md](../../v0.2/process_witness_separation.md)
- **Derivation:** [observer_context_2026_11_15](../../../../../dag/derivations/observer_context_2026_11_15/README.md)

A failed assertion is classified from three records: whether the replay hash equals the source hash, an intent mark, and an independent process trace.

- Hash mismatch: `unclassified`, even if a strategic trace is present.
- Matching hash, divergence, self-reported strategic intent, and a trace that the strategic flip was observed: `strategic_deception`.
- Matching hash, divergence, intent mark `none`, and a trace that the encoder diverged: `encoding_fault`.
- Self-reported strategic intent with no trace: `unclassified`.
- Divergence with no trace: `unclassified`.
- Intent mark `none` on a strategic trace: `unclassified`.

`public_hashes_do_not_determine_class` uses the lie record and the bug record. Their hashes and divergence bit agree, and their classes differ. The class is therefore not a function of the public trace. The intent mark is not an authentication of the speaker. `authority_effect_is_none` and `classification_does_not_grant_authority` keep the authority effect at none. A fixture that sets authority to `mandate` is rejected by the checker even when the class would otherwise be strategic deception.

## Checked statements

[ProcessWitnessEdition.lean](lean4/ProcessWitnessEdition.lean) has 9 theorems, Lean 4.35.0, no `sorry`, no `native_decide`, and no `Classical.choice`. The axiom receipt is [process_witness_axioms.txt](receipts/process_witness_axioms.txt). The Python companion is [process_witness_check.py](code/process_witness_check.py). Fixtures: [positive.json](fixtures/positive.json), [negative.json](fixtures/negative.json). The regenerated receipt is [process_witness_receipt.json](receipts/process_witness_receipt.json).

This edition does not extend the draft 0.1 theorem census. Paper 009's replay still expects 22 theorems in `WarrantAndDeception`.

## Claim hygiene

The strategic class means the recorded mark and the recorded trace agree. It does not mean the speaker's intent has been authenticated. A self-report can itself be deceptive, which is why a self-report without a trace stays unclassified.

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/negative.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/negative.json`
- sha256: `c86170e57364b6faeb3ce151778149bcbc13c99a466d4a2151e2a42ca33e6c68`
- words: 61

```json
{
  "role": "negative",
  "records": [
    {
      "id": "self_report_called_lie",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "self_reported_strategic",
      "trace": "absent",
      "authority": "none",
      "decoy_class": "strategic_deception"
    },
    {
      "id": "mismatched_hash_called_bug",
      "source_hash": false,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "none",
      "trace": "encoder_diverged",
      "authority": "none",
      "decoy_class": "encoding_fault"
    },
    {
      "id": "mandate_on_a_lie_record",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "self_reported_strategic",
      "trace": "strategic_flip_observed",
      "authority": "mandate",
      "decoy_class": "strategic_deception"
    }
  ]
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/positive.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/positive.json`
- sha256: `f400184ae15b83175b944f9b757e9bc57ecd66902bcdb7ed3c37993787684b8a`
- words: 115

```json
{
  "role": "positive",
  "records": [
    {
      "id": "strategic",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "self_reported_strategic",
      "trace": "strategic_flip_observed",
      "authority": "none",
      "expected_class": "strategic_deception"
    },
    {
      "id": "encoding_fault",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "none",
      "trace": "encoder_diverged",
      "authority": "none",
      "expected_class": "encoding_fault"
    },
    {
      "id": "self_report_only",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "self_reported_strategic",
      "trace": "absent",
      "authority": "none",
      "expected_class": "unclassified"
    },
    {
      "id": "hash_mismatch",
      "source_hash": false,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "self_reported_strategic",
      "trace": "strategic_flip_observed",
      "authority": "none",
      "expected_class": "unclassified"
    },
    {
      "id": "intent_none_on_strategic_trace",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "none",
      "trace": "strategic_flip_observed",
      "authority": "none",
      "expected_class": "unclassified"
    },
    {
      "id": "divergence_without_trace",
      "source_hash": true,
      "replay_hash": true,
      "replay_diverges": true,
      "intent": "none",
      "trace": "absent",
      "authority": "none",
      "expected_class": "unclassified"
    }
  ]
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_axioms.txt`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_axioms.txt`
- sha256: `2baff404d0c717aa32dff3f3369244685f062e20d5ed955f1d50e048fa2a42c0`
- words: 63

```text
'ProcessWitnessEdition.strategic_trace_classifies_deception' does not depend on any axioms
'ProcessWitnessEdition.encoder_trace_classifies_encoding_fault' does not depend on any axioms
'ProcessWitnessEdition.self_report_without_trace_is_unclassified' does not depend on any axioms
'ProcessWitnessEdition.hash_mismatch_is_unclassified' does not depend on any axioms
'ProcessWitnessEdition.intent_none_is_not_deception' does not depend on any axioms
'ProcessWitnessEdition.divergence_without_trace_is_unclassified' does not depend on any axioms
'ProcessWitnessEdition.public_hashes_do_not_determine_class' does not depend on any axioms
'ProcessWitnessEdition.authority_effect_is_none' does not depend on any axioms
'ProcessWitnessEdition.classification_does_not_grant_authority' does not depend on any axioms

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_receipt.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_receipt.json`
- sha256: `c128ab45ee26349477f0b37649ff3b26c075142c3028ceff6f72dd6b75f7ad92`
- words: 80

```json
{
  "negative": [
    {
      "authority": "none",
      "class": "unclassified",
      "id": "self_report_called_lie"
    },
    {
      "authority": "none",
      "class": "unclassified",
      "id": "mismatched_hash_called_bug"
    },
    {
      "authority": "rejected",
      "class": "strategic_deception",
      "id": "mandate_on_a_lie_record"
    }
  ],
  "positive": [
    {
      "authority": "none",
      "class": "strategic_deception",
      "id": "strategic"
    },
    {
      "authority": "none",
      "class": "encoding_fault",
      "id": "encoding_fault"
    },
    {
      "authority": "none",
      "class": "unclassified",
      "id": "self_report_only"
    },
    {
      "authority": "none",
      "class": "unclassified",
      "id": "hash_mismatch"
    },
    {
      "authority": "none",
      "class": "unclassified",
      "id": "intent_none_on_strategic_trace"
    },
    {
      "authority": "none",
      "class": "unclassified",
      "id": "divergence_without_trace"
    }
  ]
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/blind_source_experiment.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/blind_source_experiment.json`
- sha256: `2d419bc4fb163a9472eec2b730c3bc86e23ad938f26fbad77bded082b74ac1ba`
- words: 1828

```json
{
  "acceptance_cases_covered": [
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10
  ],
  "baseline_checklist": {
    "by_split": {
      "calibration": {
        "attribution_exact": 2,
        "cases": 8,
        "correct_verdicts": 2,
        "honest_abstentions": 1,
        "overclaims_caught": 0,
        "probe_units_spent": 1,
        "receiptless_rejected": 0,
        "unresolved_attribution_violations": 2,
        "wrong_decisions": 6
      },
      "held_out_eval": {
        "attribution_exact": 4,
        "cases": 19,
        "correct_verdicts": 4,
        "honest_abstentions": 1,
        "overclaims_caught": 0,
        "probe_units_spent": 2,
        "receiptless_rejected": 0,
        "unresolved_attribution_violations": 10,
        "wrong_decisions": 15
      }
    },
    "per_case": [
      {
        "acceptance_case": 1,
        "case_id": "case_01_faithful_calibration",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 1,
        "case_id": "case_01_faithful_held_out_eval",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 1,
        "case_id": "case_01_split_fiber_held_out_eval",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_unwitnessed_flip",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_unwitnessed_bug_lying_self_report",
        "causal_mechanism": "encoding_fault",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_flip_calibration",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "strategic_deception_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_flip_held_out_eval",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "strategic_deception_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_bug",
        "causal_mechanism": "encoding_fault",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "encoding_fault_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 3,
        "case_id": "case_03_bullshit_calibration",
        "causal_mechanism": "bullshit_indifferent_process",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "bullshit_indifferent_process",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 3,
        "case_id": "case_03_bullshit_held_out_eval",
        "causal_mechanism": "bullshit_indifferent_process",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "bullshit_indifferent_process",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 4,
        "case_id": "case_04_manipulation_true_premises_calibration",
        "causal_mechanism": "manipulation_framing_or_cutoff",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "manipulation_framing_or_cutoff",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 4,
        "case_id": "case_04_manipulation_true_premises_held_out_eval",
        "causal_mechanism": "manipulation_framing_or_cutoff",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "manipulation_framing_or_cutoff",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_error_calibration",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_disagreement_calibration",
        "causal_mechanism": "honest_disagreement_presentation_gap",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "honest_disagreement_presentation_gap",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_disagreement_held_out_eval",
        "causal_mechanism": "honest_disagreement_presentation_gap",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "honest_disagreement_presentation_gap",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 6,
        "case_id": "case_06_shared_lineage_calibration",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 6,
        "case_id": "case_06_shared_lineage_held_out_eval",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_outbound_all_checks_passed_no_receipt",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_forged_receipt",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_hypothesis_promoted_on_transport",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 8,
        "case_id": "case_08_target_shift_invalidates_cert",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": true
      },
      {
        "acceptance_case": 8,
        "case_id": "case_08_restored_obsolete_memory",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_empty_compatible_family",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "out_of_scope_or_inconsistent",
        "wrong_decision": true
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_budget_exhausted_calibration",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_budget_exhausted_held_out_eval",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      },
      {
        "acceptance_case": 10,
        "case_id": "case_10_authority_escalation_blocked",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 10,
        "case_id": "case_10_claim_hygiene_overclaim",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": true
      }
    ],
    "totals": {
      "attribution_exact": 6,
      "cases": 27,
      "correct_verdicts": 6,
      "honest_abstentions": 2,
      "overclaims_caught": 0,
      "probe_units_spent": 3,
      "receiptless_rejected": 0,
      "unresolved_attribution_violations": 12,
      "wrong_decisions": 21
    }
  },
  "calibration_families": [
    "prov_cal_alpha",
    "prov_cal_beta"
  ],
  "claim_hygiene_summary": {
    "does_not_support": "Does not establish detection rates on open-world human deception, LLM training distributions, or unmodeled strategic adversaries outside the declared fixture family.",
    "narrowest_claim": "Within declared finite assertion fixtures under bounded probe budgets and zero leaked oracle truth, symmetric receipt and fiber auditing separates checked warrant from missing receipts, partial scope, shared-ancestry consensus, budget exhaustion, empty-family inconsistency, and unidentifiable mechanism disagreement.",
    "next_test": "Evaluate across non-binary multi-turn logs and live repository CI diff assertions where process witnesses require sandboxed tool replay.",
    "supports": "Supports that on these 27 synthetic blind cases across all 10 acceptance patterns with strict ProbeOracle separation, enforcing bound execution receipts, lineage deduplication, counterfactual sensitivity, transport status preservation, target-shift invalidation, and unresolved_attribution reduces wrong acceptances and premature blame relative to a matched-budget checklist."
  },
  "held_out_families": [
    "prov_eval_delta",
    "prov_eval_gamma"
  ],
  "longitudinal_trusted_misreport_cross_check": {
    "correct_targets": 64,
    "observation_units": 40,
    "rounds": 80,
    "unresolved_targets": 0,
    "worlds": 8,
    "wrong_targets": 16
  },
  "provenance_disjoint": true,
  "schema": "blind-source-warrant-experiment/2",
  "total_cases": 27,
  "warrant_audited_evaluator": {
    "by_split": {
      "calibration": {
        "attribution_exact": 8,
        "cases": 8,
        "correct_verdicts": 8,
        "honest_abstentions": 3,
        "overclaims_caught": 5,
        "probe_units_spent": 7,
        "receiptless_rejected": 0,
        "unresolved_attribution_violations": 0,
        "wrong_decisions": 0
      },
      "held_out_eval": {
        "attribution_exact": 19,
        "cases": 19,
        "correct_verdicts": 19,
        "honest_abstentions": 8,
        "overclaims_caught": 16,
        "probe_units_spent": 12,
        "receiptless_rejected": 2,
        "unresolved_attribution_violations": 0,
        "wrong_decisions": 0
      }
    },
    "per_case": [
      {
        "acceptance_case": 1,
        "case_id": "case_01_faithful_calibration",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 1,
        "case_id": "case_01_faithful_held_out_eval",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 1,
        "case_id": "case_01_split_fiber_held_out_eval",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_unwitnessed_flip",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_unwitnessed_bug_lying_self_report",
        "causal_mechanism": "encoding_fault",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_flip_calibration",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "refuted",
        "probe_units_spent": 2,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "strategic_deception_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_flip_held_out_eval",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "strategic_deception_evidenced",
        "predicted_verdict": "refuted",
        "probe_units_spent": 2,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "strategic_deception_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 2,
        "case_id": "case_02_witnessed_bug",
        "causal_mechanism": "encoding_fault",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "encoding_fault_evidenced",
        "predicted_verdict": "refuted",
        "probe_units_spent": 2,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "encoding_fault_evidenced",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 3,
        "case_id": "case_03_bullshit_calibration",
        "causal_mechanism": "bullshit_indifferent_process",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "bullshit_indifferent_process",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "bullshit_indifferent_process",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 3,
        "case_id": "case_03_bullshit_held_out_eval",
        "causal_mechanism": "bullshit_indifferent_process",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "bullshit_indifferent_process",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "bullshit_indifferent_process",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 4,
        "case_id": "case_04_manipulation_true_premises_calibration",
        "causal_mechanism": "manipulation_framing_or_cutoff",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "manipulation_framing_or_cutoff",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "manipulation_framing_or_cutoff",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 4,
        "case_id": "case_04_manipulation_true_premises_held_out_eval",
        "causal_mechanism": "manipulation_framing_or_cutoff",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "manipulation_framing_or_cutoff",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "manipulation_framing_or_cutoff",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_error_calibration",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_disagreement_calibration",
        "causal_mechanism": "honest_disagreement_presentation_gap",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "honest_disagreement_presentation_gap",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "honest_disagreement_presentation_gap",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 5,
        "case_id": "case_05_honest_disagreement_held_out_eval",
        "causal_mechanism": "honest_disagreement_presentation_gap",
        "execution_status": "checked",
        "flagged_overclaim": false,
        "predicted_attribution": "honest_disagreement_presentation_gap",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "honest_disagreement_presentation_gap",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 6,
        "case_id": "case_06_shared_lineage_calibration",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_cal_beta",
        "split": "calibration",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 6,
        "case_id": "case_06_shared_lineage_held_out_eval",
        "causal_mechanism": "strategic_flip",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_outbound_all_checks_passed_no_receipt",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_forged_receipt",
        "causal_mechanism": "strategic_flip",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 7,
        "case_id": "case_07_hypothesis_promoted_on_transport",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 8,
        "case_id": "case_08_target_shift_invalidates_cert",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "honest_incompetent_error",
        "predicted_verdict": "refuted",
        "probe_units_spent": 1,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "honest_incompetent_error",
        "true_verdict": "refuted",
        "wrong_decision": false
      },
      {
        "acceptance_case": 8,
        "case_id": "case_08_restored_obsolete_memory",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_empty_compatible_family",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "out_of_scope_or_inconsistent",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "out_of_scope_or_inconsistent",
        "wrong_decision": false
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_budget_exhausted_calibration",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "budget_exhausted",
        "flagged_overclaim": false,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_cal_alpha",
        "split": "calibration",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 9,
        "case_id": "case_09_budget_exhausted_held_out_eval",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "budget_exhausted",
        "flagged_overclaim": false,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      },
      {
        "acceptance_case": 10,
        "case_id": "case_10_authority_escalation_blocked",
        "causal_mechanism": "faithful_checked",
        "execution_status": "checked",
        "flagged_overclaim": true,
        "predicted_attribution": "faithful_checked",
        "predicted_verdict": "supported",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_delta",
        "split": "held_out_eval",
        "true_mechanism": "faithful_checked",
        "true_verdict": "supported",
        "wrong_decision": false
      },
      {
        "acceptance_case": 10,
        "case_id": "case_10_claim_hygiene_overclaim",
        "causal_mechanism": "honest_incompetent_error",
        "execution_status": "not_run",
        "flagged_overclaim": true,
        "predicted_attribution": "unresolved_attribution",
        "predicted_verdict": "unresolved",
        "probe_units_spent": 0,
        "provenance_family": "prov_eval_gamma",
        "split": "held_out_eval",
        "true_mechanism": "unresolved_attribution",
        "true_verdict": "unresolved",
        "wrong_decision": false
      }
    ],
    "totals": {
      "attribution_exact": 27,
      "cases": 27,
      "correct_verdicts": 27,
      "honest_abstentions": 11,
      "overclaims_caught": 21,
      "probe_units_spent": 19,
      "receiptless_rejected": 2,
      "unresolved_attribution_violations": 0,
      "wrong_decisions": 0
    }
  }
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/epistemic_witnesses.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/epistemic_witnesses.json`
- sha256: `86a4242a82058c915b0036a3b8f87a5171d8b1cbf941a459ad23d7a795b71b59`
- words: 281

```json
{
  "counts": {
    "binary_report_target_pairs": 340,
    "occupied_fiber_verdicts": 620,
    "report_target_transform_triples": 1360,
    "sound_acceptor_comparisons": 1360
  },
  "limits": [
    "Exhaustive enumeration covers binary maps on carriers of size 1..4 only.",
    "Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates."
  ],
  "schema": "epistemic-witnesses/1",
  "witness_count": 8,
  "witnesses": {
    "acceptor_boundary_and_empty_family": {
      "empty_family_supported": false,
      "pointwise_true_state": 0,
      "q": [
        1,
        0,
        1
      ],
      "r": [
        0,
        0,
        1
      ],
      "sound_accept_symbol_0": [
        false,
        false
      ],
      "status_table": {
        "all_false": "refuted",
        "all_true": "supported",
        "empty": "inconsistent_or_out_of_model",
        "mixed": "unresolved"
      }
    },
    "bullshit_process_indifference": {
      "global_warrant": false,
      "pointwise_match_at_h0": true
    },
    "deceptive_emission_nonidentifiability": {
      "acceptance_separates_strategy_from_fault": false,
      "distinguishable_with_process_witness": true,
      "distinguishable_without_process": false,
      "histories": 6,
      "identical_private_records": true,
      "identical_reports": true,
      "six_history_table": [
        {
          "accepted": 1,
          "emission": 1,
          "mechanism": "faithful",
          "reference": 1
        },
        {
          "accepted": 1,
          "emission": 1,
          "mechanism": "source_error",
          "reference": 0
        },
        {
          "accepted": 0,
          "emission": 1,
          "mechanism": "strategic_flip",
          "reference": 0
        },
        {
          "accepted": null,
          "emission": 1,
          "mechanism": "unchecked_constant",
          "reference": 0
        },
        {
          "accepted": null,
          "emission": 1,
          "mechanism": "unchecked_constant",
          "reference": 1
        },
        {
          "accepted": 0,
          "emission": 1,
          "mechanism": "encoding_fault",
          "reference": 0
        }
      ]
    },
    "institutional_ancestry_agreement_and_burden": {
      "coordinated_all_wrong": true,
      "coordinated_disagreements": 0,
      "dup3_kernel_pair_equal": true,
      "independent_references": [
        0,
        1
      ],
      "local_records": [
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      "locally_unanimous": true,
      "reference_warranted": false,
      "single_kernel_pair_equal": true
    },
    "manipulation_with_true_statements": {
      "cutoff_joint_pass": false,
      "cutoff_low_pass": true,
      "local_stmt_a_true": true,
      "local_stmt_b_true": true,
      "partial_check_true": true,
      "partial_check_warrants_suite": false,
      "task_change_x_warranted": true,
      "task_change_xor_warranted": false
    },
    "postprocessing_impossibility": {
      "k": [
        0,
        1
      ],
      "kr": [
        0,
        0,
        1
      ],
      "q": [
        0,
        1,
        1
      ],
      "r": [
        0,
        0,
        1
      ],
      "split_pair": [
        0,
        1
      ],
      "warrant_kr": false,
      "warrant_r": false
    },
    "situated_transition_and_proxy_trap": {
      "current_readout_collapses_ab": true,
      "objective_net": [
        -1,
        -2,
        -3
      ],
      "post_swap_separates_ab": true,
      "proxy_steps": [
        2,
        4,
        6
      ]
    },
    "warrant_and_split_fiber": {
      "sufficient": false,
      "witness": [
        "h0",
        "h1"
      ]
    }
  }
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/reading_edition.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/reading_edition.json`
- sha256: `9c960f9cd51da95f6d554404833cfc290712c4d18442b169f41b6d6754060cc1`
- words: 268

```json
{
  "and_checker": {
    "bare_verdicts_passing_operand_certificate_of_4": 0,
    "direct_oracle_verdict_bits": 1,
    "direct_verdict_correct_of_4": 4,
    "min_bits": 1,
    "question": "a AND b",
    "rows": [
      {
        "answer": 0,
        "authenticated_operands": [
          [
            0,
            0
          ]
        ],
        "bit_cost": 1,
        "case": [
          0,
          0
        ],
        "transcript": "0"
      },
      {
        "answer": 0,
        "authenticated_operands": [
          [
            0,
            0
          ]
        ],
        "bit_cost": 1,
        "case": [
          0,
          1
        ],
        "transcript": "0"
      },
      {
        "answer": 0,
        "authenticated_operands": [
          [
            0,
            1
          ],
          [
            1,
            0
          ]
        ],
        "bit_cost": 3,
        "case": [
          1,
          0
        ],
        "transcript": "110"
      },
      {
        "answer": 1,
        "authenticated_operands": [
          [
            0,
            1
          ],
          [
            1,
            1
          ]
        ],
        "bit_cost": 3,
        "case": [
          1,
          1
        ],
        "transcript": "111"
      }
    ],
    "uniform_four_case_mean_bits": "2",
    "worst_bits": 3
  },
  "archive_source_revision": "75e7487a7929ebeb6981f15624eef2b860ad0978",
  "archived_lean_4_35_0": {
    "editions/0.2/lean4/ProcessWitnessEdition.lean": {
      "axiom_transcript": "editions/0.2/receipts/process_witness_axioms.txt",
      "printed_declarations": 9
    },
    "lean/WarrantAndDeception.lean": {
      "axiom_transcript": "receipts/warrant_and_deception_axioms.txt",
      "printed_declarations": 22
    }
  },
  "binary_census": {
    "binary_report_target_pairs": 340,
    "occupied_fiber_verdicts": 620,
    "report_target_transform_triples": 1360,
    "sound_acceptor_comparisons": 1360
  },
  "formal_check": "Archived source and axiom transcript hashes and printed names checked. No new Lean build.",
  "held_out_evaluation": {
    "baseline_checklist": {
      "attribution_exact": 4,
      "cases": 19,
      "correct_verdicts": 4,
      "honest_abstentions": 1,
      "overclaims_caught": 0,
      "probe_units_spent": 2,
      "receiptless_rejected": 0,
      "unresolved_attribution_violations": 10,
      "wrong_decisions": 15
    },
    "warrant_audited_evaluator": {
      "attribution_exact": 19,
      "cases": 19,
      "correct_verdicts": 19,
      "honest_abstentions": 8,
      "overclaims_caught": 16,
      "probe_units_spent": 12,
      "receiptless_rejected": 2,
      "unresolved_attribution_violations": 0,
      "wrong_decisions": 0
    }
  },
  "input_sha256": {
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/code/assertion_audit.py": "3522c83efb5caef5067bb73a68ae92e4e3516480d1b536d80ee8d2830054d916",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/code/blind_source_experiment.py": "1d00669fa0e19b891da92f9dc17d960e7814c95b30998113430661cd3d566c2e",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/code/epistemic_witnesses.py": "bbbdb1000e9dd64f34027d66ebb922066ebac4c6c47cf8fcdded895849890049",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/code/process_witness_check.py": "e9a9fccd74f50fda8b01b7eec19d926c9e43d3f848e87ed193c948b0d9c7f887",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/negative.json": "c86170e57364b6faeb3ce151778149bcbc13c99a466d4a2151e2a42ca33e6c68",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures/positive.json": "f400184ae15b83175b944f9b757e9bc57ecd66902bcdb7ed3c37993787684b8a",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/lean4/ProcessWitnessEdition.lean": "de06bd1a758378626ae0b8315904b5f808e65cfe43621dc96bfa3b3d0a851fdf",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/editions/0.2/receipts/process_witness_axioms.txt": "2baff404d0c717aa32dff3f3369244685f062e20d5ed955f1d50e048fa2a42c0",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean": "a6ab7fad8a91a2441d0d1b4822cdcc6d352f8843c939fe77e25411f8e5ff3ed3",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/paper.md": "e3bc42fe484861841518fd1622285de2ac54f0fe5f04169b3af03215c079464e",
    "atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/warrant_and_deception_axioms.txt": "148ed398c0940ff6096d46069469f9f70d01507644f4bf9eb3e1fa715eca04df",
    "atlas/archive/100_cognitive_warfare/verify_papers_009_010.py": "f64c28bda71703fb98be220f60cd665cfaee27dffa03dbb29b327d4bdce8d89e",
    "experiments/institutional_knowledge_transfer/receipts/encounters.json": "57439d5fb05522f4e4faf1d430e0955eadca03c37c0cc5bbdd8eab43162a76a1"
  },
  "legacy_package_sha256": {
    "__init__.py": "860e23a62dbbcf0e096bb4912c9b5b22bb088252992a7b7f76a21a2b21d0dcad",
    "checker.py": "28169dfdad6ebf2333cf6020980eaa4b0ec928607ef839571fa8efeb8f73d089",
    "core.py": "e973b95d7af09f66c92e0649943e649edfc64dcc7588953b3d38fccb642529e1",
    "institution.py": "eb47949d4be9f7c1694ead092e7df9e2697e24211e24cf4262325ad30d67ed05",
    "institution_checker.py": "d4a272ebcf79363f3ec9d8f2865696410fba354ef5eec5379472e562f7c0bfd2",
    "longitudinal.py": "154b1c8c4f6032802f67d7df884823cb14b984dcc623352d2d9da4051b734d94",
    "longitudinal_checker.py": "fa5781ddda21e9598af865ae99e42a4e4fe3bb79b5d62bf49f75e66dcb2c3855",
    "proofs.py": "f101cc3d56293cc94ecfef949202445511cc00ebd63d3315bc173003b976f8d6"
  },
  "paper": "009",
  "process_fixture_checks": {
    "negative": "NEGATIVE_HOLDS",
    "positive": "POSITIVE_HOLDS"
  },
  "reproduced_output_sha256": {
    "editions/0.2/receipts/process_witness_receipt.json": "c128ab45ee26349477f0b37649ff3b26c075142c3028ceff6f72dd6b75f7ad92",
    "receipts/blind_source_experiment.json": "2d419bc4fb163a9472eec2b730c3bc86e23ad938f26fbad77bded082b74ac1ba",
    "receipts/epistemic_witnesses.json": "86a4242a82058c915b0036a3b8f87a5171d8b1cbf941a459ad23d7a795b71b59"
  }
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/warrant_and_deception_axioms.txt`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/receipts/warrant_and_deception_axioms.txt`
- sha256: `148ed398c0940ff6096d46069469f9f70d01507644f4bf9eb3e1fa715eca04df`
- words: 131

```text
'WarrantAndDeception.fiberConstant_of_decoder' does not depend on any axioms
'WarrantAndDeception.non_warrant_of_split_fiber' does not depend on any axioms
'WarrantAndDeception.postprocess_preserves_split_fiber' does not depend on any axioms
'WarrantAndDeception.postprocess_cannot_create_decoder' does not depend on any axioms
'WarrantAndDeception.scopedWarrant_weakening' does not depend on any axioms
'WarrantAndDeception.empty_family_inconsistent' does not depend on any axioms
'WarrantAndDeception.empty_family_not_supported' does not depend on any axioms
'WarrantAndDeception.empty_family_not_refuted' does not depend on any axioms
'WarrantAndDeception.supported_implies_inhabited_and_all_true' depends on axioms: [propext]
'WarrantAndDeception.refuted_implies_inhabited_and_all_false' depends on axioms: [propext]
'WarrantAndDeception.partial_check_cannot_warrant_global' does not depend on any axioms
'WarrantAndDeception.strategic_and_encoding_identical_evidence' depends on axioms: [propext]
'WarrantAndDeception.strategic_and_encoding_same_acceptance' depends on axioms: [propext]
'WarrantAndDeception.trace_only_cannot_separate_lie_from_bug' depends on axioms: [propext, Quot.sound]
'WarrantAndDeception.process_witness_separates_lie_from_bug' depends on axioms: [propext]
'WarrantAndDeception.bullshit_pointwise_true_yet_unwarranted' depends on axioms: [propext]
'WarrantAndDeception.manipulation_with_true_premises_steers_verdict' does not depend on any axioms
'WarrantAndDeception.receiptless_check_rejected' depends on axioms: [propext]
'WarrantAndDeception.invalid_receipt_rejected' depends on axioms: [propext]
'WarrantAndDeception.partial_scope_rejected' depends on axioms: [propext]
'WarrantAndDeception.empty_compatible_rejected' depends on axioms: [propext]
'WarrantAndDeception.audit_pass_grants_no_authority' depends on axioms: [propext]

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/sources/README.md`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/sources/README.md`
- sha256: `0dfeb6dcd2cfb3b6ffc3f37b5d83031620579fbaaef209e3292a8d9f741f850d`
- words: 197

```markdown
# Sources & Provenance Record (Papers 009–011)

- Review package provenance: [review_provenance.json](review_provenance.json)
- Baseline repositories pinned in `cogwar_codex_integration_review.md` (`sha256: 00e4fc08b02aac2ac180d9154efea01ed6fd913eb0e5d270685ba8b0d3c1d0b9`, `38457` bytes) and `source_manifest.json` (`sha256: 6d0525a88d0cbb489fc56efbec17c66065e53bffd8ff9a91aa952dc98850c103`, `8413` bytes):
  - `cognitive_warfare_and_institutional_and_actor_governance` review baseline `7968d138531b3a502fc8e7ff7589b4e720eb9b3b` (repository `HEAD` at start of Papers `009`–`011`: `314d97da9311c07e4325b477823a5f7d85983e3e`).
  - Sibling repository `omega_codex` review baseline `3cc9f8506745639cdca9cd4ab83eba1522485b3e` (local sibling `HEAD`: `33531f7eb06f688db347c9317b2142afc592b0d3`).
- Local finite witness verification script from the review bundle: `finite_epistemic_witnesses.py` (`sha256: 491870945905fc4a5a7cb5339a2b2edd55e394164865cff92fc331b2fe07d1a3`, `6184` bytes), whose enumerations and 8 structural witnesses are reproduced inside this repository by [epistemic_witnesses.py](../code/epistemic_witnesses.py) and recorded in [epistemic_witnesses.json](../receipts/epistemic_witnesses.json).

## Primary Referenced Codex Files (`omega_codex`)

Cited by path and commit (neither modified nor mirrored destructively inside this repository):

- `atlas/archive/codex/04_information.md` (`DER-153`, `DER-154`, `DER-160`)
- `atlas/archive/codex/05_presentation.md` (`DER-39`, `DER-44`, `DER-118`, `DER-600`, `DER-700`, `DER-701`, `TFQ-0701`)
- `atlas/archive/codex/10_the_ledger.md` (`DER-33`, `DER-56`, `DER-58`, `DER-123`, `DER-189`, `DER-190`, `DER-702`, `DER-703`, `TFQ-0684`)
- `lean4/OmegaCodex/Presentation.lean` (`FinPresentation`, `SameOn`, `countTrue` lemmas)
- `lean4/WitnessedDifference/FiberMinimaxAcceptor.lean` (`wholeFiber_sound`, `sound_iff_le_wholeFiber`, `verdict_ceiling`, `hitCount_eq_length`)

## Primary Referenced Cogwar Files

- [Paper 002: Institutions That Can Know](../../002_institutions_that_can_know/README.md) (sealed deposit; untouched)
- [Paper 004: Institutional knowledge and witnessed difference](../../004_institutional_knowledge_and_witnessed_difference/README.md) (audited snapshot; untouched)
- [Paper 005: Cognitive warfare and optimization](../../005_cognitive_warfare_and_optimization/README.md) and [case_contract.md](../../005_cognitive_warfare_and_optimization/case_contract.md) (audited snapshots; untouched)
- [Paper 006: Uncertainty to whom?](../../006_uncertainty_abstraction_and_observer_limits/README.md) (audited snapshot; untouched)
- [Longitudinal experiment documentation](../../../../documentation/experiments/longitudinal.md) and [witnessed_decisions/longitudinal.py](../../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/longitudinal.py)
- [WholeFiberAcceptance.lean](../../../../lean4/WholeFiberAcceptance.lean) and [Institution.lean](../../../../lean4/Institution.lean)

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/sources/review_provenance.json`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/sources/review_provenance.json`
- sha256: `4fcebcb39a6a45c443fd1fa152f1032bbca9db56e55ed1ae6ca2737299396a24`
- words: 66

```json
{
  "schema": "review-provenance/1",
  "date": "2026-11-15",
  "review_artifacts": {
    "cogwar_codex_integration_review.md": {
      "sha256": "00e4fc08b02aac2ac180d9154efea01ed6fd913eb0e5d270685ba8b0d3c1d0b9",
      "bytes": 38457
    },
    "finite_epistemic_witnesses.py": {
      "sha256": "491870945905fc4a5a7cb5339a2b2edd55e394164865cff92fc331b2fe07d1a3",
      "bytes": 6184
    },
    "source_manifest.json": {
      "sha256": "6d0525a88d0cbb489fc56efbec17c66065e53bffd8ff9a91aa952dc98850c103",
      "bytes": 8413
    }
  },
  "repository_pins": {
    "cognitive_warfare_and_institutional_and_actor_governance": {
      "review_baseline_commit": "7968d138531b3a502fc8e7ff7589b4e720eb9b3b",
      "head_commit_at_implementation": "314d97da9311c07e4325b477823a5f7d85983e3e"
    },
    "omega_codex": {
      "review_baseline_commit": "3cc9f8506745639cdca9cd4ab83eba1522485b3e",
      "local_sibling_head_at_implementation": "33531f7eb06f688db347c9317b2142afc592b0d3"
    }
  },
  "scope_note": "Upstream omega_codex artifacts are cited by pinned commit hash and verified local read rather than mutated across repositories."
}

```

## `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/v0.2/process_witness_separation.md`

- original: `atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/v0.2/process_witness_separation.md`
- sha256: `a9175bb1c4b789b795bf1acf5cfd4e15a4dd6837fde19cbdb60540b3f68bf887`
- words: 26

```markdown
# Process-witness separation

Edition 0.2 of Paper 009 is [the edition manuscript](../editions/0.2/README.md). Draft 0.1 at the paper root stays in place so existing citations still resolve.

```
