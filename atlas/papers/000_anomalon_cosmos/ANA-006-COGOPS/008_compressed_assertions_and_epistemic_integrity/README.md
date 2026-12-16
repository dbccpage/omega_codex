# Paper 009: Compressed Assertions, Warrant, and Deceptive Presentations

- **Status:** Active implementation paper (draft 0.1, 2026-11-15)
- **Role:** Bridges cogwar Papers `004`–`006` and [longitudinal experiment](../../../documentation/experiments/longitudinal.md) with `omega_codex` Chapters `04`, `05`, and `10` (`omega_codex@3cc9f8506745639cdca9cd4ab83eba1522485b3e`, sibling `HEAD` `33531f7eb06f688db347c9317b2142afc592b0d3`).
- **Companions:** [Paper 010](../010_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md) (situated inquiry & feedback coupling), [Paper 011](../011_institutions_shared_warrant_and_suppression_of_correction/README.md) (institutions, shared warrant, and dissent suppression), [Papers 009–011 index](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/papers_009_011.md).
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
