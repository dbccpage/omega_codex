# Paper 010: Situated Inquiry: Coupling, Feedback, and Retained Distinctions

- **Status:** Active companion paper (draft 0.1, 2026-11-15)
- **Role:** Formalizes 4E separation, cached-intuition vs. checked evaluation, task-coupling ("flow") vs. task-selection orthogonality, resource exhaustion without false refutation, and a bounded engineering proxy-pursuit model without clinical reduction.
- **Companions:** [Paper 009](../009_compressed_assertions_and_epistemic_integrity/README.md) (warrant & deceptive presentations), [Paper 011](../011_institutions_shared_warrant_and_suppression_of_correction/README.md) (institutions & dissent suppression), [Papers 009–011 index](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/papers_009_011.md).

---

## 1. Structural Separation Without Holistic Conflation (`A0`, `A1`)

The Lean 4 formalization [SituatedInquiry.lean](lean/SituatedInquiry.lean) (`14` theorems, zero `sorry`, verified under Lean `v4.35.0`; axiom profile in [situated_inquiry_axioms.txt](receipts/situated_inquiry_axioms.txt)) and executable finite check [situated_inquiry_check.py](code/situated_inquiry_check.py) (receipt in [situated_inquiry_receipt.json](receipts/situated_inquiry_receipt.json)) distinguish four aspects often lumped together under "4E cognition":

| Dimension | Formal Model & Mechanism | Lean Theorem in [SituatedInquiry.lean](lean/SituatedInquiry.lean) | Finite Witness in [situated_inquiry_receipt.json](receipts/situated_inquiry_receipt.json) |
| --- | --- | --- | --- |
| **Enacted** | Action–observation coupling resolves pairs indistinguishable from static passive readouts | `enacted_coupling_breaks_static_readout`, `no_static_decoder_recovers_enacted_step` | `static_collapses_pair: true`, `enacted_separates_pair: true` |
| **Embodied** | Resource exhaustion (`budget < needed`) limits inquiry to abstention without flipping `supported` vs. `refuted` | `budget_exhaustion_not_refuted`, `budget_exhaustion_not_supported` | `budget` `0..1` -> `refused_budget`; `budget` `2..3` -> `evaluated_supported` |
| **Extended** | External records require calibration, ledger linkage, and scope matching even when the stored bit is true | `uncalibrated_record_rejected_even_if_true_bit`, `unlinked_record_rejected_even_if_true_bit` | `valid_ext: admissible=true`; `uncalibrated_true_bit`, `unlinked_true_bit`, `wrong_scope_true_bit` all `admissible=false` |
| **Embedded** | Cached contextual heuristics (`cached_accuracy = 1.0` in training) fail under context shift (`0.0`) unless checked against an oracle (`1.0`) | `intuition_accurate_in_training_fails_under_shift` | `training_ctx: 1.0/1.0`, `shifted_ctx: cached=0.0, checked=1.0` |

---

## 2. Task Coupling ("Flow") Is Orthogonal to Task Selection (`A0`, `A1`, `A3`)

Unqualified claims treating flow as an intrinsically valid state or calibrating a geodesic equation on a cognitive tangent bundle fail when tested against negative-value proxy tasks:

- `matched_cadence_opposite_task_value` ([SituatedInquiry.lean](lean/SituatedInquiry.lean)) establishes within finite transition steps that identical local cadence/coupling scores can realize opposite external objective values (`+1` vs. `-1`).
- Evaluating the illustrative `flow_score = σ(...)` formula and heuristic cutoff `0.7` across `3` coupling regimes (`smooth_tight`: `0.868756`, `moderate_drift`: `0.753989`, `interrupted_high_load`: `0.24232`) for both `productive_task` (`step_objective_delta = +1`) and `proxy_distractor_task` (`-1`) gives **`positive_tasks_above_0_7: 2` and `negative_tasks_above_0_7: 2` (`threshold_0_7_separates_task_value: false`)** in [situated_inquiry_receipt.json](receipts/situated_inquiry_receipt.json).
- These artifacts support the errata clarifications applied to [cognitive_obstruction_modeling.md](../../../documentation/cognitive_obstruction_modeling.md) (§11 Riemannian tangent-bundle metaphor reframed as unverified illustrative framing) and [basis_flow_state.jsonl](../../../documentation/basis_flow_state.jsonl) (`"calibration_status": "uncalibrated_heuristic_cutoff"` attached to `flow_score ≥ 0.7`).

---

## 3. Bounded Proxy-Pursuit Hypothesis vs. Clinical Addiction (`A0`, `A1`, `A3`)

An engineering hypothesis is testable without importing neurobiology or clinical addiction claims: when a feedback loop measures only positive local proxy increments while external objective value declines, an un-audited policy continues repeating the loop indefinitely:

- Formally: `proxy_positive_while_objective_declines` and `persistent_proxy_loop_after_steps` (axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`) plus `proxy_loop_internal_exit_blind` (constructive `decide`, zero custom/classical axioms, showing a `4`-step finite transition loop reaching `proxy = 8`, `obj = -4`, `proxyInternalExit = false`, and `auditedExternalExit (-3) = true`) capture infinite or internal-exit-blind proxy-locked pursuit despite net objective degradation.
- In finite `8`-step horizon comparisons ([situated_inquiry_receipt.json](receipts/situated_inquiry_receipt.json)):
  - On `proxy_trap` (proxy `+2/step`, objective `-1/step`): `proxy_locked` accumulates `cum_proxy = 16`, `cum_obj = -8` over `8` steps; `naive_short_cutoff` halts at step `1` (`cum_obj = -1`); `audited_window` halts at review step `4` (`cum_obj = -4`, `cum_proxy = 8`).
  - On `legitimate_delayed_payoff` (costly upfront steps before delayed payoff): `naive_short_cutoff` prematurely terminates at step `1` (`cum_obj = -1`), whereas both `proxy_locked` and `audited_window` finish step `8` with `cum_obj = 17`.

This shows in a finite engineering transition model that an explicit audit window (`audited_window`) bounds sustained objective loss better than an un-audited proxy policy while preserving delayed-payoff completion where a short greedy cutoff fails prematurely — strictly as a discrete policy design property, **not** a clinical theory of human behavioral addiction.

---

## 4. Pedagogy Transfer, Urgency vs. Resource Limits, and Forced-ODE Qualification (`A0`, `A1`)

Three additional situated boundary checks are formalized in [SituatedInquiry.lean](lean/SituatedInquiry.lean) and simulated in `run_pedagogy_urgency_and_forcing_checks()` ([situated_inquiry_receipt.json](receipts/situated_inquiry_receipt.json)):

- **Pedagogy (`rehearsal_succeeds_locally_fails_transfer`):** Answer-locked rehearsal achieves `1.0` accuracy on `rehearsed_accuracy` yet `0.0` on `transfer_accuracy`, whereas structural rule invariance retains `1.0` across representation shift.
- **Urgency vs. physical boundary (`manufactured_urgency_distinguished_from_genuine_limit`):** Genuine resource insufficiency (`steps_available = 1 < steps_required = 3`) yields `honest_budget_refusal`; adversary-manufactured urgency bypassing an available audit (`3 >= 3`, `bypass_audit = true`) induces `manufactured_bypass_risk`, avoided by `audited_execution`.
- **Forced-ODE non-geodesic qualification (`zero_friction_forced_not_geodesic`):** In finite tangent force balance `accel + gamma * vel = minus_grad_v`, setting `gamma = 0.0` with non-zero drive `minus_grad_v = -2.5` yields `accel = -2.5` (`is_geodesic = false`), correcting unconstrained "low-friction geodesic flow" claims in [cognitive_obstruction_modeling.md](../../../documentation/cognitive_obstruction_modeling.md) §11.

---

## 5. Claim Hygiene Summary

1. **What this supports:** Supports `14` Lean invariants and finite transition checks separating 4E roles (enacted readout, finite budget abstention, external record admissibility, shifted cached heuristics), non-separation of task value by uncalibrated flow cutoff `0.7`, objective loss vs. delayed-payoff tradeoffs across three stopping policies (`proxy_locked`, `naive_short_cutoff`, `audited_window`) and explicit transition-loop exit blindness, pedagogy transfer vs. rehearsal, genuine vs. manufactured urgency, and the zero-friction forced-ODE non-geodesic qualification.
2. **What it does not support:** Does not support clinical or biological claims about human flow psychology, addiction neurochemistry, Riemannian cognitive manifolds, or empirical calibration of `basis_flow_state.jsonl` weights.
3. **Narrowest defensible claim:** Within finite transition models and receipt-bound external memory rules, action-observation cadence and immediate proxy feedback neither verify external record admissibility nor diagnose task selection value.
4. **Next test needed:** Measure whether adaptive audit-window placement improves cumulative objective returns across stochastic delayed-payoff benchmarks with noisy external objective signals.

## 6. Applied Companion: Anomalon Pedagogy Strategy

The [Anomalon Pedagogy Strategy](anomalon_pedagogy_strategy.md) turns the distinction between rehearsal and transfer into a lesson-design question. Learners first predict an observable result, then use a control to see what changes, and finally apply the same distinction in a new example. A transfer check changes the representation so a correct answer requires more than remembering the original response. Engagement counts describe how people use the lesson. A new-case response tests whether they can apply the distinction.

Paper 010 supplies a finite counterexample in which rehearsal succeeds locally and fails under a representation shift. The [APS prototype and review](../../../dag/derivations/anomalon_pedagogy/aps/README.md) supply a delivery structure and provisional examples. Reader learning and the effect of the delivery sequence remain empirical questions.
