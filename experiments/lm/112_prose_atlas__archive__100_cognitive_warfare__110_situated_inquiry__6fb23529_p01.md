# prose bundle for atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions

Part 1. Unique sources: 6.

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/anomalon_pedagogy_strategy.md`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/anomalon_pedagogy_strategy.md`
- sha256: `07ac6295ea523699c033b5699a36802c2dc16694c4adf0be0eaf468fd6b10d46`
- words: 428

```markdown
# Anomalon Pedagogy Strategy (APS) v0.1

**Restoration status:** Approved draft work recovered and reviewed; [scope and validation](../../../dag/derivations/anomalon_pedagogy/aps/review/report.md). The site and QM examples remain provisional.

APS is a reusable delivery method: earn attention with a concrete question, give the reader a useful result quickly, and let them choose how far to explore.

**Current scope:** a structure Claude can populate with the author's existing mathematics and physics. Threads is the invitation; a small interactive website is the destination. This supersedes the earlier plan for a 66-post course and a classbook. The author owns the scientific argument. APS organizes its presentation and makes its support inspectable.

Start with the [Claude handoff](../../../dag/derivations/anomalon_pedagogy/aps/claude_handoff.md), then open the [working delivery prototype](../../../dag/derivations/anomalon_pedagogy/aps/site/dist/index.html) through the [local preview instructions](../../../dag/derivations/anomalon_pedagogy/aps/site/README.md). Its token-box example is deliberately illustrative. The author's approved L1-to-Everett sources have **not** been loaded into this delivery system.

| Deliverable | Purpose |
|---|---|
| [Delivery strategy](../../../dag/derivations/anomalon_pedagogy/aps/strategy.md) | Threads-to-website reader journey, pacing, retention and three application boundaries |
| [Claude handoff](../../../dag/derivations/anomalon_pedagogy/aps/claude_handoff.md) | Copyable instructions for adapting supplied material without inventing or re-deriving claims |
| [Content contract](../../../dag/derivations/anomalon_pedagogy/aps/content_contract.md) | Reusable fields, claim/source references, interaction constraints and acceptance criteria |
| [Editable content](../../../dag/derivations/anomalon_pedagogy/aps/site/content.json) | One authoring file drives the working site and both downloadable companions |
| [Local site](../../../dag/derivations/anomalon_pedagogy/aps/site/README.md) | Mobile-first prototype; predictions, reveals, control, sources, math and resume |
| Hosting and launch | Deferred; no hosting guide or deployment is claimed by this restoration |
| [Review status](../../../dag/derivations/anomalon_pedagogy/aps/review/report.md) | Work completed before the scope correction, validation and remaining obligations |

The authoring loop is **orient → make relevant → invite prediction → show the example → explain the change → retrieve → transfer → offer the next step**. It is a design loop, not eight mandatory screens. A short experience may combine several steps.

One post or screen should make one main conceptual move. Put its necessary boundary next to it. Use familiar examples before terminology. Deliver the answer to a curiosity hook, retain a stable reference example, and provide natural stopping points. Short pacing is a hypothesis to evaluate; APS makes no universal attention-span or dopamine claim.

| Application | What successful communication enables |
|---|---|
| Teaching | Explain and apply the distinction in a new case |
| Anomalon MVP | Understand the capability, observed evidence, limitations and useful next action |
| Adult dating | Express interest, assess compatibility and choose freely |

Views, clicks, session length and replies are diagnostics. They are not proof of learning, value, attraction or consent. APS v0.1 establishes an authoring and delivery structure; effectiveness remains to be measured.

```

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md`
- sha256: `61eeecaf40289082758c1b1f6af7a298534da80b0e2e7d2b51dddaea4d84d86d`
- words: 1320

```markdown
# Situated Inquiry, Coupling, Feedback, and Retained Distinctions

Paper 010 · Omega Codex reading edition · November 2026

## Abstract

A learner completes a familiar task smoothly. What could an observer infer about the value of the task or the learner's ability to repeat it elsewhere? We give finite examples in which identical local feedback accompanies opposite objective changes, and perfect rehearsal accompanies failure on every translated input. A four-step audit distinguishes a persistent loss from one delayed payoff in the archived examples. Extending the comparison to all 256 eight-step sequences with increments of −1 or +4 identifies its cost. The audit stops 16 sequences early, including 11 that would have ended with a gain. The result specifies what a particular stopping rule can detect on the given terms. [Reading-edition receipt](receipts/reading_edition.json)

## What can a participant observe?

Consider a checker and a participant who can act, receive a signal, and retain a record. The parties must specify the question, the available operation, the cost they can pay and how a later reader will interpret the result. The four roles often grouped under “4E cognition” can change different parts of this arrangement. Each row below changes one part of a finite example. [Model](lean/SituatedInquiry.lean) · [Executed cases](receipts/situated_inquiry_receipt.json)

| Role | Change in the example | Consequence for the question |
| --- | --- | --- |
| Enacted | The static readout is constant on two Boolean states. The probe reads the hidden bit. | A decoder of the static readout must fail on one state. The probe separates the pair. |
| Embodied | The check costs two units. Give it one, then two, on a true target. | The first run refuses for lack of budget. The second returns support. |
| Extended | Keep the stored bit true and remove calibration, custody linkage, or scope agreement. | Each removal makes the stored bit unusable under the declared record rule. |
| Embedded | The training context asks for the input bit. The shifted context asks for its complement. | A policy that copies the input goes from two correct answers out of two to zero. |

The enacted example grants access to a different readout. In the Lean definition the action argument itself is unused. This example establishes the failure of static decoding. Measuring which intervention works in a physical system would require a model of that system's response. Likewise, the context-aware evaluator is defined using the correct rule for the context. Its score measures what that access permits. The short-budget theorems apply to both truth values and use `propext`. The no-static-decoder, external-record and context-shift statements have empty reported axiom sets. [Definitions and theorem statements](lean/SituatedInquiry.lean) · [Axiom transcript](receipts/situated_inquiry_axioms.txt)

## A smooth task can lose value

Give two tasks the same cadence score, 85 on a scale whose threshold is 70. On one task each step earns one unit of the agreed objective. On the other it loses one. A policy seeing only cadence must give both tasks the same evaluation. In a separate numerical illustration the same three coupling regimes are applied to each task. The uncalibrated threshold 0.7 accepts two regimes on each side. Both constructions give a pair of observations on which cadence fails to identify the sign of the objective. They supply no estimate of human flow. [Cadence theorem](lean/SituatedInquiry.lean) · [Six scored cases](receipts/situated_inquiry_receipt.json) · [Companion benchmark on salience and evidence](../140_same_assertion_benchmark/README.md)

Now let a local counter earn two units per step while the objective loses one. After $t$ steps the totals, starting from zero, are $2t$ and $-t$. The archived Lean statements prove that each next step increases the first and decreases the second, and that both inequalities already hold after any positive number of steps. Both statements use `propext`, `Classical.choice` and `Quot.sound`. In a separate four-step state run, the internal exit predicate sees a positive proxy of 8 and permits continuation. An external audit sees an objective of −4 and can stop at its threshold of −3. The four-step statement has an empty axiom set. [Formal results](lean/SituatedInquiry.lean) · [Axiom transcript](receipts/situated_inquiry_axioms.txt)

## The price of a four-step review

Suppose each policy has eight steps and starts with an objective of zero. One policy persists. A second stops on its first negative increment. A third observes the cumulative objective after each step starting at step four and stops when that sum is at most −3. On the persistent loss, the three policies finish at −8, −1 and −4. When three initial losses of one unit are followed by five gains of four, they finish at +17, −1 and +17. The third policy buys enough time to see that particular recovery. [Archived implementation](code/situated_inquiry_check.py) · [Policy-by-policy results](receipts/situated_inquiry_receipt.json)

How long can the payoff be delayed? Let $d$ be the number of initial losses, followed by $8-d$ gains. Completing the schedule would give $32-5d$. For $d$ from zero to three, step four includes at least one gain, its cumulative value exceeds −3, and every subsequent step increases it. For $d$ from four to eight, the first review sees −4 and stops. A delay of four steps is enough to discard a schedule that would have earned +12. The audit loses the distinction because at its decision time that schedule has exactly the same four observations as the persistent loss. [Nine delay schedules](receipts/reading_edition.json)

Dropping the initial-loss ordering gives an exhaustive comparison on the same horizon. There are $2^8=256$ increment sequences. If $k$ gains have appeared by step $t$, the cumulative objective is $5k-t$. At steps four through seven the threshold can first be crossed only by the all-loss prefix of length four. Of the 16 continuations after that prefix, 11 contain at least two gains and would end above zero. Four other sequences first reach the threshold at step eight, when stopping costs no remaining steps. The other 236 never trigger it. The replay enumerates the sequences directly and checks the two original schedules against their archived outputs. These are counts of possible paths. A probability of lost recovery would require weights for the paths. [Enumeration](code/audit_window.py) · [Counts and endpoint comparison](receipts/reading_edition.json)

## What a learner retains

A change of representation makes the retention question observable. If both rehearsal prompts reward copying a bit, a copy policy earns two out of two. Change the prompt so the same distinction is encoded with the opposite bit. Copying earns zero out of two. A rule with access to the specified translation answers both. The archived theorem proves all three statements for Boolean inputs with an empty axiom set. It supplies a control for lesson design. What a reader learns from any particular lesson still requires an observed transfer trial. [Rehearsal theorem](lean/SituatedInquiry.lean) · [Pedagogy proposal](anomalon_pedagogy_strategy.md)

The institutional knowledge-transfer study implements a larger control. Its learner receives four examples for one of 16 affine Boolean rules on three input bits. Given the common rule family and interpreter, a learner can determine all four remaining answers. The first learner and its pupil each solve 64 of 64 held-out applications across the 16 rules. A table-only learner abstains on every novel prompt. Four transmitted labels per stage suffice under the installed interpretation, whose setup the study prices separately. A human learner's score would have to come from that learner's own subsequent responses. [Encounter model](../../../../experiments/institutional_knowledge_transfer/audit/encounters/Model.md) · [Teaching receipts](../../../../experiments/institutional_knowledge_transfer/receipts/encounters.json)

Two remaining examples bound the interpretation. In the urgency fixture, insufficient time triggers a refusal. Given sufficient time, bypassing the check determines the risk label. The function does not infer who caused the deadline. In the force-balance fixture, setting friction to zero leaves a supplied nonzero drive in the acceleration term. The example gives no empirical dynamics for cognition. A reader evaluating a proposed inquiry can identify its available readout, its first opportunity to revise, and a later task that tests what survived. Noisy objectives, human learning and the costs of obtaining the external measurements remain open. [Urgency and forcing checks](receipts/situated_inquiry_receipt.json) · [Companion paper on assertion warrant](../100_compressed_assertions_and_epistemic_integrity/paper.md) · [Archive and replay guide](../reading_guide.md)

```

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md`
- sha256: `4ff2ee4b8c1ff170da107b91ab1f4037d4752ea5a33f26251a2773cedcba40e6`
- words: 1002

```markdown
# Paper 010: Situated Inquiry: Coupling, Feedback, and Retained Distinctions

- **Status:** Active companion paper (draft 0.1, 2026-11-15)
- **Role:** Formalizes 4E separation, cached-intuition vs. checked evaluation, task-coupling ("flow") vs. task-selection orthogonality, resource exhaustion without false refutation, and a bounded engineering proxy-pursuit model without clinical reduction.
- **Companions:** [Paper 009](../009_compressed_assertions_and_epistemic_integrity/README.md) (warrant & deceptive presentations), [Paper 011](../011_institutions_shared_warrant_and_suppression_of_correction/README.md) (institutions & dissent suppression), [Papers 009–011 index](../papers_009_011.md).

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

```

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/reading_edition.json`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/reading_edition.json`
- sha256: `39314f38ad2e3f8fac9abaffb9e61cc6243c87325d29242b84c481c91d9dbc62`
- words: 173

```json
{
  "archive_source_revision": "75e7487a7929ebeb6981f15624eef2b860ad0978",
  "archived_lean_4_35_0": {
    "lean/SituatedInquiry.lean": {
      "axiom_transcript": "receipts/situated_inquiry_axioms.txt",
      "printed_declarations": 14
    }
  },
  "audit_window": {
    "delays": [
      {
        "full_horizon": 32,
        "initial_losses": 0,
        "realized": 32,
        "stop": null
      },
      {
        "full_horizon": 27,
        "initial_losses": 1,
        "realized": 27,
        "stop": null
      },
      {
        "full_horizon": 22,
        "initial_losses": 2,
        "realized": 22,
        "stop": null
      },
      {
        "full_horizon": 17,
        "initial_losses": 3,
        "realized": 17,
        "stop": null
      },
      {
        "full_horizon": 12,
        "initial_losses": 4,
        "realized": -4,
        "stop": 4
      },
      {
        "full_horizon": 7,
        "initial_losses": 5,
        "realized": -4,
        "stop": 4
      },
      {
        "full_horizon": 2,
        "initial_losses": 6,
        "realized": -4,
        "stop": 4
      },
      {
        "full_horizon": -3,
        "initial_losses": 7,
        "realized": -4,
        "stop": 4
      },
      {
        "full_horizon": -8,
        "initial_losses": 8,
        "realized": -4,
        "stop": 4
      }
    ],
    "first_stop_counts": {
      "4": 16,
      "8": 4,
      "never": 236
    },
    "horizon": 8,
    "positive_completions_cut_short": 11
  },
  "formal_check": "Archived source and axiom transcript hashes and printed names checked. No new Lean build.",
  "input_sha256": {
    "atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/code/audit_window.py": "d52d87703a1dca9add5fc26e9f9fab731ffc0247cc28a641588a46d4ec76dd26",
    "atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/code/situated_inquiry_check.py": "8563048418e331037d31df12b92095f213675ee14bfa6ee24c89df5d52aa796a",
    "atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/lean/SituatedInquiry.lean": "59cf03318795ac8afebe723f8332e7e94c7d17cd2808729f7c99943a7f55b63e",
    "atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md": "61eeecaf40289082758c1b1f6af7a298534da80b0e2e7d2b51dddaea4d84d86d",
    "atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_axioms.txt": "77e6cdd5f85fa7264451d9c9a6e1d40e1dd13be73fa50567d8806e54404875dd",
    "atlas/archive/100_cognitive_warfare/verify_papers_009_010.py": "f64c28bda71703fb98be220f60cd665cfaee27dffa03dbb29b327d4bdce8d89e",
    "experiments/institutional_knowledge_transfer/receipts/encounters.json": "57439d5fb05522f4e4faf1d430e0955eadca03c37c0cc5bbdd8eab43162a76a1"
  },
  "paper": "010",
  "reproduced_output_sha256": {
    "receipts/situated_inquiry_receipt.json": "afc30e0fca7c76b411ad31275b97af343c36a3a7f3d473c6b169c24598477366"
  },
  "transfer": {
    "distinct_rules": 16,
    "first_learner_heldout_correct_of_64": 64,
    "newcomer_heldout_correct_of_64": 64,
    "table_only_unseen_abstentions_of_64": 64
  }
}

```

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_axioms.txt`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_axioms.txt`
- sha256: `77e6cdd5f85fa7264451d9c9a6e1d40e1dd13be73fa50567d8806e54404875dd`
- words: 92

```text
'SituatedInquiry.enacted_coupling_breaks_static_readout' does not depend on any axioms
'SituatedInquiry.no_static_decoder_recovers_enacted_step' does not depend on any axioms
'SituatedInquiry.budget_exhaustion_not_refuted' depends on axioms: [propext]
'SituatedInquiry.budget_exhaustion_not_supported' depends on axioms: [propext]
'SituatedInquiry.uncalibrated_record_rejected_even_if_true_bit' does not depend on any axioms
'SituatedInquiry.unlinked_record_rejected_even_if_true_bit' does not depend on any axioms
'SituatedInquiry.intuition_accurate_in_training_fails_under_shift' does not depend on any axioms
'SituatedInquiry.matched_cadence_opposite_task_value' does not depend on any axioms
'SituatedInquiry.proxy_positive_while_objective_declines' depends on axioms: [propext, Classical.choice, Quot.sound]
'SituatedInquiry.persistent_proxy_loop_after_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SituatedInquiry.proxy_loop_internal_exit_blind' does not depend on any axioms
'SituatedInquiry.rehearsal_succeeds_locally_fails_transfer' does not depend on any axioms
'SituatedInquiry.manufactured_urgency_distinguished_from_genuine_limit' does not depend on any axioms
'SituatedInquiry.zero_friction_forced_not_geodesic' depends on axioms: [propext]

```

## `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_receipt.json`

- original: `atlas/archive/100_cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_receipt.json`
- sha256: `afc30e0fca7c76b411ad31275b97af343c36a3a7f3d473c6b169c24598477366`
- words: 397

```json
{
  "flow_vs_task_selection": {
    "negative_tasks_above_0_7": 2,
    "positive_tasks_above_0_7": 2,
    "rows": [
      {
        "flow_score_proxy": 0.868756,
        "passes_uncalibrated_0_7": true,
        "regime": "smooth_tight",
        "step_objective_delta": 1,
        "task": "productive_task"
      },
      {
        "flow_score_proxy": 0.868756,
        "passes_uncalibrated_0_7": true,
        "regime": "smooth_tight",
        "step_objective_delta": -1,
        "task": "proxy_distractor_task"
      },
      {
        "flow_score_proxy": 0.753989,
        "passes_uncalibrated_0_7": true,
        "regime": "moderate_drift",
        "step_objective_delta": 1,
        "task": "productive_task"
      },
      {
        "flow_score_proxy": 0.753989,
        "passes_uncalibrated_0_7": true,
        "regime": "moderate_drift",
        "step_objective_delta": -1,
        "task": "proxy_distractor_task"
      },
      {
        "flow_score_proxy": 0.24232,
        "passes_uncalibrated_0_7": false,
        "regime": "interrupted_high_load",
        "step_objective_delta": 1,
        "task": "productive_task"
      },
      {
        "flow_score_proxy": 0.24232,
        "passes_uncalibrated_0_7": false,
        "regime": "interrupted_high_load",
        "step_objective_delta": -1,
        "task": "proxy_distractor_task"
      }
    ],
    "threshold_0_7_separates_task_value": false
  },
  "four_e_separation": {
    "embedded": {
      "shifted_ctx": {
        "cached_accuracy": 0.0,
        "checked_accuracy": 1.0
      },
      "training_ctx": {
        "cached_accuracy": 1.0,
        "checked_accuracy": 1.0
      }
    },
    "embodied": [
      {
        "budget": 0,
        "needed": 2,
        "outcome": "refused_budget"
      },
      {
        "budget": 1,
        "needed": 2,
        "outcome": "refused_budget"
      },
      {
        "budget": 2,
        "needed": 2,
        "outcome": "evaluated_supported"
      },
      {
        "budget": 3,
        "needed": 2,
        "outcome": "evaluated_supported"
      }
    ],
    "enacted": {
      "enacted_separates_pair": true,
      "static_collapses_pair": true
    },
    "extended": [
      {
        "admissible": true,
        "id": "valid_ext",
        "raw_bit": true
      },
      {
        "admissible": false,
        "id": "uncalibrated_true_bit",
        "raw_bit": true
      },
      {
        "admissible": false,
        "id": "unlinked_true_bit",
        "raw_bit": true
      },
      {
        "admissible": false,
        "id": "wrong_scope_true_bit",
        "raw_bit": true
      }
    ]
  },
  "limits": [
    "Bounded finite transition models; not an empirical human-factors or clinical study.",
    "Flow logistic weights and cutoff 0.7 are illustrative uncalibrated heuristics tested here for task-selection blindness."
  ],
  "pedagogy_urgency_and_forcing": {
    "forced_balance_vs_geodesic": [
      {
        "accel": 0.0,
        "gamma": 0.0,
        "is_geodesic": true,
        "minus_grad_v": 0.0,
        "regime": "unforced_geodesic",
        "vel": 1.0
      },
      {
        "accel": -2.5,
        "gamma": 0.0,
        "is_geodesic": false,
        "minus_grad_v": -2.5,
        "regime": "zero_friction_forced",
        "vel": 1.0
      },
      {
        "accel": 0.0,
        "gamma": 2.5,
        "is_geodesic": true,
        "minus_grad_v": 2.5,
        "regime": "damped_forced_steady",
        "vel": 1.0
      }
    ],
    "pedagogy": {
      "rehearsal_rehearsed_accuracy": 1.0,
      "rehearsal_transfer_accuracy": 0.0,
      "structural_transfer_accuracy": 1.0
    },
    "urgency_and_resource_limits": [
      {
        "bypass_audit": false,
        "id": "genuine_deadline_shortfall",
        "manufactured": false,
        "outcome": "honest_budget_refusal",
        "steps_available": 1,
        "steps_required": 3
      },
      {
        "bypass_audit": true,
        "id": "manufactured_urgency_bypass",
        "manufactured": true,
        "outcome": "manufactured_bypass_risk",
        "steps_available": 3,
        "steps_required": 3
      },
      {
        "bypass_audit": false,
        "id": "budget_used_audited",
        "manufactured": true,
        "outcome": "audited_execution",
        "steps_available": 3,
        "steps_required": 3
      }
    ]
  },
  "proxy_pursuit_vs_patience": {
    "legitimate_delayed_payoff": [
      {
        "cum_obj": 17,
        "cum_proxy": 0,
        "policy": "proxy_locked",
        "steps_taken": 8,
        "stopped_step": null
      },
      {
        "cum_obj": -1,
        "cum_proxy": 0,
        "policy": "naive_short_cutoff",
        "steps_taken": 1,
        "stopped_step": 1
      },
      {
        "cum_obj": 17,
        "cum_proxy": 0,
        "policy": "audited_window",
        "steps_taken": 8,
        "stopped_step": null
      }
    ],
    "proxy_trap": [
      {
        "cum_obj": -8,
        "cum_proxy": 16,
        "policy": "proxy_locked",
        "steps_taken": 8,
        "stopped_step": null
      },
      {
        "cum_obj": -1,
        "cum_proxy": 2,
        "policy": "naive_short_cutoff",
        "steps_taken": 1,
        "stopped_step": 1
      },
      {
        "cum_obj": -4,
        "cum_proxy": 8,
        "policy": "audited_window",
        "steps_taken": 4,
        "stopped_step": 4
      }
    ]
  },
  "schema": "situated-inquiry-check/1"
}

```
