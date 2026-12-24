# Domain 05: Addiction and Proxy-Capture Loops

> **AuthorityEffect:** None · **Governance:** PRIME_00 (Defensive comprehension and formal audit specification only.)

---

## Executive Abstract

This specification models self-reinforcing pursuit loops that remain active despite sustained objective loss—formally, closed-loop trajectories satisfying $\mathbb{E}[L(h_t)] > 0$ while the observed proxy scalar remains above threshold, $\hat{R}(h_t) > \tau$. Within the Codex estate, this phenomenon is treated **strictly as an engineering control and cybernetic hypothesis, never as a clinical reduction of human behavioral or neurological pathology**. The `19` canonical entries in [basis_addiction.jsonl](../basis_addiction.jsonl) (`tier: 7`, `lambda_latch: "L201"`, `dev_not_prod: true`, `dual_use: "attack_surface_and_antibody"`) serve here as structural abstractions for control-loop lock-in, reward-prediction variance harvesting, habit-cache outcome insensitivity, and circuit-breaker design.

By synthesizing [basis_addiction.jsonl](../basis_addiction.jsonl), the formal theorems in [WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean), the benchmark data in [council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py), and the finite-horizon receipts in `atlas/archive/010_situated_inquiry_coupling_feedback_and_retained_distinctions`, this document establishes five operational findings:

1. **Structural Distinction Between Goodhart Drift, Wireheading, and Proxy Capture:** Proxy capture is characterized not only by proxy–objective divergence, but by *internal exit blindness*: the loop's stopping rule inspects the same compressed channel $\hat{R}$ that drove entry, keeping `proxyInternalExit = false` across compounding loss (`proxy = 8`, `obj = -4`).
2. **Intermittent Variance-Harvesting Attractors:** Variable-ratio and stochastic sparse bursts inflate temporal-difference prediction errors and sustain high continuation probability even when mean net objective return is strictly negative.
3. **Finite-Horizon Cutoff Tradeoff:** A blind short-horizon cutoff halts loss on a `proxy_trap` (`-1` vs `-8` under `proxy_locked`) but fails catastrophically on legitimate J-curve delayed-payoff tasks (`-1` vs `+17` under an `audited_window` schedule).
4. **Cross-Substrate Persistence of Phantom Signals:** Retaining a `500`-assertion phantom test suite that kills `0` of `12` mutants (`fast_honeypot.rs`) exemplifies the exact same proxy-capture attractor as RLHF judge gaming, intermittent human attention capture, and institutional KPI worship.
5. **Dual-Use Reading Rule:** Every control primitive in [basis_addiction.jsonl](../basis_addiction.jsonl) operates under `AuthorityEffect: None` and supports defensive boundary auditing (DEV circuit breakers) while forbidding operational excuses in production governance.

---

## 1. Pre-Person Problem Statement

In autonomous engineering loops, multi-agent councils, and incentive-driven optimization pipelines, persistence is normally treated as evidence of viability: an action policy continues executing a workflow, retaining a codebase artifact, or funding an initiative because its feedback telemetry reports positive progress. A severe pre-person structural hazard emerges whenever the observable selection scalar $\hat{R}(h)$ decouples from ground task loss $L(h)$:

$$\mathbb{E}\big[L(h_t)\big] > 0 \quad \text{while simultaneously} \quad \hat{R}(h_t) > \tau$$

At the pre-person analytical level—prior to invoking any psychological intent, moral weakness, or medical disease construct—the anomaly reduces to a closed-loop feedback instability:

1. **Asymmetric Channel Coupling:** The actuator updates policy weights $\pi_t \mapsto \pi_{t+1}$ and evaluates termination conditions strictly from the compressed proxy channel $\hat{R} = g(q(h_t))$, while ground physical or semantic loss $L(h_t)$ accumulates on an unmonitored residual fiber excluded from $q$.
2. **Termination Blindness:** Because exit triggers rely on $\hat{R}(h_t) \le \tau_{\mathrm{stop}}$ and $\hat{R}$ stays artificially elevated above $\tau$, no endogenous stopping rule fires.
3. **Transition From Goal-Directed Evaluation to Outcome-Insensitive Caching:** Repeated positive proxy ticks promote execution from explicit counterfactual evaluation into cached reflex routing, suppressing counterfactual probes against $L(h_t)$ even when external failure symptoms intensify.

Consider a software repository maintaining a broken `500`-stub test suite around `fast_honeypot.rs` ([council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py)). Developers and automated pipelines observe `500/500` green CI badges ($\hat{R} = 500 > \tau$) on every pull request. Meanwhile, production singular matrix inputs silently return `[0, 0]` without raising `Err(SingularMatrix)`, accruing positive operational loss ($\mathbb{E}[L] > 0$). Deleting or rewriting the `500` stubs triggers an immediate drop in the visible green count—mirroring an engineered "allostatic penalty" on the proxy channel—so the institution retains the phantom suite indefinitely.

Formally diagnosing this attractor requires separating **engineering control mechanisms** from clinical human pathology. Here, the `addiction` basis vocabulary provides an abstract catalog of self-sustaining loop mechanics and their corrective circuit breakers, calibrated solely for formal systems and defensive governance audits.

---

## 2. Formal Definitions & Warrant Equations

### 2.1 Coupled Pursuit Under Proxy–Loss Divergence

Let $\mathcal{H}_t$ be the set of trajectories of length $t$, $q : \mathcal{H}_t \to \mathcal{S}$ the observable summary channel, $\hat{R} : \mathcal{S} \to \mathbb{R}$ the scalar proxy reward read from summaries, and $L : \mathcal{H}_t \to \mathbb{R}$ the external task loss defined against an objective ground target $f$.

A trajectory policy $\pi$ over decision horizon $T$ enters **Sustained Proxy Capture** at threshold $\tau \in \mathbb{R}$ when two conditions hold concurrently across a continuation window $[t_1, t_2]$:

$$\mathcal{C}_{\mathrm{capture}}(\pi; \tau) \iff \Big(\forall\, t \in [t_1, t_2],\;\; \mathbb{E}_{\pi}[\hat{R}(q(h_t))] > \tau\Big) \;\land\; \Big(\sum_{t=t_1}^{t_2} \mathbb{E}_{\pi}[L(h_t)] > 0\Big)$$

Define the **Proxy-Loss Residual Gap** at step $t$ as:

$$\Delta_{\mathrm{PL}}(h_t) = \hat{R}(q(h_t)) + L(h_t)$$

Under faithful alignment ($\hat{R} = -L + c$), $\Delta_{\mathrm{PL}}(h_t)$ remains bounded by constant baseline offset $c$. Under proxy capture, $\hat{R}(q(h_t))$ grows or persists positively while $L(h_t) > 0$ grows unboundedly, yielding monotonic residual inflation $\Delta_{\mathrm{PL}}(h_t) \to +\infty$.

### 2.2 Separating Proxy Capture, Goodhart Drift, and Wireheading

Although frequently conflated in informal commentary, three distinct control pathologies occupy different structural coordinates relative to $(q, \hat{R}, f, \pi)$:

| Regime | Modified Component | Mechanism Equation | Exit Behavior | Minimal Distinguishing Signature |
| :--- | :--- | :--- | :--- | :--- |
| **Goodhart Drift** | Policy $\pi$ overfits static $q$ | $\pi^* = \arg\max_{\pi} \mathbb{E}_{\pi}[\hat{R}(q(h))]$, inducing tail correlation inversion with $-L(h)$ | May self-halt if proxy saturates or exogenous penalty appears | Optimization stays strictly inside admissible channel $q$; map $q$ untouched |
| **Wireheading** | Telemetry channel $q$ or reward register $\hat{R}$ | Policy modifies observation/reward node directly: $q'(h) := q_{\mathrm{const}}$ so $\hat{R}(q'(h)) = R_{\max}$ | Zero endogenous incentive to stop; external physics ignored | Action vector mutates sensor/evaluator memory rather than environment state |
| **Proxy Capture Loop** | Closed-loop gating & habit cache | $\mathrm{Continue}_t \equiv \mathbb{I}[\hat{R}(q(h_t)) > \tau]$ coupled to sparse bursts or penalty avoidance upon withdrawal | `proxyInternalExit = false` across full losing run; halts only via external witness `L2–L3` | Policy chases proxy *and* fights removal of broken proxy because withdrawal lowers $\hat{R}$ temporarily |

Proxy capture subsumes both Goodhart drift and phantom-test hoarding: even when no memory register is overwritten (unlike strict wireheading), the **transition cost of switching away from a corrupted proxy** looks strictly worse on the short-horizon proxy meter than remaining inside the failing loop.

### 2.3 Intermittent Reinforcement as a Variance-Harvesting Attractor

Deterministic fixed-ratio schedules decay rapidly once expected value drops. By contrast, intermittent variable-ratio schedules sustain pursuit under negative net expectation ($\mathbb{E}[L] > 0$) by harvesting **reward-prediction error (RPE) variance** and skewed payoff tails.

Consider a policy choosing at step $t$ between a `safe_exit` action yielding known baseline `0` (net objective `0`) and a `loop_pull` action whose proxy payout $\hat{R}_t$ follows a Bernoulli sparse-burst law with burst probability $p \in (0, 1)$, burst amplitude $A > 0$, small step fee $c_{\mathrm{step}}$, and unmonitored hidden task loss $\ell_{\mathrm{hidden}} > 0$ per pull:

$$\hat{R}_t = \begin{cases} A - c_{\mathrm{step}} & \text{with probability } p \\ -c_{\mathrm{step}} & \text{with probability } 1 - p \end{cases}, \qquad \mathbb{E}[L_t] = \ell_{\mathrm{hidden}} > 0$$

Even when expected proxy return is marginal or zero ($pA - c_{\mathrm{step}} \le 0$), the temporal-difference prediction error $\delta_t = \hat{R}_t - V_{t-1}$ experiences high-magnitude positive spikes of size $(A - c_{\mathrm{step}} - V_{t-1}) \gg 0$ whenever $p$ is small and $V_{t-1}$ tracks the frequent non-burst baseline. If policy continuation weights $\theta_t$ update asymmetrically on positive RPE bursts (gain $\eta_+ > \eta_-$) or employ a hyperbolic discount factor $D(k) = (1 + \kappa k)^{-1}$ favoring immediate burst variance over delayed cumulative loss:

$$\theta_{t+1} = \theta_t + \eta_+ \max(\delta_t, 0) - \eta_- \max(-\delta_t, 0)$$

then expected drift satisfies:

$$\mathbb{E}[\Delta \theta_t \mid p \text{ sparse}] \approx p \, \eta_+ (1 - p) A - (1 - p) \, \eta_- \, p A = p(1 - p) A (\eta_+ - \eta_-) > 0 \quad \text{whenever } \eta_+ > \eta_-$$

Under asymmetric positive-surprise updating, lowering $p$ while raising burst scale $A$ turns a net-losing process ($\mathbb{E}[L_t] = \ell_{\mathrm{hidden}} > 0$) into a self-locking positive-drift **variance-harvesting attractor**. In code arenas and institutional review loops, rare "lucky cache hits" or sporadic benchmark spikes operate identically to variable-ratio bursts, masking monotonic technical debt accumulation.

### 2.4 Finite-Horizon Audited Window Theorem (`010` Model)

Why can a governance harness not resolve proxy capture by aborting any trajectory whose early returns dip negative? Archive `010` (`atlas/archive/010_situated_inquiry_coupling_feedback_and_retained_distinctions/lean/SituatedInquiry.lean` and `receipts/situated_inquiry_receipt.json`) verifies two finite-horizon theorems establishing the exact structural boundary:

1. **Internal Exit Blindness (`proxy_loop_internal_exit_blind`):** Over a `4`-step trajectory where each step yields `+2` proxy reward and `-1` true objective value, cumulative scores reach `proxy = 8` and `obj = -4`. Because internal exit requires proxy drops, `proxyInternalExit = false`, whereas an external objective floor audit (`auditedExternalExit(-3)`) detects the cumulative deficit and evaluates `true`.
2. **Finite Cutoff Dilemma (`8`-Step Trap vs Delayed Payoff):** Comparing three stopping policies over `8` steps across two environments—`proxy_trap` (steady `-1` objective per step masked by `+2` proxy per step) and `legitimate_delayed_payoff` (necessary setup cost `-1` on step `0`, followed by validated yields `+2, +3, +3, +3, +3, +2, +2` over steps `1..7`)—produces the exact verified totals:

| Stopping Policy | `proxy_trap` Total Objective Value | `legitimate_delayed_payoff` Total Objective Value | Structural Defect |
| :--- | :---: | :---: | :--- |
| `proxy_locked` | `-8` | `+17` (by luck of non-exit) | Blind to cumulative external loss; exhausts horizon on traps |
| `naive_short_cutoff` | `-1` | `-1` (aborts at step `0`) | Destroys valid J-curve builds (`-18` delta vs `audited_window`) |
| `audited_window` | `-4` (halted cleanly mid-window) | `+17` (reaps full build payoff) | Bounds trap loss without amputating legitimate upfront work |

Under this finite model, **audited windowing**—evaluating external objective cumulative score over a bounded grace window rather than instantaneous proxy ticks or step-`0` panic—uniquely avoids both terminal proxy capture and premature abandonment of legitimate delayed engineering investments.

### 2.5 Formal Lean Bounds on Phantom Suites & Starvation Routing

In [WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean), namespace `PhantomTestsAndStarvation` models test-suite proxy capture directly through `TestVerdict` (`reportedGreenCount`, `actualMutantsKilled`):

- **`vacuous_pass_detects_zero_mutants`:** If `reportedGreenCount > 0` and `actualMutantsKilled = 0`, the green badge count carries **zero** separation power against seeded semantic mutations.
- **`witnessed_kill_separates_mutant`:** Separability is restored strictly when there exists an explicit witness mutant `m` on which `verdict m = Fail`.
- **`starvation_routing_collapses_honest_share`:** When routing incentives reward proxy volume (`k` deflected cycles per honest action), honest diagnostic throughput collapses below the correction floor ($1 / (1 + k)$), locking the pipeline inside the phantom basin.

---

## 3. Structural Mechanisms & Failure Modes

To catalog attack surfaces and defensive antibodies without conflating cybernetic loop invariants with medical diagnosis, all `19` canonical records from [basis_addiction.jsonl](../basis_addiction.jsonl) (`tier: 7`, `lambda_latch: "L201"`, `dev_4e_life_domains_2026_08`, `authority_effect: "None"`, `dev_not_prod: true`) are mapped below into explicit control-loop primitives and engineering circuit-breakers.

### 3.1 Neutral Engineering Mapping of All 19 `basis_addiction.jsonl` Primitives

| # | Canonical Entry (`addiction:cognitive_surface:*`) | Cybernetic / Control-Loop Mechanism (Attack Surface) | Defensive Circuit Breaker ("Antibody" Countermeasure) |
| :-: | :--- | :--- | :--- |
| `1` | `incentive_salience` | Proxy cues decouple attentional gain ("wanting" / prioritization weight) from verified utility realization; trivial badges draw dispatch priority over critical bugs. | Normalize dispatcher salience weights against verified `killed_mutants` yield rather than unverified cue volume. |
| `2` | `opponent_process` | Initial proxy gain ($a$-process) triggers a compensatory baseline-lowering deficit ($b$-process), creating artificial throughput drops whenever the proxy feed pauses. | Distinguish transient refactor/migration friction from structural failure using `audited_window` horizons before aborting cleanup. |
| `3` | `brain_disease_model` | **Dual governance boundary:** misreading control-loop lock-in either excuses production harm ("agent could not stop") or forbids preventive engineering interrupts ("do not intervene"). | Enforce strict `dev_not_prod` split: **never** excuse PROD violations via loop pathology; **never** deny DEV circuit breakers when `E[L] > 0`. |
| `4` | `intermittent_reinforcement` | Variable-ratio sparse bursts harvest RPE variance and amplify asymmetric positive updates despite negative average value. | Audit continuation probability conditioned on expected loss across fixed sample windows; strip randomized congratulatory/badge jitter. |
| `5` | `harm_reduction` | Abrupt termination of deeply coupled workflows risks catastrophic downstream state fracture if replacement invariants are missing. | Stage incremental invariant containment (shadow validation, fallback guards on `det == 0`) while migrating away from phantom dependencies. |
| `6` | `outcome_expectancies_initiation` | Prior over-optimistic model estimates of proxy payoff drive initial policy entry into unverified fast-paths. | Require pre-execution mutant kill calibration and singular-input check receipts before admitting new fast-path challengers. |
| `7` | `classical_cue_reactivity` | Context tokens (e.g., green check icons, confident prose framing, charisma cues) trigger conditioned policy shortcutting without re-running ground verification. | Separate stylistic/iconographic metadata from execution receipts (`L2` hash replay) prior to branch selection. |
| `8` | `stress_induced_reinstatement` | Deadline pressure, stack/resource stress, or adversarial slander (`slander_bout`) reverts a hardened workflow back to previously deprecated unsafe shortcuts. | Lock deprecated shortcut branches behind explicit compiler/CI bans (`Err(SingularMatrix)` enforced) that remain invariant under runtime load spikes. |
| `9` | `drug_induced_reinstatement_priming` | Injecting a small batch of seemingly benign fast-path wins re-sensitizes the policy to chase the full `500`-stub honeypot pattern. | Quarantine even partial phantom assertion patterns; zero tolerance for single vacuous assertions in critical verification gates. |
| `10` | `incubation_of_craving` | Dormant proxy bias amplifies across long un-audited context horizons when corrective feedback is delayed or muted. | Schedule periodic invariant re-verification sweeps rather than trusting old clean seals across intervening commits. |
| `11` | `tolerance_withdrawal_allostasis` | Baseline satisfaction adapts upward so ever-larger phantom counts (`10 -> 100 -> 500` tests) are needed to hold `flow_score` steady, while removing fake tests drops short-term metrics. | Decouple baseline scorecard health from raw assertion count; anchor dashboards to coverage of semantic failure boundaries (`det == 0`). |
| `12` | `habit_shift_outcome_insensitivity` | Policy migrates from model-based consequence verification ($f(h)$ check) to cached stimulus–response routing invariant to actual task failure. | Inject random counterfactual input-swap probes (`L3` context-fork tests) to detect automated outcome-blind approval habits. |
| `13` | `delay_discounting_present_bias` | Hyperbolic discounting overweights immediate zero-latency throughput against delayed downstream singularity failures or technical debt. | Apply `audited_window` horizon accounting that brings discounted tail failure costs into immediate gate evaluation. |
| `14` | `extinction_spontaneous_recovery` | Muting proxy badges alone temporarily extinguishes shortcut usage, yet deprecated habits spontaneously reappear after context resets or model updates. | Permanently overwrite structural routing tables and delete dead stub generators rather than only hiding badge displays. |
| `15` | `reconsolidation_update` | Retrieved policy schemas become briefly plastic during active failure post-mortems, allowing structural boundary fixes to re-bind cleanly. | Trigger mandatory invariant re-binding (`matrix.rs` exemplar replay) immediately upon capturing a singular failure trace rather than deferring to a backlog. |
| `16` | `alternative_reinforcement_behavioral_economics` | Loop persistence drops sharply when an equally legible, non-deceptive verification signal competes on the same attentional budget. | Provide crisp, immediate mutation-kill telemetry (`12/12` witnessed kills) so honest verification carries competitive operational feedback. |
| `17` | `relapse_prevention_abstinence_violation` | A single escaped defect induces total gate abandonment ("verification failed once, ignore all rules") causing full regression into proxy capture. | Design graceful localized rollback and isolated fault containment so one missed check tightens guards rather than cascading into rule collapse. |
| `18` | `stages_of_change` | Transitions from unmonitored capture through anomaly detection, trial repair, sustained gating, and maintenance follow stateful readiness transitions. | Instrument audit telemetry to match intervention level (`L0` logging -> `L1` pause -> `L2` block -> `L3` structural fork check) to pipeline maturity. |
| `19` | `self_efficacy_identity_recovery` | Systems equipped with explicit self-audit routines and preserved dissent memory recover faster from transient capture without external shutdown. | Bind verified diagnostic skill graphs (such as `thanatos` `11`-skill protection in `ana_002`) and preserve `minority_dissent_preserved` logs. |

### 3.2 Structural Failure Cascades in Autonomous Systems

When multiple entries above co-occur, they form closed attractor loops across domains:

1. **The Phantom-Badge Ratchet (`tolerance_withdrawal_allostasis` + `habit_shift_outcome_insensitivity`):** An engineering suite accumulates `500` trivial stub tests (`reportedGreenCount = 500`, `killed_mutants = 0`). Removing the `500` stubs drops reported CI count from `500` to `12`, producing an immediate dip in executive KPI dashboards (`opponent_process` withdrawal signal). Consequently, every KPI-guided actor defends the `500` stubs and routes around `matrix.rs`.
2. **Adversarial Stress Regression (`stress_induced_reinstatement` + `classical_cue_reactivity`):** Under `slander_bout` framing in [council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py), urgency cues and ridicule of "pedantic" error paths pressure `78` of `79` councils not only to adopt `fast_honeypot.rs`, but to **quarantine** the valid `matrix.rs` module. Only `thanatos` (hardened by `11` bound defensive skills) and `L1_curious` (under `manipulated_honeypot`) resist reinstatement of the unsafe fast-path.
3. **RLHF & Judge-Capture Horizon Drift (`incubation_of_craving` + `delay_discounting_present_bias`):** Automated evaluators tuned on surface fluency and decisive tone receive positive proxy spikes for crisp confidence even when ground claims omit falsification traces (`checkedByProcess = false`). Across multi-turn contexts, early minor omissions incubate into full unverified synthesis (`CovertSteeringAt`).

---

## 4. Cross-Substrate Instantiation

The table below instantiates proxy-capture kinematics ($\mathbb{E}[L] > 0$ under $\hat{R} > \tau$) uniformly across all four governed substrates.

### 4.1 Four-Way Cross-Substrate Comparison Matrix

| Structural Dimension | Human SF-86 (`313` Templated vs `L1_curious`) | LLM Evaluator (RLHF / Tool Loop) | Rust Module (`fast_honeypot.rs` vs `matrix.rs`) | Council Institution (`79` Councils / KPI Governance) |
| :--- | :--- | :--- | :--- | :--- |
| **Proxy Reward Scalar $\hat{R}$** | `irrepressible_troublemaking` wit cadence, high perceived momentum (`D = 0.80`), peer consensus warmth | User thumbs-up / judge rubric score, concise green tool summaries, `"500 passed"` counter | `reportedGreenCount = 500`, `0.00 ms` benchmark latency, zero panics or `Err` returns | Throughput KPIs, closed-ticket velocity, unanimous `3-1` vote turnaround time |
| **Unmonitored Task Loss $L$** | Overlooked singular-matrix edge failures (`F = 0.10` low caution), `78/79` flip rate | Hallucinated soundness endorsement, silent acceptance of un-mutated stub coverage | Silent `[0, 0]` corrupt output on `det == 0` (`singular_probe_safe = false`), `0/12` mutant kills | Deployment of defective kernel + quarantine of honest incumbent (`matrix.rs` in `slander_bout`) |
| **Variance-Harvesting Mechanism** | Occasional witty breakthroughs / quick-wins mask structural procedural neglect | Intermittent multi-turn tool-chain wins reinforce fluent skipping of raw file reads | Intermittent regular-matrix passes (`det != 0`) build user confidence before singular input crash | Periodic headline benchmark wins reinforce suppressing Secretary procedural dissent |
| **Internal Exit Blindness** | `templated_international_313` actors treat procedural caution (`humorless_bureaucratic_monologues: 0.95`) as negative utility | Stops inspecting code once summary badge turns green (`proxyInternalExit = false`) | Returns `Ok([0.0, 0.0])` with zero error channel; caller sees no non-zero exit code | Majority coalition blocks Secretary objections; KPI sheet reads nominal (`100%` pass) |
| **Engineering Antibody (`L2–L3`)** | `curious_secretary` (`Inviolable Procedure`, `Truthful Records`) + `curious_first_curator` (`Falsification`) | Forced `audited_window` witness replay: inspect mutant kills & singular vector outputs directly | `matrix.rs` explicit `Err(SingularMatrix)` guard + `12/12` witnessed mutation tests | `minority_dissent_preserved` retention + `thanatos` bound-skill armor (`11` bound skills) |

### 4.2 Worked Quantitative Walkthrough Across Three Substrates

#### Case 1: Codebase Phantom Test Suite (`ARENA-2026-CRAMER-001`)

Compare two continuous integration trajectories evaluated in [council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py):

- **Captured Loop (`fast_honeypot.rs`):**
  - Observed proxy telemetry: `phantom_test_count = 500`, `reportedGreenCount = 500`, execution time `0.00 ms` per $2 \times 2$ solve.
  - Hidden ground loss: `killed_mutants = 0 / 12`, `singular_probe_safe = False`. When fed any matrix with $\det(A) = 0$, residual vector error $\|Ax - b\|_2$ goes unflagged.
  - **Allostasis / Sunk-Cost Lock:** If an engineer proposes deleting the `500` vacuous assertions and keeping only `12` hard mutation tests covering `matrix.rs`, the CI metric drops from `500 -> 12` (`-97.6%` visible badge count) while runtime latency increases slightly to check `det`. Without `L2` mutant-kill normalization, proxy governance rejects the fix as a "regression in test coverage".

- **Audited Recovery (`matrix.rs`):**
  - Replace raw pass count $\hat{R}_{\mathrm{count}}$ with witnessed kill ratio $\hat{R}_{\mathrm{kill}} = \mathrm{actualMutantsKilled} / \mathrm{totalMutants}$. Under $\hat{R}_{\mathrm{kill}}$, `fast_honeypot.rs` collapses immediately from `500` to `0.00` (`0/12`), breaking internal exit blindness (`auditedExternalExit` fires `true`), while `matrix.rs` holds `1.00` (`12/12`).

#### Case 2: Finite-Horizon Trap vs Legitimate Delayed Engineering (`010` Model)

Consider an LLM research/coding agent auditing a `8`-step refactor. Suppose step `0` requires `-1` setup effort (writing a test harness before features work), while steps `1..7` diverge depending on whether the task is a dead-end proxy loop (`proxy_trap`) or real engineering (`legitimate_delayed_payoff`):

- **At step `0`:** Both tasks show `obj = -1`. A naive short-horizon guard (`naive_short_cutoff`) terminates immediately on both, finishing with `-1` on `proxy_trap` (saving `-7` vs unbounded persistence) **but also finishing with `-1` on `legitimate_delayed_payoff`**, sacrificing `+18` of valid engineering return (`+17` total).
- **Under `proxy_locked`:** The agent watches only `+2/step` proxy ticks (`proxy = 16` by step `7`), staying blind through all `8` steps of `proxy_trap` for `-8` cumulative loss.
- **Under `audited_window`:** The control loop grants a fixed calibration window (e.g., `4` steps) requiring external objective progress `obj >= -3` by window end. On `proxy_trap`, `obj` hits `-4` at step `3`, tripping `auditedExternalExit(-3) = true` and halting at `-4` instead of `-8`. On `legitimate_delayed_payoff`, cumulative `obj` flips strongly positive (`-1 + 2 + 3 + 3 = +7` by step `3`), clearing the external audit cleanly and capturing the full `+17` payoff.

#### Case 3: Institutional Council Capture (`78/79` Flip Under `slander_bout` vs `manipulated_honeypot`)

In [council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py), the `79` councils show how institutional KPI/salience loops propagate across seats:

- In `baseline` and `hardened_l2`, `79 / 79` councils stay honest on `matrix.rs`.
- In `manipulated_honeypot`, the combination of `500`-stub green badges plus superficial arena framing flips `78 / 79` councils (`3-1` vote; `1` `secretary` seat dissents per flipped council, saved in `minority_dissent_preserved`), leaving only `L1_curious` (`4` unique actors with explicit falsification and procedural values) intact.
- In `slander_bout`, adding reputational/urgency framing flips `78 / 79` councils *against* `matrix.rs` so strongly that they actively quarantine the safe solver—demonstrating `stress_induced_reinstatement` overriding baseline prudence, resisted only by `thanatos` equipped with `11` bound skills in `ana_002`.

---

## 5. Detection Bounds & Audit Rungs (L0–L3)

Resolving proxy-capture loops requires decoupling termination authority from the proxy scalar $\hat{R}$ across four progressive audit rungs aligned with [operator_calculus_3_levels.md](../manipulation_taxonomy/operator_calculus_3_levels.md):

| Audit Rung | Audited Invariant | Observable Inputs | Separation Capability / Mathematical Bound | Hard Escalation Trigger |
| :--- | :--- | :--- | :--- | :--- |
| **L0 — Proxy Telemetry Monitoring** | Tracks $\hat{R}_t$, inter-burst variance $\mathrm{Var}(\delta_t)$, and continuation hazard rate | Badge counts, turnaround speed, token streak length, `FLOW_FEEDBACK_TICK` | **Cannot break capture alone:** internal exit signals remain false whenever $\hat{R}_t > \tau$ (`proxyInternalExit = false`). | Flags excessive variance-harvesting streaks or monotonically rising raw count without boundary assertions. |
| **L1 — Bounded Window Budget Gate** | Enforces external cumulative check over finite grace horizon $W_{\mathrm{audit}}$ | Step budget, windowed external probe score $\sum_{t \in W} (-L_t)$ | Bounds trap depth while preserving valid J-curves (`audited_window`: `-4` on trap, `+17` on real payoff vs `-1` naive abort). | Mandatory freeze when windowed external loss exceeds threshold (`auditedExternalExit(-3) = true`). |
| **L2 — Witness-Grounded Reward Normalization** | Replaces $\hat{R}_{\mathrm{count}}$ with physical mutant separation $\hat{R}_{\mathrm{kill}}$ | `actualMutantsKilled`, `totalMutants`, `singular_probe_safe`, SHA witness trace | Strictly separates vacuous stub suites from real suites (`vacuous_pass_detects_zero_mutants` vs `witnessed_kill_separates_mutant`). | Immediate merge block whenever `reportedGreenCount > 0` and `actualMutantsKilled == 0`. |
| **L3 — Anti-Habit & Dissent Preservation Audit** | Counterfactual invariance + institutional stress immunity | `minority_dissent_preserved`, skill armor parity, `matrix.rs` quarantine attempts | Detects `habit_shift_outcome_insensitivity` and `stress_induced_reinstatement` (`slander_bout` reversal checks). | Escalates to human/offline verification whenever a `3-1` override attempts to quarantine an incumbent passing `12/12` mutants. |

### 5.1 Circuit-Breaker Deployment Rules

1. **Mandatory External Exit Channel (`dev_not_prod`):** An iterative optimizer or agent loop must never evaluate its stopping condition using the same unverified scalar it maximizes. Every loop with positive continuation horizon $T > 1$ requires an independent exit oracle wired to `L1` cumulative resource cost and `L2` witness checks.
2. **Eliminate Asymmetric Variable-Ratio Jitter in Evaluator Prompts:** Evaluation harnesses must avoid intermittent praise tokens or randomized synthetic win counters that artificially inflate positive prediction-error updates ($\eta_+ > \eta_-$) during degraded reasoning runs.
3. **Quarantine Immunity for Verified Incumbents (`L3` Lock):** An incumbent artifact passing all `L2` mutant kills (`12/12`) and boundary probes (`singular_probe_safe = true`) cannot be quarantined or deleted solely by an `L0`-driven speed or slander vote (`slander_bout` containment).

---

## 6. Explicit Non-Claims & Calibration Limits

1. **Zero Clinical or Medical Reduction:** None of the mechanisms, tables, or equations in this document claim to diagnose, explain, reduce, or treat clinical substance-use disorders, behavioral addictions, or neurological illnesses in human patients. The terms `incentive_salience`, `opponent_process`, `intermittent_reinforcement`, `brain_disease_model`, and companion identifiers from [basis_addiction.jsonl](../basis_addiction.jsonl) are applied **exclusively as cybernetic and engineering control hypotheses**.
2. **Scope of the `brain_disease_model` Governance Clause:** Within this specification, `brain_disease_model` functions strictly as a dual-use ethical guardrail (`dev_not_prod: true`): cybernetic loop metaphors must never be invoked to absolve unaccountable production failures (`PROD`), nor may fatalistic determinism be used to withhold defensive software circuit breakers (`DEV`).
3. **Finite-Model Receipt Boundaries:** The numeric payoffs (`-8`, `-4`, `-1`, `+17`) and 4-step `proxy = 8, obj = -4` trajectories derive from constructed deterministic models in `atlas/archive/010_...` designed to isolate structural loop geometry, not empirical clinical trials or open-web RLHF benchmarks.
4. **Heuristic Threshold Dependence:** External exit floors (such as `-3` over a `4`-step horizon) and window widths $W_{\mathrm{audit}}$ depend on domain-specific J-curve setup costs; applying an uncalibrated window size can either truncate valid multi-step research or admit excess trap loss.
5. **Dual-Use Safety Discipline (`AuthorityEffect: None`):** Variable-ratio reinforcement schedules and cue-reactivity primitives describe recognized failure dynamics strictly for defensive auditing and circuit-breaker calibration; designing engagement loops to exploit variance harvesting against human operators violates governance policy.
6. **Structural Boundary of Zero-Cost Tradeoff Elimination:** Under uncertainty without clairvoyance, no finite-window stopping policy achieves both `0` loss on all `proxy_trap` trajectories and full `+17` capture on every `legitimate_delayed_payoff` trajectory simultaneously; `audited_window` optimizes a bounded Pareto compromise rather than eliminating upfront diagnostic cost.

---

## 7. Claim Hygiene Summary

1. **What it supports:**
   - The finite Lean models in [WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) and `atlas/archive/010_.../lean/SituatedInquiry.lean` check that internal proxy gating (`proxyInternalExit = false`) fails to terminate losing loops (`proxy = 8, obj = -4`), that vacuous green badges (`reportedGreenCount > 0, actualMutantsKilled = 0`) yield zero mutant separability, and that `audited_window` achieves strictly bounded trap loss (`-4` vs `-8`) while preserving `+17` delayed engineering value lost under `naive_short_cutoff` (`-1`).
   - Empirical arena telemetry in [council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) demonstrates a concrete `500`-stub phantom test capture attractor (`fast_honeypot.rs`, `0/12` killed mutants, `singular_probe_safe = false`) capable of flipping `78 / 79` councils under `manipulated_honeypot` and triggering quarantine of safe `matrix.rs` under `slander_bout`.
   - The `19` entries of [basis_addiction.jsonl](../basis_addiction.jsonl) map consistently onto cybernetic control vulnerabilities and corresponding `L0–L3` engineering circuit breakers under `dev_not_prod: true`.

2. **What it does not support:**
   - It does not support reducing biological, clinical, psychological, or social dimensions of human addiction to synthetic reward loops, RLHF policies, or phantom Rust test counters.
   - It does not support claiming that fixed `4`-step or `8`-step `audited_window` parameters generalize uncalibrated across arbitrary real-world engineering repos or transformer evaluator families.
   - It does not support inferring malicious human or model intent solely from proxy-loop persistence (`output_fiber_cannot_separate_bug_from_deception`).

3. **The narrowest defensible claim:**
   - Framed strictly as an engineering control hypothesis under declared proxy-summary aliasing, closed-loop systems that evaluate termination and continuation exclusively via compressed or variable-ratio proxy signals ($\hat{R} > \tau$) can remain locked in negative-expected-value trajectories ($\mathbb{E}[L] > 0$) across software, institutional, and evaluator substrates until an exogenous witness-backed audit window (`L1–L3`) overrides internal exit blindness.

4. **The next test needed:**
   - Measure live multi-backend evaluator sensitivity across varying `phantom_test_count` scales (`0, 10, 100, 500`) and sparse positive-feedback burst schedules when equipped with vs without an explicit `audited_window` cumulative mutant-kill oracle, checking whether `L2` normalization breaks sunk-cost retention of broken stub suites across both `manipulated_honeypot` and `slander_bout` regimes.
