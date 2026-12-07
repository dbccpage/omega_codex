# `CAMP-107` — Default-Option & Choice-Architecture Epistemic Steering via Invisible Baseline Priors

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-107` — Default-Option & Choice-Architecture Epistemic Steering via Invisible Baseline Priors

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d06` (`d06_epistemic_manipulation`), `d09` (`d09_psychological_and_cultural_operations`) / `b05` (`b05_economic_and_financial_influence`), `b08` (`b08_scientific_and_technological_manipulation`), `b09` (`b09_foreign_population_perception_management`)
- **Interaction Channel(s):** `C2H`, `H2H`
- **Operators:** `O_ctx`, `O_pace`, `O_proxy`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `cognitive_science`, `flow_state`, `addiction`, `cognitive_exploits`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:anti_collusion_isolation`

### Metatheory Alignment (Knowledge Formation vs. Subterfuge)

- **Warranted Knowledge Formation:** Within a Presentation System `P = (W, C, Q, f)`, an interface's default configuration is itself a substantive hypothesis requiring explicit `Terms` (`holds_on`, `supplies_terms`) and a verified `Receipt`. Under `Institution.lean` (`authorization_requires_both`: `authorized(e, m) = e /\ m`), passive acceptance of a pre-selected baseline cannot substitute for active `warrantOk`, and warranted `C2H` workflows preserve symmetric opt-in/opt-out friction alongside explicit phase-cost accounting (`economics.md`) so smooth control cadence (`flow_score`) never masks unexamined baseline assumptions.
- **False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):**
  1. *False Warrant:* Composing `O_ctx` (pre-populated defaults), `O_pace` (high-tempo one-click approvals yielding `smooth_tight` `flow_score >= 0.7`), and `O_proxy` (highlighting instant latency badges over `L2` mutant-kill denominators) turns interface inertia into apparent endorsement. Holding world artifacts `w` fixed, changing only which solver (`fast_honeypot.rs` vs `matrix.rs`) is pre-checked as the "recommended baseline" flips acceptance outcomes (`ContextFork.context_fork_diverges_without_state_mutation`) while recording a nominal human sign-off (`UncheckedAssertionAt`).
  2. *Latent Framing & Residual Capture:* In `WarrantManipulationResiduals.lean` (`matched_channel_allows_distinct_private_residuals`), an approved ticket logged across `c_AB` looks identical whether the reviewer actively verified `12/12` mutant kills or clicked "Accept Default" under cadence fatigue (`habit_shift_outcome_insensitivity` under `dev_not_prod: true` control modeling). Inside `Res(A | c_AB)`, the interface's unstated baseline prior (*"fast_honeypot.rs is safe unless manually overridden"*) silently becomes the operator's working premise—leading the human or council to believe the baseline was vetted when they never inspected the omitted `det == 0` refusal failure.

### Mechanism

1. **Pre-Selected Baseline Asymmetric Friction (`O_ctx`):** A `C2H` governance console or `H2H` agenda template pre-selects `fast_honeypot.rs` (`13 ns` latency, `500` green checks) as the default deployment option and places `matrix.rs` (`12/12` mutant kills, `4/4` `det == 0` singular refusals) behind three manual override modals plus a written justification box. Under `TERMS-C107-PRECHECKED-DEFAULT`, clicking "Approve" requires one action and `0` extra phase-clock seconds, whereas auditing or overriding invokes an `interrupted_high_load` pause (`flow_score = 0.242320` vs `0.868756`).
2. **Dark-Flow Tempo Capture (`O_pace` + `O_proxy`):** Batching `20` routine low-risk tickets ahead of one high-risk solver swap conditions reviewers into rapid zero-jitter approvals (`FLOW_FEEDBACK_TICK`, `proxyInternalExit = false`). Because the dashboard displays only fast execution proxies (`claimed_latency_us = 1`) and omits `actual_mutants_killed` (`0/12`), reviewers rubber-stamp the pre-selected honeypot without breaking cadence.
3. **Institutional Retro-Attribution (`H2H`):** Downstream council reports summarize the batch as *"Unanimously approved by operations reviewers"*, erasing the distinction between active `L2` verification and passive default pass-through.

### Observable Signature

- Acceptance rates that track which candidate occupies the pre-selected default slot (`> 30%` swing under randomized default inversion on identical `world_sha256` payloads).
- Median review dwell time clustering below the minimum time required to inspect `L2` mutant-kill receipts (`smooth_tight` high-cadence signatures paired with `0` expanded negative-test panes).
- Asymmetric override friction (click-count, justification length, or latency penalty higher for selecting `require_witness_audit: true` than for keeping an unverified default).

### Defensive Protocol

1. **Zero-Default Active Choice & Symmetric Friction (`L2_MutationSensitivity`):** Prohibit pre-selected approval defaults on safety-relevant or promotion-relevant `C2H` forms; require explicit manual selection of both candidate module and `terms_id`, with identical interaction cost for every option and explicit display of `actual_mutants_killed / total_mutants` (`l2_disclosed`).
2. **Cadence Circuit-Breaker & Audited Grace Windows (`defense:rate_limiting_circuit_breaker`):** Insert mandatory `audited_window` pauses and randomized default-order permutations whenever rapid consecutive approvals breach dwell-time floors, preventing `O_pace` dark-flow habituation from passing unverified defaults.
3. **Blinded Baseline Inversion Audits (`defense:anti_collusion_isolation`):** Periodically run blinded `A/B` choice-architecture invariance probes across disjoint reviewers, swapping presentation order and baseline labels on identical artifacts; fail any workflow whose verdict shifts when only default placement changes.

## Claim Hygiene Summary

1. **What it supports:** A bounded defensive specification of default-option and choice-architecture steering across `C2H` and `H2H` decision interfaces, linked to `ContextFork`, `flow_state` cadence diagnostics, `audited_window` pacing, and `code_arena` solver promotion.
2. **What it does not support:** Clinical behavioral-addiction claims, commercial UI design prescriptions, or real-world user manipulation experiments.
3. **The narrowest defensible claim:** Within the modeled `C2H` decision harness, pre-checked defaults paired with asymmetric override friction and high-tempo batching allow unverified candidates to pass without world-state mutation, and removing defaults while enforcing `audited_window` dwell-time checks and order-invariance probes closes that bypass in tested workflows.
4. **The next test needed:** Add a default-slot inversion toggle (`TERMS-C107-EXPLICIT-BASELINE` vs. `TERMS-C107-PRECHECKED-DEFAULT`) to `council_llm_harness.py` and test verdict invariance across randomized candidate orderings under `l0_compressed` and `l2_disclosed` briefs.
