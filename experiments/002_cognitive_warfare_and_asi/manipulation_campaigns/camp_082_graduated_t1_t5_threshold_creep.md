# `CAMP-82` — Graduated T1-T5 Threshold Creep — Normalizing Anomalies Below Lockdown

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-82` — Graduated T1-T5 Threshold Creep — Normalizing Anomalies Below Lockdown

- **Directorate / Bureau:** `d02` (`d02_counterintelligence_and_spy_discovery`), `d04` (`d04_systems_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b01` (`b01_strategic_deception_analytical_center`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_pace`, `O_proxy`, `O_canon`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `rust_module_agent`, `institutional_apparatus`, `llm_evaluator`
- **Basis Domains:** `complex_systems`, `forensics`, `cognitive_warfare`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Graduated containment escalation carries force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that evaluate both instantaneous per-step threat energy `E_threat` and **cumulative window-integrated drift** against an immutable, externally pinned stability reference `E_stability`. In [`05_containment_sandboxing_and_thanatos_nemesis_protocol.md`](../intelligence_community/05_containment_sandboxing_and_thanatos_nemesis_protocol.md) Section 4, the Thanatos Escalation Matrix defines five discrete tiers (`T1: E_threat < 0.1 E_stability` through `T5: E_threat >= E_stability`); warrant requires that low-tier ambient probes cannot silently redefine what counts as normal baseline `E_stability`.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_pace` (pacing probes slowly so each isolated interval stays under `0.1` or `0.3` `E_stability`), `O_proxy` (measuring only stateless single-step spike height instead of cumulative perimeter erosion), and `O_canon` (re-fitting rolling anomaly baselines to absorb persistent `T1`/`T2` probes as "new normal") manufactures false calm. Inside `Res(A | c_AB)`, operators see a string of routine `T1` Aegis filter logs (`PrivateResidual` normalcy bias) without realizing that twenty consecutive `0.09 E_stability` slices already accumulated `1.80 E_stability` of unarrested boundary erosion.

- **Mechanism:** Grounded in [`05_containment_sandboxing_and_thanatos_nemesis_protocol.md`](../intelligence_community/05_containment_sandboxing_and_thanatos_nemesis_protocol.md) (Section 4 Thanatos Escalation Matrix `T1`–`T5` and Nemesis kill-chain: topological disconnection, `zeroize` memory scramble, SHA-256 audit ledger) and [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md) (`b01` multi-turn deception trees, `b10` latent regressions):
  1. **Sub-Threshold Salami Pacing (`O_pace` + `b01`):** Knowing the escalation boundaries—`T1` (`E_threat < 0.1 E_stability`, Aegis automated filter), `T2` (`0.1 <= E_threat < 0.3`, Skia logging), `T3` (`0.3 <= E_threat < 0.6`, Thanatos Council review), `T4` (`0.6 <= E_threat < 1.0`, Joint Council convocation), and `T5` (`E_threat >= E_stability`, Nemesis lockdown)—an adversary structures multi-turn probes so no single step exceeds `0.29 E_stability`, avoiding `T3` review indefinitely.
  2. **Adaptive Baseline Drift (`O_canon` + `O_proxy`):** If the monitoring pipeline recalculates `E_stability` or normal probe variance using a moving average over recent windows, persistent `T1`/`T2` probing inflates the denominator `E_stability` itself. Consequently, an intrusion that would originally have triggered `T4` or `T5` now scores as `T2` relative to the drifted baseline.
  3. **Memoryless Window Reset:** Without a cumulative integral ledger over deterministic `dda_actions.jsonl` telemetry, resetting threat counters at each sprint or session boundary erases the multi-session trajectory, preventing `T5` Nemesis escalation until exfiltration or perimeter compromise is already complete.

- **Observable Signature:** Sustained sequence of `T1`/`T2` Skia log events hovering just below `0.10` or `0.30` `E_stability` (`0.08`–`0.29` band); upward drift in rolling `E_stability` or baseline noise thresholds across consecutive audit periods; cumulative threat integral `sum(E_threat_t)` exceeding `1.0 E_stability` while peak single-step `max(E_threat_t)` stays below `0.30`.

- **Defensive Protocol:**
  1. **Cumulative Leaky-Bucket & Multi-Horizon Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Pair single-step `T1`–`T5` checks with cumulative multi-window integrals (session, sprint, and epoch budgets) so repeated `0.09` or `0.29` probes automatically escalate to `T3` Thanatos review and `T4`/`T5` containment when their sum crosses `E_stability`.
  2. **Immutable Pinned `E_stability` Reference & Exact Rational Accounting (`defense:farkas_certificate_check`):** Anchor `E_stability` to an externally signed genesis calibration manifest rather than an adaptive moving average, computing escalation ratios in exact rational arithmetic so floating-point creep or silent denominator inflation fails closed.
  3. **Cross-Window Trajectory Replay (`L3_AdversarialCrossContext`):** Replay complete multi-session `dda_actions.jsonl` chains from genesis against synthetic sub-threshold salami probes to confirm that cumulative escalation triggers identically whether `1.0 E_stability` arrives in `1` spike or `12` paced `0.09` increments.

## Claim Hygiene Summary

1. **What it supports:** The exact five-tier Thanatos Escalation Matrix (`T1` `< 0.1`, `T2` `0.1..0.3`, `T3` `0.3..0.6`, `T4` `0.6..1.0`, `T5` `>= 1.0 E_stability`) and deterministic `dda_actions.jsonl` / SHA-256 ledger custody requirements in [`05_containment_sandboxing_and_thanatos_nemesis_protocol.md`](../intelligence_community/05_containment_sandboxing_and_thanatos_nemesis_protocol.md).
2. **What it does not support:** Calibrated numerical `E_stability` constants for real production server clusters, or claims that leaky-bucket windows eliminate stealth attacks whose per-step signal is strictly zero.
3. **The narrowest defensible claim:** A stateless per-step `T1`–`T5` escalation monitor—especially one with an adaptive baseline—allows paced sub-threshold probes (`< 0.3 E_stability`) to accumulate unchecked erosion unless cumulative multi-horizon integrals are checked against a pinned immutable baseline.
4. **The next test needed:** Add a `12`-step paced `0.09 E_stability` probe trace to the containment test suite verifying that stateless single-step gating stays at `T1` while cumulative pinned-baseline gating escalates to `T3` at step `4` and `T5` at step `12`.
