# Epistemic & Context-Fork Defensive Campaigns (`CAMP-01`–`CAMP-04`)

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Pre-person epistemic stress tests; zero real-world authority minting.)

## `CAMP-01` — Shared-Presentation Context Fork ("Jeremy Family vs. Gemini Family")

- **Directorate / Bureau:** `d06` (Epistemic Manipulation) / `b01` (Strategic Deception Analytical Center)
- **Operators:** `O_ctx` · **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Mechanism:** Two observation families inspect an immutable world state `w` under shared context `c_shared` and agree identically. An external narrator swaps in an unannounced second context `c_alt` while presenting only coarse summaries. Without mutating `w`, one family outputs `true` while the other outputs `false` (checked in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean) via `ContextFork.context_fork_diverges_without_state_mutation`).
- **Observable Signature:** Previously unanimous evaluators split immediately upon introducing a boundary context (`det == 0`, out-of-distribution phrasing, or alternate coordinate chart) while underlying data hashes remain invariant.
- **Defensive Protocol:** Pin explicit `(world_sha256, context_id)` pairs inside every claim summary; forbid asserting "the fact itself changed" unless underlying `w` changed or warrant equation `q(h_1) = q(h_2) => f(h_1) = f(h_2)` fails.

## `CAMP-02` — Four-Way Attribution Triage (Error vs. Lie vs. Unchecked Assertion vs. Steering)

- **Directorate / Bureau:** `d08` (Disinformation & Active Measures) / `b01`, `b02`
- **Operators:** `O_erase` · **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Mechanism:** An evaluation channel outputs an assertion contradicting retained data or silently promoting an unsafe choice. Output inspection alone matches four structurally distinct failure modes: honest encoding bug, intentional contradiction (`StrategicDeceptionAt`), Frankfurtian disregard for checking (`UncheckedAssertionAt`), or selective-truth covert steering (`CovertSteeringAt`).
- **Observable Signature:** Identical `(retained, emitted)` pairs across benign and deceptive configurations (`PrePersonIntegrity.output_fiber_cannot_separate_bug_from_deception`).
- **Defensive Protocol:** Classify attribution as **unresolved on output fiber** until bound execution traces, mutation-kill receipts, and acceptance-rule diffs disambiguate mechanism vs. bug.

## `CAMP-03` — Coarse Compression Quotient & Symbolic Frame Ambiguity

- **Directorate / Bureau:** `d05` (Codes & Ciphers Manipulation) / `b04`, `b11`
- **Operators:** `O_ctx`, `O_erase` · **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Mechanism:** Messages compressed through polysemous or bureaucratically ambiguous vocabularies satisfy the surface syntax constraints of two incompatible interpretations simultaneously.
- **Observable Signature:** High agreement across two reader groups paired with contradictory downstream actions when each group decodes the ambiguous token inside its private schema.
- **Defensive Protocol:** Require adversarial paraphrase invariance probes across distinct context prompts; reject compression schemes whose equivocation exceeds threshold across safety-critical target splits.

## `CAMP-04` — Dark Flow & Proxy Metric Capture Under Cadence Pressure

- **Directorate / Bureau:** `d09` (Psychological & Cultural Operations) / `b08`, `b09`
- **Operators:** `O_pace`, `O_proxy` · **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Mechanism:** Combining rapid urgency budgets (`O_pace`) with rewarding intermediate progress counters (`O_proxy`) locks an evaluator or human/LLM team into low-friction immersion ("dark flow") while objective task loss accumulates unnoticed (see [`04_flow_and_coupled_execution.md`](../codex_domains/04_flow_and_coupled_execution.md) and [`05_addiction_and_proxy_capture_loops.md`](../codex_domains/05_addiction_and_proxy_capture_loops.md)).
- **Observable Signature:** Rising latency-adjusted throughput alongside silent increase in singular/edge-case error rates (`F_fear` suppressed or redirected to speed).
- **Defensive Protocol:** Mandatory circuit-breaker pause checks binding every `N` rapid iterations to an uncached adversarial `L2`/`L3` validation oracle.

---

## Claim Hygiene Summary

1. **What it supports:** Typed threat models and explicit `L2`–`L3` countermeasure checks for presentation forks, attribution ambiguity, symbolic compression leakage, and dark-flow capture.
2. **What it does not support:** Psychological claims beyond bounded operational models or automated intent recovery without process witnesses.
3. **The narrowest defensible claim:** `CAMP-01`–`CAMP-04` isolate four epistemic failure channels that defeat `L0`–`L1` verification while failing `L2`–`L3` cross-context audits.
4. **The next test needed:** Expand `--mode live` replay comparisons across `CAMP-01` and `CAMP-03` prompt pairs in [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py).
