# `CAMP-47` — Micro-Attention Salience Bait vs Surprise-to-Resolution Inversion

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-47` — Micro-Attention Salience Bait vs Surprise-to-Resolution Inversion

- **Directorate / Bureau:** `d08` (`d08_disinformation_and_active_measures`), `d09` (`d09_psychological_and_cultural_operations`) / `b06` (`b06_social_media_and_network_manipulation`), `b09` (`b09_foreign_population_perception_management`)
- **Interaction Channel(s):** `C2H`, `H2H`
- **Operators:** `O_flood`, `O_pace`, `O_honey`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `institutional_apparatus`
- **Basis Domains:** `news`, `cognitive_exploits`, `information_theory`, `pedagogy`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:disjoint_lineage_quorum_audit` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Across short-form micro-attention channels (Threads, X threads, SMS, alert banners), warrant holds on declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`) when an opening contrast `m_1` generates bounded open-loop predictive surprise `S(m_1) = D_KL(P_open(. | m_1) || P_prior) + H(Y_target | m_1)` and the immediately linked follow-up `m_2` repays that loop with verifiable resolution payoff `R(m_2 | m_1) = I(Y_target; m_2 | m_1) * CostAdjust(t_resolve)` ([`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) §2.2). Warrant-expanding micro-attention exhibits a balanced Surprise-to-Resolution ratio `rho_SR(m_1, m_2) = R(m_2 | m_1) / (S(m_1) + eps) ~ 1` and high Signal-to-Noise compression `eta_SNR(m) = I_usable(m; f) / (|m| + lambda_noise * N_distractor(m))`, matching the two-post `<= 500ch` APS authoring pattern.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Salience-bait inversion maximizes `S(m_1)` via outrage binaries, manufactured paradoxes, or enticing hooks (`O_honey`) while starving actual resolution (`R(m_2 | m_1) -> 0`, driving `rho_SR << 1`). First, **false warrant** occurs when downstream institutions or feeds treat `L0` engagement velocity (clicks, reposts, replies, dwell time) as evidence of truth or comprehension (`UncheckedAssertionAt` in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)). Second, **latent framing and residual capture** operates inside `Res(A | c_AB)`: unresolved prediction errors keep the recipient's affective arousal elevated across subsequent reading steps, quietly biasing how unrelated evidence is scored in `PrivateResidual` without the recipient realizing that an unclosed click-trap altered their baseline acceptance threshold (`CovertSteeringAt`).

- **Mechanism:** Grounded in [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) §2.2, §3.2, and §5, alongside `anomalon_pedagogy_strategy.md`:
  1. **Arousal-Maximizing Hook Injection (`O_honey` + `O_flood`):** An opening message `m_1` substitutes tribal grievance, unverified superlatives, or false-binary shocks (`N_distractor(m)` spike) for a falsifiable `ContextFork` contrasting pair, inflating `S(m_1)` while stripping source locators and boundary tags `B(m_1)`.
  2. **Perpetual Loop Deferral (`O_pace`):** Instead of resolving the curiosity gap within bounded effort (`rho_SR ~ 1`), `m_2` stretches the thread across cliffhangers, urgent crisis alerts ("disappearing insight"), or opaque redirects, keeping `R(m_2 | m_1) -> 0` while harvesting interaction counts.
  3. **Engagement-As-Warrant Laundering:** Feed-ranking pipelines or institutional perception dashboards (`b06`, `b09`) interpret elevated `L0` impression/reply velocity as validation of the underlying claim, promoting zero-resolution hooks above lower-arousal, witness-backed disclosures.

- **Observable Signature:**
  - Extreme asymmetry `rho_SR << 1`: high opening surprise or engagement velocity paired with absent verifiable destination witness, missing SHA-256 source locator, or non-resolution at `m_2`.
  - Low `eta_SNR`: elevated `N_distractor` counts (ungrounded adjectives, moral-shock tokens, artificial countdown phrasing) per unit of transferable invariant `I_usable`.
  - Zero correlation between `L0` engagement metrics (clicks, shares, dwell) and `L2` reader accuracy when asked to state *which assumption limits the example*.

- **Defensive Protocol:**
  1. **Resolution-Completeness Gate (`L2_MutationSensitivity`):** Require every short-form claim entering institutional digests to bind `m_1` to a concrete `m_2` resolution artifact with explicit `Terms`, source locator, and `B(m_1)` boundary; score `L2` comprehension by testing whether readers identify the limiting assumption rather than counting clicks.
  2. **Arousal & Pacing Dampener (`defense:rate_limiting_circuit_breaker`):** Strip `O_pace` countdown wrappers and throttle bursty high-arousal threads until an `audited_window` resolution check confirms `rho_SR` meets minimum witness-closure thresholds.
  3. **Independent Provenance & Anti-Echo Audit (`defense:disjoint_lineage_quorum_audit`):** Discount viral repost cascades originating from correlated template lineages (`b06`, `b09`) so engagement volume cannot substitute for disjoint source verification.

---

## Claim Hygiene Summary

1. **What it supports:** Supports separating warrant-expanding micro-attention hooks (`rho_SR ~ 1`, high `eta_SNR`, concrete `ContextFork` contrast + immediate witness closure) from salience-bait capture (`rho_SR << 1`, `N_distractor` inflation) as formalized in [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md).
2. **What it does not support:** Does not support predictive neurocomputational laws for social-media feeds, automated engagement optimization, or population-level click-through forecasts on live platforms.
3. **The narrowest defensible claim:** Within bounded sequential micro-attention channels `(m_1, m_2)`, maximizing opening predictive surprise `S(m_1)` while withholding checkable resolution `R(m_2 | m_1)` drives `rho_SR << 1` and renders `L0` engagement telemetry blind to epistemic validity unless `L2` boundary-identification audits are enforced.
4. **The next test needed:** Construct a blind offline corpus of paired two-post threads (APS `ContextFork` pairs vs. zero-resolution outrage paraphrases) and measure whether `L2` assumption-identification checks separate them cleanly while `L0` salience ratings fail.
