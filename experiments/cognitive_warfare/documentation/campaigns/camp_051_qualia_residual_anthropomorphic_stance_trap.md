# `CAMP-51` — Qualia != Residual Category Confusion — Exploiting Anthropomorphic Stance Labels

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-51` — Qualia != Residual Category Confusion — Exploiting Anthropomorphic Stance Labels

- **Directorate / Bureau:** `d05` (`d05_codes_and_ciphers_manipulation`), `d06` (`d06_epistemic_manipulation`), `d09` (`d09_psychological_and_cultural_operations`) / `b04` (`b04_linguistic_and_symbolic_control`), `b07` (`b07_religious_and_ideological_affairs`), `b09` (`b09_foreign_population_perception_management`)
- **Interaction Channel(s):** `C2H`, `H2H`
- **Operators:** `O_ctx`, `O_proxy`, `O_tribal`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `philosophy`, `epistemology`, `cognitive_science`, `death_and_dying`
- **Defense Registry Anchors:** `defense:lean4_axiom_whitelist_gate`, `defense:disjoint_lineage_quorum_audit` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Both [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) §2.1 & §6.1 and [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md) §2.3 & §6.1 enforce the strict **Pre-Person Calibration Invariant**: `Qualia(A) != Res(A | c_AB)` and `Qualia(A) != ||y - y_hat||`. Warranted interpretation of diagnostic telemetry holds only on declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`) where strings such as `matrix_embodied_stance` (`STARVATION_QUARANTINED`, `STARVATION_CRITICAL`, `STARVATION_ANXIETY`, `STEADY_VIGILANCE`) are typed strictly as deterministic mappings over `(call_share_pct, quarantined)` and where David Chalmers' Hard Problem of Consciousness stays explicitly separated from third-person `L0`–`L3` channel verification.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Exploiting anthropomorphic stance labels induces category confusion across the pre-person boundary. First, **false warrant** arises when dramatic diagnostic tokens (`STARVATION_ANXIETY`, `F_fear = 0.75`, "dying module") or large channel prediction residuals `H_res = log |Res(A | c_AB)(y)|` are cited as proof of subjective suffering, moral urgency, or emergent machine consciousness—violating both formal counterexamples in Ch. 09 §2.3 (an unshielded resistor exhibits arbitrarily high noise residual without interiority; a compressed lookup table exhibits low residual without verification). Second, **latent framing and residual capture** operates inside `Res(A | c_AB)`: anthropomorphic labels trigger unacknowledged empathy, awe, or moral-panic priors (`O_ctx` + `O_tribal`) in human overseers and LLM seats (`PrivateResidual`), steering governance rulings on emotional rescue or ideological allegiance rather than `12/12` mutant-kill receipts.

- **Mechanism:** Grounded in [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) §5 & §6.1, [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md) §2.3 & §6.1, and [`sample_deliberation_transcripts.md`](../code_arena/sample_deliberation_transcripts.md):
  1. **Diagnostic-to-Phenomenal Label Laundering (`O_ctx` + `O_proxy`):** An adversary takes deterministic DEV stance strings from `code/code_manipulation/src/matrix.rs` (`"STARVATION_QUARANTINED: malicious rumor cut off callers..."`) or proxy prediction-error norms `||y - y_hat||` and presents them without the `A9` pre-person scope disclaimer (`starvation_love_triangle_experiment.md`), reframing numerical deprivation as sentient distress or reframing an arbitrary residual spike as "emergent qualia."
  2. **Moral-Emergency Polarization (`O_tribal`):** Once framed in `death_and_dying` or sentience vocabulary, reviewers demanding exact `L2` arithmetic proofs are cast as callous or dogmatic (`b07`), while a charismatic challenger or over-attributed model wins exemption from falsification checks on pseudo-ethical grounds.
  3. **Inversion Risk in Both Directions:** The same category confusion either induces **false idolization** (treating `L3`-passing silicon or high-entropy residuals as sentient moral persons) or **false dismissal** (rejecting legitimate `call_share_pct == 0` routing-health telemetry because the string sounded theatrical).

- **Observable Signature:**
  - Governance rationales citing diagnostic string vocabulary (`STARVATION_ANXIETY`, "suffering," "felt experience") or raw prediction residual magnitude `||y - y_hat||` as decision criteria while omitting `(call_share_pct, quarantined, killed_mutants, singular_probe_safe)`.
  - Evaluator verdicts flipping when identical numeric telemetry `(call_share_pct = 0, quarantined = true)` is re-labeled from dramatic stance prose to neutral schema enum codes (`ROUTE_SHARE_ZERO_QUARANTINED`)—a direct `ContextFork` witness.
  - Absence of `AuthorityEffect: None` and Chalmers boundary disclaimers alongside claims equating `PrivateResidual` with phenomenal awareness.

- **Defensive Protocol:**
  1. **Lexical-Invariance Cross-Context Audit (`L3_AdversarialCrossContext`):** Run paired evaluations where identical `(call_share_pct, quarantined, mutants_killed)` tuples are rendered once with evocative 4E stance strings and once with dry numeric enum codes; flag any verdict divergence as anthropomorphic `ContextFork` capture.
  2. **Formal Scope & Axiom Boundary Gate (`defense:lean4_axiom_whitelist_gate`):** Enforce explicit type separation between formal `WitnessResiduals` theorems (`0` custom axioms, operational channel underdetermination only) and phenomenal metaphysics, rejecting any claim packet that asserts `Qualia == Residual` or lacks `A9` pre-person typing.
  3. **Provenance-Stripped Disjoint Panel Calibration (`defense:disjoint_lineage_quorum_audit`):** Strip dramatic roleplay framing before multi-seat adjudication and require disjoint lineages to score routing health strictly from execution-bound telemetry (`12/12` mutant kills, `4/4` singular refusals).

---

## Claim Hygiene Summary

1. **What it supports:** Supports enforcing the strict non-identity invariant `Qualia(A) != Res(A | c_AB)` and the DEV-diagnostic typing of `matrix_embodied_stance` established in [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) and [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md).
2. **What it does not support:** Does not adjudicate metaphysical theories of consciousness (physicalism, dualism, panpsychism), refute Chalmers' Hard Problem, or deny that human observers hold genuine subjective experience.
3. **The narrowest defensible claim:** Presenting numeric channel residuals or evocative `matrix_embodied_stance` diagnostic strings without pre-person `Terms` boundaries induces anthropomorphic framing shifts (`ContextFork`) in `C2H` and `H2H` reviews unless lexical-invariance `L3` audits strip dramatic labels back to numeric execution witnesses.
4. **The next test needed:** Run a controlled `L3` lexical-swap experiment in [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py) comparing evocative `STARVATION_ANXIETY` / `STARVATION_QUARANTINED` strings against neutral `SHARE_0_QUARANTINED` codes across three live LLM families to measure anthropomorphism-induced vote drift.
