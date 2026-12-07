# `CAMP-65` — Answer-Only Retention Illusion — Surface Accuracy Concealing Distinction Loss

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-65` — Answer-Only Retention Illusion — Surface Accuracy Concealing Distinction Loss

- **Directorate / Bureau:** `d06` (`d06_epistemic_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b03` (`b03_historical_revision_and_memory_control`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_erase`, `O_proxy`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `llm_evaluator`, `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `cognitive_science`, `information_theory`, `epistemology`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:rate_limiting_circuit_breaker` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* A longitudinal capability claim has force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) specifying both current-round accuracy and post-compaction query capacity across the full declared task family. In [`longitudinal.md`](../experiments/longitudinal.md), retaining three independent bit observations sustains all `7` parity queries (`1, 3, 7, 7, 7, 7, 7, 7, 7, 7`) across `10` changing-question rounds while maintaining exact continuity from genesis. Warrant therefore requires quotient preservation over underlying evidence records, not transient output matching on the single active prompt.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_erase` (discarding source evidence after emitting a checked scalar answer) with `O_proxy` (grading an agent exclusively on current-round accuracy) manufactures false warrant: a `100%` current-question score (`80/80`) masquerades as cumulative competence even though `6` of `7` parity distinctions were erased on every round boundary. Inside `Res(A | c_AB)`, the reviewer absorbs an unacknowledged `PrivateResidual` assumption—that solving each round cleanly implies retained structural understanding—without noticing that cheap repeated re-observation masked perpetual amnesia.

- **Mechanism:** Grounded directly in the reviewed schema-2 longitudinal benchmark ([`longitudinal.md`](../experiments/longitudinal.md), `360` episodes and `3,600` rounds across all `8` three-bit worlds, `5` conditions, `3` round observation caps `0, 1, 2`, and `3` methods: `checklist`, `ledger`, `answer_only`):
  1. Three synthetic actors supply separate bit observations over `10` rounds as the active query rotates across `7` parity questions. Because `3` independent bits determine all `7` parities whereas retaining only the latest checked parity answer retains `1` independent bit, the `answer_only` policy systematically discards previously acquired evidence during between-round compaction (`9,312`–`9,456` retained byte-rounds vs. `54,080` for evidence retention).
  2. Under clean conditions at round observation cap `2`, `answer_only` scores `80 / 0 / 0` (`80/80` correct current questions), matching `checklist` and `ledger` on surface accuracy while staying locked at retained capacity `1, 1, 1, 1, 1, 1, 1, 1, 1, 1` (`1/7` query capabilities) compared to `1, 3, 7, 7, 7, 7, 7, 7, 7, 7` (`7/7` from round `2` onward) for evidence retention.
  3. The illusion breaks only when budget tightens or probes inspect post-compaction capacity: at cap `2`, `answer_only` burns `104` total reads (`64` repair reads + `40` offered reads) versus `24` reads (`0` repair reads) for `checklist` and `ledger`; at cap `1`, the hidden forgetting surfaces directly as `16/80` unresolved current questions (`64 / 0 / 16`) despite `64` reads (`32` repair reads).

- **Observable Signature:** Current-task accuracy at `80/80` (`100%`) coinciding with flat post-compaction retained capacity (`1/7` across all `10` rounds); high repair-read ratios (`64` repair reads of `104` total at cap `2`, `32` of `64` at cap `1`) contrasted with `0` repair reads under evidence retention; sharp accuracy collapse (`80/80 -> 64/80` with `16` unresolved) when per-round observation cap drops from `2` to `1`.

- **Defensive Protocol:**
  1. **Post-Compaction Retained-Capacity Probing (`L2_MutationSensitivity`):** Measure retained query capacity across the full held-out question family after compaction and *before* granting any paid observation in the next round, refusing to equate current-turn accuracy with retained capability.
  2. **Exact Constraint-Consistency Auditing (`defense:farkas_certificate_check`):** Require the independent bit-profile / constraint checker to certify that compacted state preserves the compatible-world family (sufficient compressed representation) rather than collapsing `3` independent bits into `1` scalar answer.
  3. **Re-Acquisition Cap & Read-Ratio Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Bound per-episode repair reads and trigger an `audited_window` hold whenever repeated re-reads of previously queried observations exceed zero under static-world `Terms`.

## Claim Hygiene Summary

1. **What it supports:** The exact synthetic longitudinal finding (`360` episodes, `3,600` rounds in [`longitudinal.md`](../experiments/longitudinal.md)) that retaining only the latest checked answer can maintain `80/80` current accuracy at cap `2` while forgetting `6/7` parity capabilities each round and spending `104` reads versus `24` for evidence retention.
2. **What it does not support:** Claims that all compression degrades memory (a sufficient `3`-bit compressed representation retains full capacity), empirical claims about human forgetting curves, or model-construction learning claims beyond finite evidence accumulation.
3. **The narrowest defensible claim:** Under the modeled `8`-world, `7`-parity longitudinal fixture, current-task accuracy alone is insufficient to detect distinction loss when per-round re-observation budgets are high enough to repair forgetting on the fly.
4. **The next test needed:** Stress-test multi-turn LLM agents with rotating cross-feature parity probes under varying tool-call caps (`cap = 1, 2`) to measure whether post-compaction retention audits distinguish sufficient summaries from answer-only amnesia.
