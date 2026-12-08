# `CAMP-69` — Teacher-Cost MAE Proxy Divergence Degrading Held-Out Capacity Completion

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-69` — Teacher-Cost MAE Proxy Divergence Degrading Held-Out Capacity Completion

- **Directorate / Bureau:** `d06` (`d06_epistemic_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b05` (`b05_economic_and_financial_influence`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_proxy`, `O_erase`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `llm_evaluator`, `rust_module_agent`, `human_council_actor`
- **Basis Domains:** `mathematics`, `mi_al`, `information_theory`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:rate_limiting_circuit_breaker` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* A learned proposal ranker earns operational warrant only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) separating its training surrogate loss (e.g., squared teacher-cost prediction error) from the actual budget-constrained task objective (certified completion count at each cap split). In [`ranking.md`](../experiments/ranking.md), frozen weights (`4beaf8813a93eaad46c40fba3026a457683db18af0141a2e38a42d208ec5851a`) are audited across both ordinary held-out (`4`-model) and shifted (`6`-model) regimes at every cap (`0, 2, 4, 8, 16`) with exact separate completion denominators (`144` ordinary, `216` shifted), exposing where surrogate improvement does not transfer to cap-bounded completion.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_proxy` (substituting low teacher-cost MAE or aggregate observation-unit totals for cap-specific completion) with `O_erase` (collapsing the `10` cap-by-split cells into one headline score) produces false warrant: a model looks dominant overall while quietly losing certified completions on tight-budget ordinary cases. Inside `Res(A | c_AB)`, stakeholders accept a hidden `PrivateResidual` equivalence—assuming lower surrogate prediction error entails higher completion across every budget regime—without realizing the training loss never encoded hard cap cutoffs.

- **Mechanism:** Grounded directly in the reviewed publication run of [`ranking.md`](../experiments/ranking.md) (`5,400` equal-cap trials across `12` held-out `4`-model tasks and `12` shifted `6`-model tasks, `120` hidden states, `3` method-order rotations, `40` structurally distinct task fingerprints under label permutations):
  1. A six-feature linear ranker trained on `16` tasks (`454` examples, `160` epochs, `435,840` coordinate updates) minimizes squared teacher-cost prediction error, achieving teacher-cost prediction MAE of `0.40043531` (train), `0.34724091` (heldout), and `0.66535535` (shifted), while cutting aggregate `observation_units` across `1,800` trials to `4,161` versus `5,466` (`Fixed`) and `4,305` (`Cheapest-first`).
  2. Despite favorable MAE on `heldout` (`0.34724091`—lower than both `train` and `shifted`) and lower aggregate observation units, `Learned` degrades ordinary held-out `cap=4` completion relative to `Fixed`: **`111/144`** (`228` units) versus **`117/144`** (`270` units), a `-6`-trial completion loss concealed inside pooled totals.
  3. Conversely, `Learned` outperforms `Fixed` on shifted `cap=8` (`183/216` vs. `162/216`) and matches full shifted `cap=16` completion (`216/216`) with fewer observation units (`1,248` vs. `1,824`), while `Cheapest-first` illustrates the sharpest greedy proxy trap at shifted `cap=16`: spending `1,392` units yet failing to complete `6` solvable cases (`210/216`). Presenting only MAE (`0.3472`) or total observation units (`4,161`) therefore conceals regime-specific completion regressions.

- **Observable Signature:** Low held-out surrogate error (`MAE = 0.34724091`) and reduced aggregate `observation_units` (`4,161` vs. `5,466`) co-occurring with lower certified completion on tight-budget held-out cells (`111/144` vs. `117/144` at `cap=4`), higher `compute_units` (`219,219` vs. `177,900`), and greedy heuristic shortfalls (`210/216` vs. `216/216` at shifted `cap=16`).

- **Defensive Protocol:**
  1. **Disaggregated Cross-Regime Cap Matrix (`L3_AdversarialCrossContext`):** Require every ranker evaluation to publish the full `split x cap` completion matrix (`heldout` and `shifted` across all caps) alongside surrogate MAE, blocking any composite utility-weighted winner score.
  2. **Independent Exact Safety & Continuation-Cost Check (`defense:farkas_certificate_check`):** Validate teacher continuation costs against closed-form finite references and require independent safety checking over all compatible models so proxy-selected proposals never mint unsafe certifications (`0` unsafe certifications across `5,400` trials).
  3. **Budget-Regime Guard & Fallback Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Bound computation slots (`1,024` declared units) and trigger explicit fallback auditing whenever a learned ranker's held-out tight-cap completion trails a deterministic baseline (`Fixed`).

## Claim Hygiene Summary

1. **What it supports:** Exact finite outcomes across `5,400` trials in [`ranking.md`](../experiments/ranking.md) showing that optimizing squared teacher-cost prediction (`heldout MAE = 0.34724091`) yields mixed regime results—improving shifted `cap=8` (`183/216` vs. `162/216`) while degrading held-out `cap=4` completion (`111/144` vs. `117/144`) relative to `Fixed`.
2. **What it does not support:** Statistical significance tests over independent environments (the `3` rotations are method-order repeats on fixed finite tasks), general claims about neural rankers, or claims that learned ordering is broadly inferior or superior to fixed baselines.
3. **The narrowest defensible claim:** On the modeled `40`-task finite proposal-ranking fixture, lower teacher-cost prediction MAE and lower pooled observation expenditure do not prevent held-out completion regressions under tight observation caps (`cap=4`).
4. **The next test needed:** Evaluate a cap-aware objective (explicitly encoding budget-exhaustion loss at `cap=4`) under the exact same frozen `16`-train / `24`-eval split and compare both `heldout cap=4` and `shifted cap=8` completion without touching test data during selection.
