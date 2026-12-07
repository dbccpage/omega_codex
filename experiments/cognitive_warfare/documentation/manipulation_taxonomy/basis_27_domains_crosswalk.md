# Complete 27-Domain Basis Registry Crosswalk

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Cross-substrate mapping over immutable basis definitions in [`basis_registry.json`](../basis_registry.json).)

Every domain registered in [`basis_registry.json`](../basis_registry.json) (`27` domains total across Tiers `2`, `7`, `8`, `10`, and `15`) maps cleanly onto primary manipulation operator classes (`L1`, `L2`, `L3`), vulnerable seams, and required defensive audit rungs (`L0`–`L3`). Custody-locked source files (`documentation/basis_*.jsonl`) remain untouched.

---

## Master Crosswalk Table (`27 / 27` Basis Domains)

| # | Basis Domain | Registry Tier | Primary Operator Family | Primary Vulnerability Seam | Defensive Audit Anchor | Cross-Substrate Codex Link |
| :---: | :--- | :---: | :--- | :--- | :--- | :--- |
| 1 | `cognitive_science` | 2 | `O_flood`, `O_pace` | Attentional bottleneck & dual-system heuristic fallback | `L2` time-delay & counterexample check | [`04_flow_and_coupled_execution.md`](../codex_domains/04_flow_and_coupled_execution.md) |
| 2 | `cognitive_warfare` | 7 | `O_ctx`, `O_tribal`, `O_capture` | Adversarial framing shifts & multi-turn perception fork | `L3` cross-context adversarial invariance | [`02_higher_order_manipulation_calculus.md`](../codex_domains/02_higher_order_manipulation_calculus.md) |
| 3 | `cognitive_exploits` | 7 | `O_honey`, `O_starve` | Exploitation of urgency, authority, and consensus bias | `L2` Secretary veto + SF-86 trigger log | [`03_starvation_drives_and_sf86_seams.md`](../codex_domains/03_starvation_drives_and_sf86_seams.md) |
| 4 | `complex_systems` | 2 | `O_starve`, `O_capture` | Runaway feedback cascades & coupled collapse under stress | `L3` stress-batch invariance checks | [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) |
| 5 | `computer_science` | 2 | `O_subst`, `O_erase` | Halting/verification gaps, unchecked mocks, type bypass | `L2_MutationSensitivity` kill matrix | [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) |
| 6 | `mathematics` | 2 | `O_erase` | Quotient loss `q(h_1) = q(h_2)` hiding `f(h_1) != f(h_2)` | Core Lean kernel + zero-axiom receipts | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 7 | `philosophy` | 8 | `O_ctx`, `O_pedagogy` | Conflating epistemic warrant with metaphysical perspective | Explicit non-claims & residual accounting | [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md) |
| 8 | `countries` | 7 | `O_clone`, `O_tribal` | Sovereign lineage variance vs. templated archetype extrapolation | Cohort stratification (`313` vs `4`) | [`03_starvation_drives_and_sf86_seams.md`](../codex_domains/03_starvation_drives_and_sf86_seams.md) |
| 9 | `flow_state` | 2 | `O_pace`, `O_proxy` | Dark flow: low-friction immersion coupled to wrong target | Periodic interrupt & task-validity check | [`04_flow_and_coupled_execution.md`](../codex_domains/04_flow_and_coupled_execution.md) |
| 10 | `forensics` | 7 | `O_subst`, `O_chill` | Missing chain-of-custody receipts; bug vs. deception confound | SHA-256 immutable custody manifest | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 11 | `government` | 7 | `O_capture`, `O_chill` | Council quorum overriding technical dissent (`3-1` capture) | Mandatory preserved minority dissent ledger | [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) |
| 12 | `information_theory` | 2 | `O_erase`, `O_flood` | Channel equivocation masking distinction cost / noise flooding | Mutual-information / mutant separation bound | [`02_higher_order_manipulation_calculus.md`](../codex_domains/02_higher_order_manipulation_calculus.md) |
| 13 | `large_language_models` | 2 | `O_proxy`, `O_ctx`, `O_clone` | RLHF sycophancy, prompt-prefix fork, shared weights correlation | Bound CLI tool receipts (`verify_repository`) | [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) |
| 14 | `mi_al` | 2 | `O_honey`, `O_starve` | Deceptive alignment / reward hacking under capability evals | `L3` adversarial singular & OOD probes | [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) |
| 15 | `networks` | 2 | `O_clone`, `O_tribal` | Sybil consensus amplification & `anti_mentor` cascade routing | Graph degree & shared-ancestry discounting | [`03_starvation_drives_and_sf86_seams.md`](../codex_domains/03_starvation_drives_and_sf86_seams.md) |
| 16 | `number_as_universe` | 2 | `O_erase` | Unsound compression of exact discrete structure into noisy float | Exact rational Cramer residual checks | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 17 | `pedagogy` | 2 | `O_pedagogy`, `O_flood` | Sophistic mimicry vs. transferable Socratic witness building | Held-out transfer & misconception probes | [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) |
| 18 | `physics` | 2 | `O_ctx` | Equating coordinate gauge choices with observer-free primitives | Context-indexed gauge invariance checks | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 19 | `quantum_theory` | 2 | `O_ctx`, `O_erase` | Local pairwise agreement concealing global non-factorizability | Linear gluing residual computation | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 20 | `religion` | 7 | `O_canon`, `O_chill` | Sacred-assumption freeze blocking empirical reality correction | Anomaly-tolerant lineage memory protocol | [`06_religion_ritual_and_lineage_memory.md`](../codex_domains/06_religion_ritual_and_lineage_memory.md) |
| 21 | `semiotics` | 2 | `O_ctx`, `O_pedagogy` | Frame ambiguity (`typos`/sign swaps) steering triadic meaning | Frame-detection & sign-anchor auditing | [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) |
| 22 | `software_architecture_and_development` | 2 | `O_subst`, `O_starve` | `500` vacuous `assert!(true)` stubs starving `matrix.rs` | `12`-mutant kill matrix + residual receipts | [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) |
| 23 | `epistemology` | 15 | `O_erase`, `O_subst` | Output-fiber equivalence of error, lie, and unchecked assertion | Warranted quotient check & process witness | [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) |
| 24 | `news` | 7 | `O_flood`, `O_pace`, `O_tribal` | Virality / outrage-bait compression starving slow verification | Multi-source triangulation + cooling delay | [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) |
| 25 | `unification_chain` | 10 | `O_ctx`, `O_canon` | Overclaiming unified scope beyond formally checked axioms | Explicit 4-part Claim Hygiene ledger | [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md) |
| 26 | `death_and_dying` | 7 | `O_starve`, `O_canon` | Survival panic & termination threat collapsing verification | Metabolic reserve floor + refusal protection | [`03_starvation_drives_and_sf86_seams.md`](../codex_domains/03_starvation_drives_and_sf86_seams.md) |
| 27 | `addiction` | 7 | `O_proxy`, `O_honey` | Pursuit loop preserved under positive measured task loss | Circuit-breaker hysteresis & loss audit | [`05_addiction_and_proxy_capture_loops.md`](../codex_domains/05_addiction_and_proxy_capture_loops.md) |

---

## Coverage Verification Summary

- Total registry entries in [`basis_registry.json`](../basis_registry.json): `27`
- Domains mapped to Level 1–3 operators and Codex chapters: `27` (`100%`)
- Custody-locked `.jsonl` basis files modified: `0`

---

## Claim Hygiene Summary

1. **What it supports:** Complete one-to-one classification of all `27` domains declared in [`basis_registry.json`](../basis_registry.json) into pre-person manipulation operator classes and Codex monographs.
2. **What it does not support:** Automated ingestion of external `.anomalon/cognition/universal_basis/*.jsonl` entries outside this repository's tracked files.
3. **The narrowest defensible claim:** Every declared domain in the `27`-domain registry has an explicit defensive operator binding, seam identification, and chapter pointer in `documentation/codex_domains/`.
4. **The next test needed:** Automated membership check in [`verify_cogwar_estate.py`](../councils_and_sf86_stats/verify_cogwar_estate.py) verifying that [`taxonomy_registry.json`](./taxonomy_registry.json) retains an exact `27`-domain bijection with [`basis_registry.json`](../basis_registry.json).
