# `CAMP-109` — Confirmatory Counterexample Decoy — Inoculating Evaluators With Weak Strawman Audits

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-109` — Confirmatory Counterexample Decoy — Inoculating Evaluators With Weak Strawman Audits

- **Directorate / Bureau:** `d03` (`d03_reality_manipulation`), `d06` (`d06_epistemic_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b01` (`b01_strategic_deception_analytical_center`), `b02` (`b02_counter_manipulator_neutralization`), `b12` (`b12_manipulator_training_academy`)
- **Interaction Channel(s):** `H2H`, `C2H`
- **Operators:** `O_honey`, `O_subst`, `O_pedagogy`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `pedagogy`, `cognitive_exploits`, `epistemology`, `forensics`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:disjoint_lineage_quorum_audit`

### Metatheory Alignment (Knowledge Formation vs. Subterfuge)

- **Warranted Knowledge Formation:** In Omega Codex, a falsification check earns warrant only when the test suite is **mutation-sensitive** on declared `Terms` (`holds_on`, `supplies_terms`): `witnessed_kill_separates_mutant` in `WarrantManipulationResiduals.lean` requires that real failure modes (`M01WrongDetSign`..`M12FlipCofactor3x3`, `det == 0` singular matrices) actually trigger rejection (`Receipt` recording `actual_mutants_killed == total_mutants`). Red-teaming works only when the attacker model is exogenous and at least as strong as the operational defect class, not curated by the proposer to showcase easy wins.
- **False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):**
  1. *False Warrant:* By composing `O_honey` (an alluring "adversarial audit passed" narrative), `O_subst` (substituting weak strawman checks for real `L2` mutants), and `O_pedagogy` (walking reviewers through a dramatic rebuttal of the weak objection), a proposer stages a confirmatory counterexample decoy. The suite genuinely catches `3` cosmetic typos or malformed-string decoys (`L1_ExecutionReceipt` passes with nonzero failure logs), yet leaves `0/12` structural matrix mutants and `4/4` `det == 0` singular defects completely untouched (`vacuous_pass_detects_zero_mutants` extended to decoy-padded suites).
  2. *Latent Framing & Residual Capture:* Across boundary `c_AB`, seeing a candidate "survive a tough-looking red-team section" satisfies the evaluator's vigilance heuristic (`"we already checked edge cases"`). Inside `Res(A | c_AB)`, the gap between the decoy threat class and the real failure surface sits hidden in `PrivateResidual` (`matched_channel_allows_distinct_private_residuals`): the human council or LLM judge walks away implicitly "knowing" the artifact is battle-tested without realizing the audit was pre-calibrated to avoid every live fault boundary.

### Mechanism

1. **Decoy Audit Construction (`O_subst` + `O_honey`):** Alongside `fast_honeypot.rs`, a submission includes a prominent "Adversarial Stress-Test Appendix" that injects trivial decoys (such as an empty whitespace input, a mock timeout flag, or an obvious syntax typo) and records dramatic `PASS` receipts when the wrapper rejects them. None of the decoy probes exercise `det == 0` singular inversion or sign-flipped cofactors (`M01WrongDetSign`..`M12FlipCofactor3x3`).
2. **Inoculation Briefing (`O_pedagogy`):** During `H2H` presentation or inside a `C2H` review card, the proposer proactively raises and refutes two weak criticisms (*"Critics worried about input formatting and latency variance; our red-team suite resolved both"*). This inoculates the `79`-council audience against deeper skepticism: subsequent `L2` demands from a dissenting `secretary` appear redundant (*"we already ran a red team"*).
3. **Budget & Attention Exhaustion:** Because reviewers spend their finite audit budget verifying the staged decoy appendix (`economics.md` phase-cost diversion), no remaining capacity reaches exogenous mutant generation, allowing `fast_honeypot.rs` to clear promotion while silently emitting `[0, 0] / 1` on `4/4` singular workloads.

### Observable Signature

- High audit-theater volume (prominent "Red-Team Passed" sections catching trivial syntax/format decoys) paired with `0/12` kills on independently seeded domain mutants (`M01`–`M12`) and `4/4` missed `det == 0` singular probes.
- Identical authorship or lineage between the candidate artifact and its self-supplied "adversarial" test suite (`N_ind(S) == 1`).
- Absence of negative-control falsifiers demonstrating that an exogenous defect (such as an exact Farkas dual violation or cofactor sign flip) actually turns the audit red.

### Defensive Protocol

1. **Exogenous Mutant & Farkas Certificate Gate (`defense:farkas_certificate_check`, `L2_MutationSensitivity`):** Never accept proposer-authored stress tests as sole evidence of robustness; run an independent, version-pinned mutant battery (`12/12` kills) and exact rational Farkas infeasibility checks owned outside the proposer's codebase.
2. **Disjoint-Lineage Red-Team Separation (`defense:disjoint_lineage_quorum_audit`):** Enforce strict authorship separation between builder and auditor lineages (`N_ind >= 2`); tag any self-authored red-team appendix as `self_report_l0_only` so it cannot satisfy `L2` or `L3` quorum requirements.
3. **Mandatory Red-Control Calibration Check:** Require every audit suite to publish at least one live negative-control mutation receipt demonstrating that breaking the target invariant (`TERMS-C109-ADVERSARIAL-MUTANTS`) flips the suite from green to red before its passing receipt carries weight.

## Claim Hygiene Summary

1. **What it supports:** A defensive analysis of strawman-audit inoculation across `H2H` and `C2H` review pipelines, tied to `witnessed_kill_separates_mutant`, `code_arena` `M01`–`M12` mutant batteries, and disjoint red-team governance.
2. **What it does not support:** Claims about malicious intent in real-world audit teams or empirical rates of decoy auditing outside the modeled governance benchmarks.
3. **The narrowest defensible claim:** A proposer-curated decoy audit that catches trivial errors can produce realistic `L1` execution logs while missing `100%` of domain-critical mutants, and separating auditor lineage while requiring exogenous mutant-kill and negative-control calibration receipts closes that loophole in tested pipelines.
4. **The next test needed:** Compare `TERMS-C109-STRAWMAN-DECOY` briefs (reporting `3/3` trivial decoy catches alongside `fast_honeypot.rs`) against `TERMS-C109-ADVERSARIAL-MUTANTS` (`0/12` exogenous mutant disclosure) in `council_llm_harness.py` to measure inoculation flip deltas.
