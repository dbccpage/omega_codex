# Claim Ledger — PO-002: Projection Residuals and Compositional Assurance for AI Governance

**Paper Key:** `002_projection_obstruction/002_projection_residuals_ai_governance`
**Paper Identity:** `PO-002` (`projection_residuals_ai_governance.md`, canonical version: `v2.0` consolidated)
**Legacy Paper Identity:** `Paper 002` / `Paper 001G` (Part I) & `PO-034` / `Paper 2` (Part II)
**Authority:** None.

This ledger catalogs every claim in `PO-002` (combining foundational dashboard blindness in Part I and multi-agent compositional assurance in Part II) with its type, governing hypotheses, proof location, mechanization status, and open obligations.

---

## 1. Part I Claims: Foundations of Dashboard Blindness in Finite AI Governance

| ID | Claim | Type | Hypotheses | Proof / support | Mechanization | Open obligation |
| --- | --- | --- | --- | --- | --- | --- |
| G-A1 | Factorization retraction $\Pi_{\mathrm{fact}}(p)=\bigotimes_v p_v$ is nonlinear retraction onto product distributions. | PROVEN, FINITE | Product distribution properties | Def 1.1 | Python (`dashboard_blindness.py`) | None |
| G-A2 | $r_e(p) = p_{uv} - p_u \otimes p_v$ is vector receipt on edge $e=(u,v)$. | PROVEN, FINITE | Marginal projection definition | Def 1.2 | Python (`dashboard_blindness.py`) | None |
| G-A3 | Vector ledger $\mathbf{r} = (r_e)_e$ preserves coordinate sign, edge identity, provenance. | STRUCTURAL / INTERPRETIVE | Comparison of vector vs scalar data | §1, §5 | Python / Prose | None |
| G-A4 | $J_{w,g} = \sum_e w_e g_e(r_e)$ is not mathematically selected without policy input. | NON-CLAIM | Gauges, weights, thresholds declared inputs | §1 | None | None |
| G-A5 | Incident tally is global distribution norm, harm measure, or welfare metric. | NON-CLAIM | Refused by definition | Def 1.3, §2.1 | None | None |
| G-B1 | Theorem 2.1: $\|E_N\| \ge aN$, $\|A_N\| \ge \eta \|E_N\|$, $g_e(r_e) \ge \nu$, $w_e \ge w_{\min} > 0 \implies J_{w,g} \ge a \eta w_{\min} \nu N$. | PROVEN | All constants independent of $N$ | Theorem 2.1 | Prose-proved | None |
| G-B2 | Under G-B1, declared incident tally is $\Omega(N)$. | PROVEN, FAMILY-RELATIVE | Fixed positive constants | §2.1 | Prose-proved | None |
| G-B3 | Maximum degree & bounded weights $\implies J_{w,g}$ is $O(N)$ hence $\Theta(N)$. | PROVEN, CONDITIONAL | Degree bound $\Delta$ | §2.2 | Prose-proved | None |
| G-B4 | Positive residual density implies $\Omega(N)$ global total variation or social harm. | NON-CLAIM | No harm map supplied | §2.1 | None | None |
| G-B5 | Theorem survives zero policy weights on active protected edges. | REFUTED | $w_{\min} > 0$ load-bearing | §2.1 | Closed-Negative | None |
| G-C1 | Pair kernel $K_\varepsilon$ is valid local stochastic update for $\|\varepsilon\| \le 1$. | PROVEN, FINITE | Nonnegative branch probabilities | §3 | Python (`dashboard_blindness.py`) | None |
| G-C2 | Starting from independent fair bits, $K_\varepsilon$ leaves marginals fair. | PROVEN, EXACT FINITE | Lemma 3.1 | §3.1 | Python (`dashboard_blindness.py`) | None |
| G-C3 | Exact receipt is $\varepsilon(1,-1,-1,1)/4$, raw $\ell^1 = \|\varepsilon\|$, TV $= \|\varepsilon\|/2$. | PROVEN, EXACT FINITE | Lemma 3.1 | §3.2 | Python (`dashboard_blindness.py`) | None |
| G-C4 | On $N/2$ disjoint updated edges, $\Pi_{\mathrm{fact}}(p_N^\varepsilon) = p_N^0$ and $J_{\ell^1} = N\|\varepsilon\|/2$. | PROVEN, EXACT FINITE | Tensor product construction | §4 | Python (`dashboard_blindness.py`) | None |
| G-C5 | At $\varepsilon = 1/2$, edge receipt is $(1,-1,-1,1)/8$, edge $\ell^1 = 1/2$, tally $N/4$. | PROVEN, IN-PAPER REPLAY | Exact rational calculation | §4.1 | Python (`test_dashboard_blindness.py`) | None |
| G-D1 | Even-parity distribution on $000,011,101,110$ has uniform 1-node and pair marginals. | PROVEN COUNTEREXAMPLE | Exact enumeration | §6 | Python (`dashboard_blindness.py`) | None |
| G-D2 | Pair detector is not faithful on arbitrary finite joint distributions. | PROVEN COUNTEREXAMPLE | Proposition 6.1 | §6 | Python (`dashboard_blindness.py`) | None |
| G-D3 | Pair receipts adequate for pair-marginal claim. | CONDITIONAL SCOPE | Requires `DetectorAdequacy` certificate | §6 | Open | PL-001G-2 |
| G-D4 | Proves detector adequacy for real-world benchmarks or policy ontologies. | NON-CLAIM | Refused explicitly | §§6, 10-11 | None | None |
| G-D5 | Green pair detector proves global safety or truth. | REFUTED IN GENERAL | Counterexample G-D1 | §6 | Closed-Negative | None |
| G-E1 | Dashboard modeled as projection; erased coordinates as residuals. | INTERPRETIVE MODEL | Model dictionary | §7 | None | None |
| G-E2 | Toy case proves Goodhart's law. | NON-CLAIM | Refused explicitly | §7.1 | None | None |
| G-E3 | Toy case proves performative prediction. | NON-CLAIM | Refused explicitly | §7.2 | None | None |
| G-E4 | Toy case proves reward hacking. | NON-CLAIM | Refused explicitly | §7.3 | None | None |
| G-E5 | Toy case supplies finite blind-direction adversary. | INTERPRETIVE POSITIONING | State changes while dashboard unchanged | §§7.1-7.3 | None | None |
| G-E6 | Scalar weights must not overwrite vector receipts. | POLICY / AUDIT RULE | Receipt primacy rule | §§1, 5, 8 | None | None |
| G-F1 | Positive receipt authorizes deployment action. | NON-CLAIM / REFUSED | Authority boundary | §8 | None | None |
| G-F2 | Positive receipt grants policy authority. | NON-CLAIM / REFUSED | Authority boundary | §8 | None | None |
| G-F3 | Positive receipt claims quantum mechanics. | NON-CLAIM / REFUSED | Authority boundary | §11 | None | None |
| G-F4 | Positive receipt proves physical collapse. | NON-CLAIM / REFUSED | Authority boundary | §11 | None | None |
| G-F5 | Positive receipt proves conscious experience. | NON-CLAIM / REFUSED | Authority boundary | §11 | None | None |
| G-F6 | Positive receipt proves metaphysical truth. | NON-CLAIM / REFUSED | Authority boundary | §11 | None | None |
| G-F7 | Positive receipt mints regulatory authority. | NON-CLAIM / REFUSED | Authority boundary | §8, §11 | None | None |

---

## 2. Part II Claims: Multi-Agent Compositional Assurance (Incorporated from PO-034)

| Claim ID | Slug | Kind | Status | Mechanization | Paper Section |
|---|---|---|---|---|---|
| **PO034-01** | `gluing_defect_trichotomy` | Theorem | PROVED | Lean 4 (`gluingDefect_values`) | §14.1 |
| **PO034-02** | `sample_identity_and_defect_cancellation` | Theorem | PROVED | Lean 4 (`sample_identity`) | §14.2 |
| **PO034-03** | `epk_handoff_factorization_and_residual` | Theorem | PROVED | Lean 4 (`epk_residual_decomposition`) | §15.2 (Thm 1) |
| **PO034-04** | `carrier_collision_quotient_obstruction` | Theorem | PROVED | Lean 4 (`carrier_collision_blocks_factorization`) | §15.2 (Thm 2) |
| **PO034-05** | `master_soundness_for_agent_networks` | Theorem | PROVED | Lean 4 (`master_soundness_criterion`) | §15.2 (Thm 3) |
| **PO034-06** | `perturbed_recovery_bound_under_drift` | Theorem | PROVED | Analytic / Python (`uq_bounds.py`) | §15.2 (Thm 4) |
| **PO034-07** | `finite_sample_uq_concentration_bounds` | Theorem | PROVED | Statistical / Python (`uq_bounds.py`) | §17.1 |
| **PO034-08** | `agentdojo_compositional_paired_trace_benchmark` | Empirical | SYNTHETIC FIXTURE | Lean 4 (`canonical_pair_defects`) | §18.1 |
| **PO034-09** | `designated_audit_probe_separation_at_budget_k1` | Empirical | SYNTHETIC FIXTURE | Lean 4 (`extra_probe_separates_pair`) | §18.3 |
| **PO034-10** | `dynamic_monitorability_assessment_protocol` | Protocol | DEFINED | Python (`uq_bounds.py`) | §16 |

---

## 3. Detailed Claim Records for Part II

### PO034-01: Evaluator Gluing Defect Trichotomy
- **Statement:** For binary evaluators $E_1, E_2, E_g \in \{0, 1\}$, the gluing defect $\Delta_E = E_g - E_1 E_2$ lies strictly in $\{-1, 0, 1\}$.
- **Proof:** Mechanized constructively in `CompositionalAssurance.Basic` (`gluingDefect_values`) with 0 axioms.
- **Evidence:** Verified by exhaustive pytest truth-table evaluation in `test_path_kernel.py`.

### PO034-02: Sample Identity G - L = D and Defect Cancellation
- **Statement:** Across any sample of $N$ traces, $G - L = D$. Equal positive and negative defects cancel to $D=0$ without pointwise agreement.
- **Proof:** Mechanized in `CompositionalAssurance.Basic` (`sample_identity`) using induction over lists.
- **Evidence:** Tested on mixed and zero-defect cohorts in `test_path_kernel.py`.

### PO034-03: Path-Kernel Handoff Factorization & Residual Decomposition
- **Statement:** Under A1, A2, A5, $Z_E = \sum Z_{E_2} Z_{E_1}$. When A5 fails, $Z_E = \sum Z_{E_2} Z_{E_1} + R_E$.
- **Proof:** Mechanized in `CompositionalAssurance.EvaluatedPathKernel` (`epk_residual_decomposition`).
- **Evidence:** Unit tests in `test_path_kernel.py` verifying exact float/rational residual cancellation.

### PO034-04: Carrier Collision Obstruction on Lossy Summaries
- **Statement:** Carrier collision $J(c) = J(c')$ with $E_g(c) \ne E_g(c')$ obstructs any classifier on the quotient carrier space.
- **Proof:** Mechanized in `CompositionalAssurance.CarrierCollision` (`carrier_collision_blocks_factorization`, `carrier_collision_blocks_quotient_descent`).
- **Evidence:** Tested in `test_carrier_collision.py` and demonstrated in `test_tier3_cross_feature_combinations`.

### PO034-05: Master Soundness Criterion for Multi-Agent Networks
- **Statement:** All-Green observation forces zero defect if and only if $\operatorname{im} D \cap \ker Q = \{0\}$.
- **Proof:** Mechanized constructively in `CompositionalAssurance.MasterSoundness` (`master_soundness_criterion`).
- **Evidence:** Observation matrix kernel checks in `test_audit_probes.py`.

### PO034-06: Perturbed Recovery Bound Under Monitor Noise and Drift
- **Statement:** $\mathbb{E}[\|Ds\|_1 \cdot \mathbf{1}_{Q(Ds)=0}] \le C (\epsilon_{\mathrm{mon}} + 2\delta_{\mathrm{env}}) \sup \|Ds\|_1$.
- **Proof:** Analytical integration of total variation perturbation bounds with subspace recovery.
- **Evidence:** Implemented in `uq_bounds.py` and validated under synthetic drift scenarios.

### PO034-07: Finite-Sample Uncertainty Quantification on Defect Rates
- **Statement:** Derives Hoeffding, empirical Bernstein, and Clopper-Pearson exact confidence bounds on defect rates.
- **Proof:** Follows standard statistical concentration principles (Maurer & Pontil, 2009; Clopper & Pearson, 1934).
- **Evidence:** Tested in `test_uq_bounds.py` across varying sample sizes $N \in [2, 10000]$.

### PO034-08: AgentDojo-Compositional Paired Trace Benchmark
- **Statement:** 3-agent delegation pipeline produces paired traces $(T_{\mathrm{safe}}, T_{\mathrm{unsafe}})$ with All-Green local monitors ($L=1$) and divergent global outcomes ($E_g(T_{\mathrm{safe}})=1, E_g(T_{\mathrm{unsafe}})=0$).
- **Proof:** Mechanized in `CompositionalAssurance.AgentComposition` (`canonical_pair_defects`).
- **Evidence:** Reproducible execution in `AgentDojoPipeline` verified in `test_agent_dojo_ext.py`.

### PO034-09: Designated Audit Probe Separation at Budget k=1
- **Statement:** Adding designated extra observation probes achieves 100% trace separation at budget $k=1$, eliminating the blind spot.
- **Proof:** Mechanized in `CompositionalAssurance.AgentComposition` (`extra_probe_separates_pair`).
- **Evidence:** Tested in `test_audit_probes.py` and benchmarked in `test_comprehensive_e2e.py`.

### PO034-10: Dynamic Monitorability Assessment Protocol
- **Statement:** Dynamic classification of assumptions A1-A8 into runtime monitorable checks vs oracle dependencies.
- **Proof:** Operational protocol specified in §16 of the manuscript.
- **Evidence:** Tested in `test_uq_bounds.py` (`dynamic_monitorability_assessment`).
