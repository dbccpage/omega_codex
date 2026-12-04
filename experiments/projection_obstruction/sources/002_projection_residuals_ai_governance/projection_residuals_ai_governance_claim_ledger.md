Claim Ledger — PO-002: Projection Residuals for Dashboard Blindness
===================================================================

**Paper Key:** `002_projection_obstruction/002_projection_residuals_ai_governance`  
**Paper Identity:** `PO-002` (`002_projection_residuals_ai_governance.md`, canonical version: `v1.0`)  
**Legacy Paper Identity:** `Paper 002` / `Paper 001G`  
**Authority:** None.

This ledger catalogs every claim in `PO-002` with its type, governing hypotheses, proof location, mechanization status, and open obligations.

---

1. Claim-by-Claim Matrix

---

| ID | Claim | Type | Hypotheses | Proof / support | Mechanization | Open obligation |
| --- | --- | --- | --- | --- | --- | --- |
| G-A1 | Factorization retraction $\Pi_{\mathrm{fact}}(p)=\bigotimes_v p_v$ is nonlinear retraction onto product distributions. | PROVEN, FINITE | Product distribution properties | Def 1.1 | Prose-proved | None |
| G-A2 | $r_e(p) = p_{uv} - p_u \otimes p_v$ is vector receipt on edge $e=(u,v)$. | PROVEN, FINITE | Marginal projection definition | Def 1.2 | Prose-proved | None |
| G-A3 | Vector ledger $\mathbf{r} = (r_e)_e$ preserves coordinate sign, edge identity, provenance. | STRUCTURAL / INTERPRETIVE | Comparison of vector vs scalar data | §1, §5 | None | None |
| G-A4 | $J_{w,g} = \sum_e w_e g_e(r_e)$ is not mathematically selected without policy input. | NON-CLAIM | Gauges, weights, thresholds declared inputs | §1 | None | None |
| G-A5 | Incident tally is global distribution norm, harm measure, or welfare metric. | NON-CLAIM | Refused by definition | Def 1.3, §2.1 | None | None |
| G-B1 | Theorem 2.1: $\|E_N\| \ge aN$, $\|A_N\| \ge \eta \|E_N\|$, $g_e(r_e) \ge \nu$, $w_e \ge w_{\min} > 0 \implies J_{w,g} \ge a \eta w_{\min} \nu N$. | PROVEN | All constants independent of $N$ | Theorem 2.1 | Prose-proved | None |
| G-B2 | Under G-B1, declared incident tally is $\Omega(N)$. | PROVEN, FAMILY-RELATIVE | Fixed positive constants | §2.1 | Prose-proved | None |
| G-B3 | Maximum degree & bounded weights $\implies J_{w,g}$ is $O(N)$ hence $\Theta(N)$. | PROVEN, CONDITIONAL | Degree bound $\Delta$ | §2.2 | Prose-proved | None |
| G-B4 | Positive residual density implies $\Omega(N)$ global total variation or social harm. | NON-CLAIM | No harm map supplied | §2.1 | None | None |
| G-B5 | Theorem survives zero policy weights on active protected edges. | REFUTED | $w_{\min} > 0$ load-bearing | §2.1 | Closed-Negative | None |
| G-C1 | Pair kernel $K_\varepsilon$ is valid local stochastic update for $\|\varepsilon\| \le 1$. | PROVEN, FINITE | Nonnegative branch probabilities | §3 | Prose-proved | None |
| G-C2 | Starting from independent fair bits, $K_\varepsilon$ leaves marginals fair. | PROVEN, EXACT FINITE | Lemma 3.1 | §3.1 | Prose-proved | None |
| G-C3 | Exact receipt is $\varepsilon(1,-1,-1,1)/4$, raw $\ell^1 = \|\varepsilon\|$, TV $= \|\varepsilon\|/2$. | PROVEN, EXACT FINITE | Lemma 3.1 | §3.2 | Prose-proved | None |
| G-C4 | On $N/2$ disjoint updated edges, $\Pi_{\mathrm{fact}}(p_N^\varepsilon) = p_N^0$ and $J_{\ell^1} = N\|\varepsilon\|/2$. | PROVEN, EXACT FINITE | Tensor product construction | §4 | Prose-proved | Repository fixture `expected_tallies.json` |
| G-C5 | At $\varepsilon = 1/2$, edge receipt is $(1,-1,-1,1)/8$, edge $\ell^1 = 1/2$, tally $N/4$. | PROVEN, IN-PAPER REPLAY | Exact rational calculation | §4.1 | In-paper python snippet | Repository fixture `replay.py` |
| G-D1 | Even-parity distribution on $000,011,101,110$ has uniform 1-node and pair marginals. | PROVEN COUNTEREXAMPLE | Exact enumeration | §6 | Prose-proved | None |
| G-D2 | Pair detector is not faithful on arbitrary finite joint distributions. | PROVEN COUNTEREXAMPLE | Proposition 6.1 | §6 | Prose-proved | None |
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
