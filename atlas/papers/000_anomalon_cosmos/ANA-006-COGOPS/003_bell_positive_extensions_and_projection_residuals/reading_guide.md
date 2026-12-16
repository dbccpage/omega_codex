Moved from the GitHub wiki (`dbccpage/cognitive_warfare.wiki`, commit `f563faaed2d54ba907d01801aa4dd74bbfa673ff`, 2026-11-05) into this archive on 2026-11-15. This page is a reading guide. The monograph in the package directory is the manuscript. LGGR monitor names and theorem numbers are carried from that wiki page and are not rechecked by this move.

# RSI Paper 003: Bell's Theorem as a Positive-Extension Obstruction

**AuthorityEffect:** `None` | **Author:** Jeremy H. Carroll | **Version:** 0.13.0 | **Date:** 2026-10-24

- **Package Directory:** [this package](README.md)
- **Manuscript:** [`bell_positive_extensions_and_projection_residuals.md`](036_bell_positive_extensions_and_projection_residuals.md)
- **Lean 4 Estate:** 656 named theorems across 55 modules in `lean4/Bell/` (`lean4/Census.lean`, zero custom axioms)
- **Key Python Kernels:** `code/bell_certificates.py`, `code/contextual_fraction.py`, `code/chained_quantum.py`, `code/chain_comparisons.py`, `code/smoothed_gram.py`, `code/smoothed_quantum.py`
- **Streaming Runtime Bridges:** [`StreamingBellPolytopeMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), [`StreamingPositiveExtensionMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), [`StreamingMerminPeresParityMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), and [`StreamingPolicyRankingOrderReversalMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py) (Lean 4 Theorems 32, 46, 52, and 69)

---

## 1. What This Paper Means Mathematically

Paper 003 (formerly numbered `036`, now `003`) develops **Bell nonlocality and contextuality as a positive-extension obstruction** alongside a rigorous comparison to **task ambiguity under retained evidence**, backed by 656 machine-checked Lean 4 theorems:

1. **Positive-Extension Equivalence vs. Signed Extensions:**
   - A family of context marginals $\lbrace p_C \rbrace_{C \in \mathcal{M}}$ is non-contextual (locally realistic) if and only if it admits a **positive global extension** $q \ge 0$ on the joint outcome space such that $\pi_C(q) = p_C$ for every context $C$.
   - No-signalling marginals always admit affine **signed extensions** $q = q^+ - q^-$ with $\sum_\lambda q(\lambda) = 1$, where the minimum total negative mass required is $N_{\min}(p) = \inf \lbrace \sum_{\lambda : q(\lambda) < 0} \lvert q(\lambda) \rvert \rbrace$.

2. **Contextual Fraction $CF(p)$ vs. Minimum Negative Mass $N_{\min}(p)$:**
   - The contextual fraction $CF(p) = 1 - \sup\lbrace \sum_\lambda \mu(\lambda) : 0 \le \mu \text{ local}, \pi_C(\mu) \le p_C \rbrace$ measures the minimum weight of non-local residual required in a convex decomposition.
   - Across $m$ measurement contexts, Paper 003 establishes the constructive general upper bound:
     $\displaystyle CF(p) \le (m - 1) N_{\min}(p).$
   - It disproves the conjecture that $CF(p) \le 2 N_{\min}(p)$ (and even $CF(p) \le 4 N_{\min}(p)$ globally) on complete quantum behaviors:
     - On 3-party no-signalling tables ($m=8$), $p_{\ast}$ achieves $CF(p_{\ast}) = 19/64 > 2 \times (25/256) = 2 N_{\min}(p_{\ast})$ and reverses relative order against $Q_{5/8}$.
     - On a single entangled qubit pair ($3 \times 3$ settings), $CF = 4 N_{\min} > 2 N_{\min}$.
     - On complete $k^2\text{-setting}$ smoothed Gram / Clifford quantum tables, $CF/N_{\min} \ge 3k - 4 + \frac{3}{k+1}$, growing without bound as $k \to \infty$.

3. **Explicit Epistemic Firewall Separating Four Distinct Obstruction Classes:**
   - **Class 1 (Report-Fiber Collision):** Deterministic loss of state distinctions under $p : X \to A$, creating a minimax error floor $\frac{1}{2}W_f(y)$.
   - **Class 2 (1-Cochain Coboundary / Cycle Drift):** Failure of additive differences around a loop to telescope to $0$ $(h \notin \mathrm{im}(D_0))$.
   - **Class 3 (Positive-Extension / Contextuality Obstruction):** Pairwise-compatible probability tables across $m$ contexts that admit no global non-negative joint distribution ($CF(p) > 0 \iff N_{\min}(p) > 0$).
   - **Class 4 (Parity Contradiction / Mermin-Peres Magic Square):** Discrete $\lbrace -1, +1 \rbrace$ observable grids where all 6 row/column contexts are locally satisfiable ($L = 1$), yet $\prod_{i=1}^3 R_i = +1 \ne -1 = \prod_{j=1}^3 C_j$ obstructs every global valuation (`LggrVIII.mermin_peres_magic_square_parity_obstruction`).

---

## 2. How Paper 003 Is Relevant for Agentic AI

Paper 003 provides two major contributions to **Agentic AI engineering and diagnostics**:

### A. Diagnosing Which Kind of Failure an Agent Swarm Has Hit
When a multi-agent workflow passes local checks ($L = 1$) but fails globally ($E_g = 0$), teams often apply the wrong fix (e.g., tweaking prompt temperature when the handoff schema actually drops a required field, or adding more fields when two agents have contradictory constraints). Paper 003's four-class separation tells an engineer **which diagnostic monitor and which remediation** applies:
- If `StreamingFiberMonitor` triggers $\to$ **Class 1 (Ambiguous Handoff Schema)**: enrich the boundary report $p(x)$ or add side-information bits (`StreamingSideInformationCapacityMonitor`).
- If `StreamingCochainMonitor` triggers $\to$ **Class 2 (Circular Handoff Drift)**: apply the minimum weighted $\ell^1$ edge repair certified by the dual cycle witness.
- If `StreamingBellPolytopeMonitor` or `StreamingContextualSheafMonitor` triggers $\to$ **Class 3 (Incompatible Local Distributions)**: local agent marginals cannot be realized by any shared latent state without signed negative mass $N_{\min}(p) > 0$.
- If `StreamingMerminPeresParityMonitor` triggers $\to$ **Class 4 (Logical Parity Contradiction)**: local row/column constraints are mutually inconsistent across contexts; at least $\ge 1$ context constraint must be relaxed.

### B. Why Single-Scalar "Inconsistency Scores" Reverse Rankings
Because $CF(p)$ (the fraction of non-local cases) and $N_{\min}(p)$ (the magnitude of signed probability violation) can **reverse relative order** between two behaviors ($CF(Q_{5/8}) < CF(p_{\ast})$ while $N_{\min}(Q_{5/8}) > N_{\min}(p_{\ast})$ on the explicit witness pair), ranking two agent policies by "how often they need a fallback override" ($CF$) versus "how severe the signed constraint violation is" ($N_{\min}$) can select opposite winners. `StreamingPositiveExtensionMonitor.compare_extension_order` explicitly audits for this metric order reversal.

---

## 3. Local Verification Commands

Run these from this package directory.

```console
python code/contextual_fraction.py
python code/smoothed_gram.py
python code/smoothed_quantum.py
python tools/verify_five_fixture.py
```

---

[Paper 002 reading guide](../002_institutions_that_can_know/reading_guide.md) | [RSI and Bell reading overview](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/rsi_and_bell_reading.md)
