Moved from the GitHub wiki (`dbccpage/cognitive_warfare.wiki`, commit `f563faaed2d54ba907d01801aa4dd74bbfa673ff`, 2026-11-05) into this archive on 2026-11-15. This page is a reading guide. The monograph in the package directory is the manuscript. LGGR monitor names and theorem numbers are carried from that wiki page and are not rechecked by this move.

# RSI Paper 001: Contextual Prediction and Self-Certification

**AuthorityEffect:** `None` | **Author:** Jeremy H. Carroll | **Version:** 1.8.3 | **Date:** 2026-10-23

- **Package Directory:** [this package](README.md)
- **Manuscript:** [`contextual_prediction_monograph.md`](contextual_prediction_monograph.md)
- **Key Python Kernels:** [`code/contextuality_lp.py`](code/contextuality_lp.py), [`code/finite_limits.py`](code/finite_limits.py), [`code/uncertain_observation_example.py`](code/uncertain_observation_example.py)
- **Key Lean 4 Modules:** `lean4/ContextualDuality.lean`, `lean4/RationalCertificates.lean`, `lean4/Simplex.lean`, `lean4/CertifiedOutcomes.lean`, `lean4/ErrorBudget.lean`, `lean4/MindContracts.lean`
- **Streaming Runtime Bridge:** [`StreamingContextualSheafMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), [`StreamingMultiTurnPairwiseTranscriptMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py) (Lean 4 Theorem 71 `LggrVIII.multi_turn_pairwise_transcript_contextuality_and_reconciliation`), and [`StreamingPositiveExtensionMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py)

---

## 1. What This Paper Means Mathematically

Paper 001 investigates **when a collection of local context-dependent predictions can (or cannot) be unified into a single global latent-variable explanation**, and how to self-certify that boundary using exact rational linear programming:

1. **Contextual Prediction and LP Duality (`ContextualDuality.lean`, `code/contextuality_lp.py`):**
   - Given a family of measurement/observation contexts $\mathcal{M} = \lbrace C_1, \dots, C_m \rbrace$ and empirical marginal distributions $e_C$ on each context, the paper formulates the existence of a non-negative global joint distribution $p \ge 0$ marginalizing to $e_C$ as a primal linear program $A p = b, p \ge 0$.
   - Using an exact rational two-phase simplex solver (implemented in both Python and executable Lean 4 `Simplex.lean` / `CertifiedOutcomes.lean`), the package emits independently checkable **Farkas infeasibility certificates** whenever local marginals are pairwise compatible yet admit no global non-negative joint model (such as a positive defect of $1/25{,}000{,}000$ in `RationalCertificates.lean`).

2. **Scalar Minimax Recovery and Memory-State Capacity (`MindContracts.lean`):**
   - On any observation fiber $F(y)$ where target values span $[a, b]$ with width $W_f(y) = b - a$, the optimal deterministic predictor is the midpoint $m = (a+b)/2$, which incurs worst-case error $\frac{1}{2}(b - a)$.
   - When an agent compresses a rich environment into $M$ discrete memory states, total-variation loss transfer and regret bounds quantify the minimum achievable prediction gap across the compressed partition.

3. **Finite-Budget Observation Planning and Radius-Adjusted Uncertainty (`ErrorBudget.lean`):**
   - Under noisy or finite-sample empirical tables (`evaluate_observed`), the verifier computes a conditional radius-adjusted certification bound rather than conflating sampling noise with true structural contextuality.

---

## 2. How Paper 001 Is Relevant for Agentic AI

Paper 001 provides the mathematical foundation for **self-certifying AI agents** that operate across multiple overlapping prompt contexts, tools, or user personas:

### A. Detecting Inconsistent World Models Across Prompt Contexts
An LLM agent or multi-agent system often answers queries in separate context windows:
- In Context $C_{AB}$ (comparing Module A and Module B), the agent asserts $A \text{ is compatible with } B$.
- In Context $C_{BC}$ (comparing Module B and Module C), the agent asserts $B \text{ is compatible with } C$.
- In Context $C_{CA}$ (comparing Module C and Module A), the agent asserts an incompatible constraint (a Specker/XOR cycle).
Each pairwise context looks locally coherent and non-signalling ($L = 1$), yet no global assignment of module states can satisfy all three simultaneously ($E_g = 0, \Delta_E = -1$). `StreamingContextualSheafMonitor` and `contextuality_lp.py` detect this exact obstruction and emit a dual Farkas witness pinpointing the conflicting contexts.

### B. Self-Certification via Independent Certificate Replay (Solver $\ne$ Checker)
A central engineering lesson of Paper 001 for agentic AI is **separation of search from verification**:
- An agent (or heuristic optimizer) may use complex search, LLMs, or budgeted simplex pivots to propose a plan or dual witness.
- The runtime gate (`verify_infeasible`, `verify_unbounded`, `MindContracts.lean`) never trusts the search process; it checks the returned rational primal/dual witness directly against the original constraints in $O(\text{nnz})$ arithmetic operations, returning `inconclusive` when pivot budgets expire.

### C. Memory-Capacity Planning and Regret Budgeting
When designing an agent's state summary or KV-cache eviction policy (`MindContracts.lean`), Paper 001 shows how to compute the exact score-gap and regret ceiling induced by merging distinct environment histories into a finite memory alphabet.

---

## 3. Local Verification Commands

Run these from this package directory.

```console
python -m pytest code/tests -q
python tools/generate_lp_certificates.py --check
python tools/replay_simplex_implementation.py --replay
python tools/replay_mind_expansion.py
```

---

[Paper 000 reading guide](../000_relational_reasoning_and_rsi_impossibility/reading_guide.md) | [RSI and Bell reading overview](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/rsi_and_bell_reading.md) | [Paper 002 reading guide](../002_institutions_that_can_know/reading_guide.md)
