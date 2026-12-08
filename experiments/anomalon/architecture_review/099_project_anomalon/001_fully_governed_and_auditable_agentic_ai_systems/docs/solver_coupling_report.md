# Empirical Benchmark Report: Coupling Exact Rational DDA Solvers into Proposal Toolchains

**Package:** `coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems`  
**Date:** 2026-09-21  
**Target Model:** `meta-llama/llama-3.2-3b-instruct` (via OpenRouter live API)  
**Evaluated Systems:** Baseline Unassisted LLM vs. Exact Rational DDA Solver Toolchain (`ExactRepairSolver`, `ResidualProjector`)  
**AuthorityEffect:** None.

---

## 1. Experimental Design & Objectives

To evaluate whether coupling an exact rational DDA solver into an agent's toolchain improves proposal admission rates on multi-step complex repair graphs, a comparative benchmark was executed across four non-trivial graph topologies:

1. **Graph 1 (4-node Path Tree $G_1$):** Linear path $v_0 \to v_1 \to v_2 \to v_3$ carrying fractional edge tensions $\Delta = [3/2, -1/2, 2]$.
2. **Graph 2 (5-node Star Tree $G_2$):** Hub vertex $v_0$ with 4 radiating leaf vertices carrying fractional edge tensions $[5/3, -2/3, 4, -1]$.
3. **Graph 3 (4-node Directed Cycle $G_3$):** Cycle $c_0 \to c_1 \to c_2 \to c_3 \to c_0$ carrying harmonic residual circulation (total circulation $= 8$, curl $\neq 0$). Requires Operation $R$.
4. **Graph 4 (6-node Hybrid Cycle+Tree $G_4$):** 3-node cycle with 3 attached tree branches carrying simultaneous circulation and branch tension.

### Evaluated Regimes
- **Regime A (Baseline Raw LLM):** The model is directly prompted to solve the 1-cochain equation $\delta^0 \phi = \text{defect}$ and formulate a valid `CandidateProposal` with Prime 000 declaration packet and dual witness certificate.
- **Regime B (Live LLM with Solver in Context):** The deterministic DDA solver runs first, computes exact rational potential/residual and SHA-256 witness ID, and passes this verified receipt to the LLM to format the candidate proposal envelope.
- **Regime C (Offline fixture):** A deterministic fixture constructs typed proposal envelopes without a model call. Its four admissions are fixture results; the recorded live JSON covers Regime B.

---

## 2. Comparative Benchmark Metrics

| Metric | Regime A: Baseline Raw LLM | Regime B: LLM Re-Serialization | Regime C: Offline Fixture |
| :--- | :---: | :---: | :---: |
| **Total Complex Graphs** | 4 | 4 | 4 |
| **Admitted Proposals** | 0 | 0 | **4** |
| **Refused Proposals** | 4 | 4 | 0 |
| **Admission Rate (%)** | **0.0%** | **0.0%** | **100.0%** |
| **Primary Refusal Causes** | `REFUSED_UNVERIFIED_WITNESS`, `REFUSED_UNGROUNDED_LOCUS` | `REFUSED_MALFORMED_JSON`, `REFUSED_UNGROUNDED_LOCUS` | None (All pass Stage 1–4) |
| **Mean Solver Computation Time** | N/A | $119.05\,\mu\text{s}$ | N/A (fixture) |
| **Mean Perimeter Verification Time** | N/A | $91.38\,\mu\text{s}$ | N/A (fixture) |
| **Mean Network Latency** | $3414.18\,\text{ms}$ | $1666.80\,\text{ms}$ | N/A (offline fixture) |
| **Tape Cryptographic Validity** | Valid | Valid | Fixture valid (4 entries) |

---

## 3. Turn-by-Turn Trace across Benchmark Topologies

| Graph Topology | Operation | Baseline Verdict | Solver-Coupled LLM Verdict | Offline Fixture Verdict | Solver Witness Fingerprint |
| :--- | :---: | :--- | :--- | :---: | :--- |
| **$G_1$ (4-Node Path)** | $E$ | `REFUSED_UNGROUNDED_LOCUS` | `REFUSED_MALFORMED_JSON` | `COMMITTED_TO_TAPE` | `WITNESS_EXACT_RAT_25F7093DA3AD` |
| **$G_2$ (5-Node Star)** | $E$ | `REFUSED_MALFORMED_JSON` | `REFUSED_UNGROUNDED_LOCUS` | `COMMITTED_TO_TAPE` | `WITNESS_EXACT_RAT_B8F8585BBA6F` |
| **$G_3$ (4-Node Cycle)** | $R$ | `REFUSED_MALFORMED_JSON` | `REFUSED_MALFORMED_JSON` | `COMMITTED_TO_TAPE` | `WITNESS_RESIDUAL_COB_D2D5925F4C91` |
| **$G_4$ (6-Node Hybrid)** | $R \circ E$ | `REFUSED_UNGROUNDED_LOCUS` | `REFUSED_MALFORMED_JSON` | `COMMITTED_TO_TAPE` | `WITNESS_RESIDUAL_COB_C985A1B000F1 (R o E not implemented; residual projection only)` |

---

## 4. Key Scientific Insights

1. **Unassisted LLM Inadequacy for Discrete Cochain Equations:**
   - In this four-graph run, every baseline proposal was refused: the recorded causes were ungrounded locus or malformed JSON. This does not establish what other models or prompts can solve.
2. **Prompt-in-the-Middle Fragility:**
   - In this four-graph run, the recorded solver-context proposals were all refused as malformed JSON or ungrounded locus; the recorded verdicts alone do not establish the precise formatting errors.
3. **Rigid Epistemic Toolchain Architecture:**
   - In the offline fixture, binding solver receipts directly into proposal envelopes admitted the four fixture proposals. This does not establish a necessary architecture or live admission rate.
4. **Computational Efficiency:**
   - The recorded mean solver time was **$119.05\,\mu\text{s}$**. This bounded run does not establish a general speed ratio or zero-defect guarantee.

---

## 5. Claim Hygiene Assessment

In accordance with the repository claim hygiene rules:

1. **What it supports:**
   - Records solver timings for these four small graphs; the G4 trace covers residual projection only.
   - Demonstrates that the fail-closed perimeter successfully catches unassisted LLM hallucinations, invalid witness guesses, and malformed JSON re-serializations across all tested graphs.
   - The offline deterministic fixture admitted four proposals; the recorded live baseline and solver-context proposals were all refused.
2. **What it does not support:**
   - Does not demonstrate scalability of the exact rational BFS solver to graphs with millions of vertices or non-sparse hypergraphs.
   - Does not establish that larger LLMs (e.g. 70B+ parameters) cannot serialize JSON envelopes; only characterizes the behavior of lightweight edge models (`llama-3.2-3b`).
3. **The narrowest defensible claim:**
   - For these four graphs, the offline deterministic fixture admitted four proposals, while the recorded live baseline and solver-context proposals were refused. This comparison does not establish live deterministic-path performance.
4. **The next test needed:**
   - Extending the benchmark to larger random planar graphs ($N = 20, 50, 100$) and multi-cycle complexes requiring cycle basis decomposition.
