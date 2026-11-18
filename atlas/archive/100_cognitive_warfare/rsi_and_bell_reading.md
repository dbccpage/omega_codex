Moved from the GitHub wiki (`dbccpage/cognitive_warfare.wiki`, commit `f563faaed2d54ba907d01801aa4dd74bbfa673ff`, 2026-11-05; itself moved from the LGGR wiki) into this archive on 2026-11-15. LGGR monitor names and theorem numbers are carried from that page and are not rechecked by this move.

# RSI and Bell Series Overview

**AuthorityEffect:** `None` | **License:** CC BY 4.0 (Documentation) / PolyForm Noncommercial 1.0.0 & Apache 2.0

> The published cognitive warfare wiki credited the [LGGR wiki](https://github.com/dbccpage/local_green_global_red_lggr/wiki) as the source of these notes on 5 November 2026. This copy comes from the [last populated cognitive warfare wiki snapshot](170_documents/README.md). The runtime monitors and Lean theorems named below (`lggr/streaming.py`, `LggrVII`, `LggrVIII`) are in the [LGGR repository](https://github.com/dbccpage/local_green_global_red_lggr).

The archive houses the four foundational monographs on **Embedded Knowledge, Contextual Prediction, Institutional Coordination, and Positive-Extension Projection Residuals**:

1. **[Paper 000: Relational Reasoning, Memory, and Embedded Knowledge](010_relational_reasoning_and_rsi_impossibility/reading_guide.md)** ([`010_relational_reasoning_and_rsi_impossibility`](010_relational_reasoning_and_rsi_impossibility/README.md))
2. **[Paper 001: Contextual Prediction and Self-Certification](020_contextual_prediction_and_self_certification/reading_guide.md)** ([`020_contextual_prediction_and_self_certification`](020_contextual_prediction_and_self_certification/README.md))
3. **[Paper 002: Institutions That Can Know](030_institutions_that_can_know/reading_guide.md)** ([`030_institutions_that_can_know`](030_institutions_that_can_know/README.md))
4. **[Paper 003: Bell's Theorem as a Positive-Extension Obstruction](040_bell_positive_extensions_and_projection_residuals/reading_guide.md)** ([`040_bell_positive_extensions_and_projection_residuals`](040_bell_positive_extensions_and_projection_residuals/README.md))

---

## 1. Foundational Working Rule: Embedded Subsystems

Across all four papers, the central architectural premise is:

> **The world is what it is. There is no outside or observer from nowhere.** Agents, instruments, memories, and evaluators are subsystems embedded within the world.

Because an agentic AI system never accesses a "God's-eye view" of the underlying state space $X$, every decision, self-evaluation, memory recall, or multi-agent handoff operates through a **finite observation or report map** $p : X \to A$ while attempting to answer or preserve a **target query** $q : X \to Y$.

```mermaid
flowchart LR
    subgraph World["Embedded State Space X"]
        X1["State x_1"]
        X2["State x_2"]
    end
    X1 -->|"Report Map p(x)"| A["Finite Observation / Memory Record a in A"]
    X2 -->|"Report Map p(x)"| A
    A -->|"Agent Decoder D(a)"| Y["Predicted Action / Verdict"]
    X1 -->|"Target Query q(x_1)"| Q1["Ground Truth y_1"]
    X2 -->|"Target Query q(x_2)"| Q2["Ground Truth y_2"]
    Q1 -. "Fiber Collision if y_1 != y_2" .- Q2
```

---

## 2. How the Four RSI and Bell Papers Connect to Agentic AI and LGGR

| Paper | Package | Core Mathematical Mechanism | Direct Relevance to Agentic AI | Runtime Monitor & Lean 4 Bridge |
|---|---|---|---|---|
| **[Paper 000](010_relational_reasoning_and_rsi_impossibility/reading_guide.md)** | [`010_relational_reasoning_and_rsi_impossibility`](010_relational_reasoning_and_rsi_impossibility/README.md) | Record-relative knowledge, exact recovery through fibers, future-preserving memory updates, checked append/recall, and evidence-preserving recursion ceilings. | Explains why an ungrounded self-reflection loop cannot lower its worst-case error floor without acquiring new fiber-splitting evidence, and how persistent agent memory (`SQLite` / state logs) preserves invariants across restarts. | `StreamingRSIFiberCeilingMonitor` (`lggr/streaming.py`), `LggrVIII.evidence_preserving_rsi_invariance_bound` (Thm 34) |
| **[Paper 001](020_contextual_prediction_and_self_certification/reading_guide.md)** | [`020_contextual_prediction_and_self_certification`](020_contextual_prediction_and_self_certification/README.md) | Exact rational two-phase simplex LP duality, contextual prediction tables, scalar minimax recovery $(\frac{1}{2}W_f(y))$, memory-state capacity, and total-variation loss transfer. | Quantifies when an agent's local prompt contexts cannot be glued into a single consistent world model (contextual obstruction) and bounds how much regret an agent incurs when compressing observations into finite memory states. | `StreamingPositiveExtensionMonitor`, `StreamingContextualSheafMonitor`, `LggrVII.observer_fiber_two_point_minimax`, `LggrVIII.pairwise_compatible_three_cycle_contextual_obstruction` (Thm 46) |
| **[Paper 002](030_institutions_that_can_know/reading_guide.md)** | [`030_institutions_that_can_know`](030_institutions_that_can_know/README.md) | Question-preserving institutional records, side-information channel capacity floor ($K - S$), witnessed disagreement, and multi-role institutional coordination. | Models multi-agent councils and organizational handoffs: shows that compressing complex worker findings into a narrow schema or $b\text{-bit}$ side tag ($S = 2^b < K$) forces at least $K - S$ downstream classification errors unless witnessed disagreement is preserved. | `StreamingSideInformationCapacityMonitor`, `StreamingDisagreementPreservingCouncilMonitor`, `StreamingThresholdGovernanceMonitor`, `StreamingCoalitionalAttributionMonitor`, `LggrVIII.side_information_channel_capacity_and_fiber_error_floor` (Thm 53), `LggrVIII.disagreement_preserving_side_channel_council_vs_collapsing_consensus` (Thm 72) |
| **[Paper 003](040_bell_positive_extensions_and_projection_residuals/reading_guide.md)** | [`040_bell_positive_extensions_and_projection_residuals`](040_bell_positive_extensions_and_projection_residuals/README.md) | Positive-extension obstructions, contextual fraction $CF(p)$ vs. signed negative mass $N_{\min}(p)$, $CF \le (m-1)N_{\min}$, complete quantum tables with $CF/N_{\min} \ge 3k-4+3/(k+1)$, and Mermin-Peres parity grids. | Separates four distinct obstruction questions that agent architectures often conflate: (1) missing state features (report-fiber ambiguity), (2) cyclic handoff drift (1-cochain coboundary), (3) non-contextual marginal incompatibility (Bell/sheaf obstruction), and (4) norm-dependent repair costs. | `StreamingBellPolytopeMonitor`, `StreamingMerminPeresParityMonitor`, `LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`, `LggrVIII.mermin_peres_magic_square_parity_obstruction` (Thm 52) |

---

[Archive index](README.md) | [Paper 000 reading guide](010_relational_reasoning_and_rsi_impossibility/reading_guide.md)
