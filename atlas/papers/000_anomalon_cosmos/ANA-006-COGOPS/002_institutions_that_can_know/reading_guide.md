Moved from the GitHub wiki (`dbccpage/cognitive_warfare.wiki`, commit `f563faaed2d54ba907d01801aa4dd74bbfa673ff`, 2026-11-05) into this archive on 2026-11-15. This page is a reading guide. The monograph in the package directory is the manuscript. LGGR monitor names and theorem numbers are carried from that wiki page and are not rechecked by this move.

# RSI Paper 002: Institutions That Can Know

**AuthorityEffect:** `None` | **Author:** Jeremy H. Carroll | **Version:** 0.1.0 | **Date:** 2026-10-23

- **Package Directory:** [this package](README.md)
- **Manuscript:** [`institutions_that_can_know_monograph.md`](institutions_that_can_know_monograph.md)
- **Claim Ledger:** [`institutions_that_can_know_claim_ledger.md`](institutions_that_can_know_claim_ledger.md)
- **Formalization Map:** [`docs/lean_claim_map.md`](docs/lean_claim_map.md)
- **Streaming Runtime Bridge:** [`StreamingSideInformationCapacityMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), [`StreamingDisagreementPreservingCouncilMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), and Lean 4 Theorems 53 & 72 (`LggrVIII.side_information_channel_capacity_and_fiber_error_floor`, `LggrVIII.disagreement_preserving_side_channel_council_vs_collapsing_consensus`)

---

## 1. What This Paper Means Mathematically

Paper 002 ("Preserving Difference, Coordinating Action, and the Risks of Epistemic Collapse") extends the embedded-knowledge framework from a single agent to **institutions and multi-agent collectives** that must aggregate reports from diverse participants without erasing critical edge cases:

1. **Question-Preserving Institutional Records (`IK-01`–`IK-03`):**
   - An institutional record map $p : X \to A$ is **question-preserving** with respect to a policy query $q : X \to Y$ if $q$ is constant on every institutional record fiber $p^{-1}(a)$.
   - A shared institutional record format does **not** require participants to adopt a single homogeneous internal ontology; it only requires the boundary record to preserve the distinctions needed by $q$.

2. **Finite Side-Information Channel Capacity Floor (`IK-04`, `IK-05`):**
   - Suppose an institutional summary $a \in A$ collapses $K = \lvert q(X_a) \rvert$ distinct query outcomes into a single colliding fiber $X_a = p^{-1}(a)$.
   - If the institution attaches an auxiliary side-information channel $s : X_a \to \lbrace 0, \dots, S-1 \rbrace$ of alphabet capacity $S = 2^b$ (a $b\text{-bit}$ dissenting note or metadata tag), any deterministic institutional decoder $D(a, s(x))$ can produce at most $S$ distinct decisions on $X_a$.
   - By the pigeonhole principle, whenever $S < K$, every deterministic decoder incurs at least
     $\displaystyle \mathcal E_{\min}(K, S) = K - S$
     distinct-outcome errors across the fiber (checked for $K=4, S=2 \implies \text{errors} \ge 2$ in `LggrVIII.side_information_channel_capacity_and_fiber_error_floor`).

3. **Witnessed Disagreement vs. Premature Consensus Collapse (`IK-06`–`IK-08`):**
   - When specialist evaluators inspect different projections of a state $x$, forcing an uncertified consensus (such as a single Boolean pass bit or majority vote) erases the cross-evaluator discrepancy that witnesses an underlying boundary collision.
   - Retaining **witnessed disagreement** (recording the colliding witness pair or dissenting role evaluations alongside the shared record) prevents epistemic collapse.

---

## 2. How Paper 002 Is Relevant for Agentic AI

Paper 002 is a direct blueprint for **multi-agent orchestration, Mixture-of-Agents councils, and hierarchical supervisor-worker pipelines**:

### A. Why "Forced Consensus" and Single-Bit Rubrics Break Multi-Agent Councils
In many multi-agent frameworks, a Debate or Council step forces $n$ specialist agents (e.g., Security Auditor, Performance Reviewer, Spec Checker) to converge on a single "Approve / Reject" bit or a compressed summary before handing off to an orchestrator.
- Paper 002 shows that when a task has $K$ distinct failure modes that require different downstream remediations, compressing the council's output into a 1-bit pass/fail flag ($S = 2 < K$) forces at least $K - 2$ failure modes to be misrouted (`SIDE_INFORMATION_CAPACITY_DEFICIT_LGGR`).
- **Actionable design rule for agentic swarms:** Multi-agent orchestrators should preserve **structured disagreement receipts** (with side-channel capacity $S \ge K$) rather than instructing prompts to "reach a consensus summary."

### B. Separating Shared Wire Protocols from Internal Agent Specialization
Paper 002 shows that a multi-agent swarm does not need every subagent to share the same prompt persona or internal chain-of-thought format. As long as the inter-agent handoff contract is **question-preserving** on the downstream decision query $q$, heterogeneous specialist agents can coordinate action safely.

### C. Runtime Auditing with `StreamingSideInformationCapacityMonitor`
Using [`StreamingSideInformationCapacityMonitor`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/lggr/streaming.py), an orchestrator can monitor live handoff fibers $X_a$ and immediately trigger an alert when the number of distinct downstream actions $K = \lvert q(X_a) \rvert$ exceeds the schema's side-tag capacity $S$.

```python
from lggr import StreamingSideInformationCapacityMonitor

mon = StreamingSideInformationCapacityMonitor(scope_id="council-handoff-audit")
receipt = mon.record_fiber_channel(
    "security_escalation_fiber",
    [
        {"state_id": "case_1", "query_value": "rollback_db", "side_symbol": 0},
        {"state_id": "case_2", "query_value": "rotate_keys", "side_symbol": 0},
        {"state_id": "case_3", "query_value": "isolate_vpc", "side_symbol": 1},
        {"state_id": "case_4", "query_value": "patch_binary", "side_symbol": 1},
    ],
    channel_capacity_s=2,  # 1-bit escalation flag cannot separate 4 distinct remediations
    error_budget=0,
)
# receipt["fiber_status"] == "SIDE_INFORMATION_CAPACITY_DEFICIT_LGGR"
# receipt["capacity_error_floor_k_minus_s"] == 2
```

---

## 3. Local Verification Commands

Run these from this package directory.

```console
python tools/run_checks.py
python verify_deposit.py --test
python verify_deposit.py --lean
```

---

[Paper 001 reading guide](../001_contextual_prediction_and_self_certification/reading_guide.md) | [RSI and Bell reading overview](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/rsi_and_bell_reading.md) | [Paper 003 reading guide](../003_bell_positive_extensions_and_projection_residuals/reading_guide.md)
