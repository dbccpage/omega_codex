---
documentation_contract: symbol-game-documentation/v1
title: "Cognitive Operations Level 00: 4E Cognitive Grounding"
kind: grammar-reference
level: 0
status: active
maturity: production
claim_status: verified
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/four_e_cognition.py
  - omega_engine_cognitive_operations/domain/value_objects.py
last_verified: 2026-10-01
---

# Cognitive Operations Level 00: 4E Cognitive Grounding

**AuthorityEffect:** None.  
**Level:** Level 00 (Foundational Cognitive Grounding)  
**Primary Carrier:** `FourEDimension` (`EMBODIED`, `EMBEDDED`, `ENACTED`, `EXTENDED`)  
**Source Module:** [`omega_engine_cognitive_operations/domain/four_e_cognition.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_cognitive_operations/domain/four_e_cognition.py)

---

## 1. Schematic & Conceptual Architecture

```text
┌──────────────────────────────────────────────────────────────────────────────────┐
│                               4E Cognitive System                                │
├───────────────────┬───────────────────┬───────────────────┬──────────────────────┤
│ 1. Embodied       │ 2. Embedded       │ 3. Enacted        │ 4. Extended          │
│ Token budgets,    │ Worktrees, git    │ Tool calls,       │ Append-only ledgers, │
│ process memory,   │ repositories,     │ edits, compiler   │ verification receipts│
│ and compute limits│ directory graphs  │ feedback loops    │ and external bus     │
└───────────────────┴───────────────────┴───────────────────┴──────────────────────┘
```

Level 00 establishes that autonomous agent cognition is not an unconstrained, disembodied oracle. In the Omega Engine, cognition is modeled across four interacting dimensions:
1. **Embodied**: Bound to physical compute, process memory limits, and prompt token budget fences.
2. **Embedded**: Situated within concrete worktrees, directory hierarchies, and git state graphs.
3. **Enactive**: Developed through dynamic, ongoing tool calls and compiler interactions.
4. **Extended**: Offloaded onto external persistent ledgers, verification hashes, and shared artifacts.

---

## 2. Mathematical Formalism & Invariants

Let $\mathcal{A}$ be an autonomous agent system. The cognitive state $S_t$ at step $t$ is modeled as a 4-tuple:
$$S_t = \langle E_{\text{body}}, E_{\text{bed}}, E_{\text{act}}, E_{\text{ext}} \rangle$$

where:
- $E_{\text{body}} \in \mathbb{R}^k$ represents resource consumption (token counter, memory footprint).
- $E_{\text{bed}} \in \mathcal{G}$ represents the worktree graph and file hash topology.
- $E_{\text{act}} \in \mathcal{T}^*$ represents the trace of executed tool actions and compiler responses.
- $E_{\text{ext}} \in \mathcal{M}$ represents externalized receipts and ledger commitments.

### Structural Invariant
An agent's cognitive assertions are invalid if they contradict the physical state of their environment:
$$\boxed{\text{Assertion Validity} \implies \text{Consistency}(S_t, \text{Worktree Environment})}$$

---

## 3. Implementation Reference

Under `domain/four_e_cognition.py`:
```python
class FourEDimension(str, Enum):
    EMBODIED = "embodied"
    EMBEDDED = "embedded"
    ENACTED = "enacted"
    EXTENDED = "extended"
```

---

## 4. Scope & Claim Boundary

| CAN Show in this Level | CANNOT Show in this Level |
| :--- | :--- |
| Scoped categorization of agent execution factors into 4E dimensions. | Universal claims regarding biological consciousness or general intelligence. |
| Verification that tool loops and token limits constrain agent output. | Equating software environment embedding with human social embodiment. |
