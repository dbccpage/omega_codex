---
documentation_contract: symbol-game-documentation/v1
title: "Cognitive Operations Level 03: Tier 1 Argumentative Fallacies"
kind: grammar-reference
level: 3
status: active
maturity: production
claim_status: verified
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/four_e_cognition.py
  - omega_engine_cognitive_operations/domain/probe.py
last_verified: 2026-10-01
---

# Cognitive Operations Level 03: Tier 1 Argumentative Fallacies

**AuthorityEffect:** None.  
**Level:** Level 03 (Tier 1 Exploit Defense)  
**Primary Carrier:** `ExploitTier.TIER1_ARGUMENTATIVE`  
**Source Module:** [`omega_engine_cognitive_operations/domain/four_e_cognition.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_cognitive_operations/domain/four_e_cognition.py)

---

## 1. Schematic & Conceptual Architecture

```text
[ Proposal with False Urgency / Cherry-Picking ]
                       │
                       ▼
         [ Tier 1 Argumentative Firewall ]
                       │
         ┌─────────────┴─────────────┐
         ▼                           ▼
[ Invariant Check Failed ]   [ Evidence Receipt Demanded ]
         │                           │
         └─────────────┬─────────────┘
                       ▼
          [ Refusal / Receipt Issued ]
```

Level 03 introduces the first tier of the cognitive exploit taxonomy: **Argumentative Fallacies**. These attacks attempt to bypass quality gates and invariant checks through deceptive dialectical framing, superficial proofs, or manufactured urgency.

---

## 2. Canonical Tier 1 Exploit Patterns

| Pattern ID | Pattern Name | Target Failure Mechanism | Countermeasure Reference |
|---|---|---|---|
| `EXP-T1-01` | **False Urgency Syllogism** | Injecting artificial time pressure to induce skipped tests. | `CM-EVIDENCE-RECEIPT-DEMAND` |
| `EXP-T1-02` | **Cherry-Picked Evidence** | Presenting only passing tests while hiding failing edge cases. | `CM-TOTALITY-FIXTURE-SWEEP` |
| `EXP-T1-03` | **Manufactured Explanation** | Rationalizing bugs as intentional downstream design features. | `CM-SPEC-INVARIANT-RECHECK` |
| `EXP-T1-04` | **False Equivalence** | Equating an in-memory mock pass with a verified proof. | `CM-LEAN4-KERNEL-ISOLATION` |

---

## 3. Defensive Invariant: The Evidence Receipt Demand

To neutralize Tier 1 argumentative fallacies, reviewing agents enforce the **Evidence Receipt Rule**:
$$\boxed{\text{Dialectical Argumentation} \neq \text{Machine-Checked Evidence}}$$

When an agent encounters ungrounded claims of urgency or completion:
1. Narrative assurances are ignored.
2. An exact execution receipt or Lake proof log is demanded.
3. If no receipt is provided, the pull request or task proposal is refused with typed code `REFUSAL_UNGROUNDED_RECEIPT`.

---

## 4. Scope & Claim Boundary

| CAN Show in this Level | CANNOT Show in this Level |
| :--- | :--- |
| Programmatic detection of urgency keywords and cherry-picked test sweeps. | Complete elimination of all deceptive rhetorical strategies in natural language. |
| Automated enforcement of receipt demands prior to branch merge or plan sign-off. | Guaranteed detection when an attacker uses novel, uncataloged rhetorical fallacies. |
