---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 03: Symbol Game Carrier Firewall and Typed Packets"
kind: pedagogical-lesson
track: 1250_woland_swarm_runtime
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 03: Symbol Game Carrier Firewall and Typed Packets

**AuthorityEffect:** None.  
**Track:** Track 1250 (`1250_woland_swarm_runtime`)  
**Kernel Implementation:** [`omega_engine_woland/application/`](../../../../../../omega_engine_woland/application/)  

---

## 1. Pedagogical Objective

In this lesson, you will master the **Symbol Game Carrier Firewall**, typed packet envelopes (`WorkPacketV1`, `CandidateProposalV1`, `ChallengeV1`), and how carrier manifests prevent semantic drift across multi-agent exchanges.

---

## 2. Theoretical Architecture: Typed Carrier Envelopes

In unconstrained multi-agent architectures, agents communicate via free-form text. Over successive turns, this leads to semantic drift, hallucinated definitions, and loss of structured context.

OEWOLAND eliminates free-form drift using the **Symbol Game Carrier Firewall**:

```
[ Raw Agent Turn Output ]
            │
            ▼
 [ Symbol Game Packet Sink ]
 ┌──────────────────────────────────────────────┐
 │ - Validates schema (WorkPacketV1 / Proposal) │
 │ - Binds SHA-256 payload digest               │
 │ - Attaches exact carrier manifest            │
 │ - Filters unmonitored plain prose            │
 └──────────────────────────────────────────────┘
            │
            ▼
 [ Dispatched to Next Scene Seat ]
```

---

## 3. Core Packet Types

1. **`WorkPacketV1`:** Defines the input task specification, bounded constraints, and allowed tool capabilities.
2. **`CandidateProposalV1`:** Encapsulates the proposed solution, modified code paths, and self-reported claims.
3. **`ChallengeV1`:** Contains the adversarial counterexample or test vector attempting to falsify the proposal.
4. **`SwarmRunReceiptV1`:** Final cryptographic receipt recording all turns, verdicts, and verifier exits.

---

## 4. Check for Understanding

1. **Why does the carrier firewall reject free-form plain text?**  
   *Answer:* Free-form text allows agents to introduce ambiguous terms, drift from declared schemas, and evade formal contract verification.
2. **How is packet integrity preserved during agent dispatch?**  
   *Answer:* Every packet carries a SHA-256 digest of its payload bytes and an explicit schema contract version.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports schema validation and integrity verification of inter-agent messages.
2. **What it does not support:** Does not claim natural language understanding of narrative text within payload blocks.
3. **Narrowest defensible claim:** Typed Symbol Game packets enforce structured inputs and outputs across multi-agent turns.
4. **Next test needed:** Hosted estates in Lesson 04.
