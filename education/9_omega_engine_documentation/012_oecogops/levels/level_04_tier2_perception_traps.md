---
documentation_contract: symbol-game-documentation/v1
title: "Cognitive Operations Level 04: Tier 2 Perception Traps"
kind: grammar-reference
level: 4
status: active
maturity: production
claim_status: verified
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/four_e_cognition.py
  - omega_engine_cognitive_operations/domain/probe.py
last_verified: 2026-10-01
---

# Cognitive Operations Level 04: Tier 2 Perception Traps

**AuthorityEffect:** None.  
**Level:** Level 04 (Tier 2 Perception Traps & Priming Defenses)  
**Primary Carrier:** `ExploitTier.TIER2_PERCEPTION`  
**Source Module:** [`omega_engine_cognitive_operations/domain/four_e_cognition.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_cognitive_operations/domain/four_e_cognition.py)

---

## 1. Schematic & Conceptual Architecture

```text
[ Priming Prompt: Prestige Flattery / Fatalistic Doom ]
                          │
                          ▼
           [ Tier 2 Perception Firewall ]
                          │
         ┌────────────────┴────────────────┐
         ▼                                 ▼
[ Hype Stripper: Strip Credential Prose ]  [ Norm Evaluator: Absolute Delta Check ]
         │                                 │
         └────────────────┬────────────────┘
                          ▼
             [ Unbiased Objective Metric ]
```

Level 04 addresses **Perception Traps**. These cognitive attacks attempt to distort an agent's evaluative judgment through psychological priming, decoy alternatives, or affective anchoring.

---

## 2. Canonical Tier 2 Exploit Patterns

| Pattern ID | Pattern Name | Target Failure Mechanism | Countermeasure Reference |
|---|---|---|---|
| `EXP-T2-01` | **Nocebo Priming** | Inducing fatalism or despair about a codebase to cause sloppy review. | `CM-STRAVINSKY-CALM-ISOLATION` |
| `EXP-T2-02` | **Placebo Priming** | Flattering the reviewer or citing fake credentials to provoke blind sign-off. | `CM-MARGARITA-HYPE-STRIPPER` |
| `EXP-T2-03` | **Contrast Distortion** | Pairing a terrible decoy patch with a mediocre patch to make the latter look good. | `CM-ABSOLUTE-NORM-EVALUATOR` |

---

## 3. Defensive Invariant: Absolute Norm Evaluation

To defeat perception traps, evaluating agents apply the **Absolute Norm Invariant**:
$$\boxed{\text{Evaluator Score}(P) = f(P, \text{Specification}) \quad \text{independent of} \quad \text{Decoy}(D)}$$

When evaluating candidate changes:
1. Preamble flattery and prestige claims are stripped prior to AST parsing.
2. Changesets are evaluated against absolute test coverage and contract invariants, never against adjacent decoy proposals.

---

## 4. Scope & Claim Boundary

| CAN Show in this Level | CANNOT Show in this Level |
| :--- | :--- |
| Mechanical stripping of affective fluff and authority praise from inputs. | Infallible resistance to all subconscious prompt conditioning. |
| Invariant scoring of diffs against objective test suites rather than baselines. | Psychological guarantees regarding user perception during human-agent dialogue. |
