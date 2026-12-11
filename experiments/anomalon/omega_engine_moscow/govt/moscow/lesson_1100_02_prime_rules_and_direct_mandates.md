---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 1100.02: Prime Directives and Direct Constitutional Mandates"
kind: pedagogical-lesson
track: 1100_government_councils_foundations
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 1100.02: Prime Directives and Direct Constitutional Mandates

**AuthorityEffect:** None.  
**Track:** 1100_government_councils_foundations  
**Canonical Governance Path:** [`omega_engine_governance/anomalon_councils/.canon/rules/prime_rules.yaml`](../../../../../../omega_engine_governance/anomalon_councils/.canon/rules/prime_rules.yaml)  

---

## 1. Pedagogical Objective

In this lesson, you will analyze the **10 Immutable Prime Directives** (`PRIME_00` to `PRIME_09`), their mathematical justification, and how constitutional fences enforce authority nullity across autonomous agents.

---

## 2. The 10 Immutable Prime Directives

The bedrock constitution of Omega Engine is formalized in `prime_rules.yaml`:

| Directive | Identifier | Core Invariant | Fail-Closed Mechanism |
|---|---|---|---|
| **PRIME_00** | Sovereign Supremacy | Human developer maintains absolute supremacy | Unconditional human veto |
| **PRIME_01** | Authority Nullity | Autonomous agents possess zero authority (`AuthorityEffect: None`) | Mandatory typed refusals |
| **PRIME_02** | Inward Dependency Rule | Clean Architecture: domain never depends on infrastructure | AST import linter gates |
| **PRIME_03** | Local-First Execution | Zero reliance on external CI or remote execution | Local test runners (`py -3.12`) |
| **PRIME_04** | Pure Discrete Mathematics | Sovereign exact arithmetic in $\mathbb{Q}$, zero float leakage | Contraction certifiers |
| **PRIME_05** | Claim Hygiene | Narrow defensible claims, strict prohibition on hype words | Automated keyword linter |
| **PRIME_06** | Four-Host Estate Parity | Bit-level mirror parity across `.agents/`, `.claude/`, `.codex/`, `.grok/` | `host_root_parity.py` check |
| **PRIME_07** | Bounded Resource Attribution | Bounded token budgets and timeout limits on LLM calls | Explicit budget fences |
| **PRIME_08** | Non-Destructive Archival | Immutable historical logs, no blind deletion of work | `_intelligence/archive/` CAS |
| **PRIME_09** | Hermetic Delivery Packages | Discrete checksum manifests and reproducible releases | Two-tier SHA-256 manifests |

---

## 3. Mathematical & Systemic Enforcement

### Authority Nullity (`PRIME_01`)
Every output artifact produced by an autonomous agent carries the explicit field:
$$\boxed{\text{AuthorityEffect: None}}$$
This enforces under constitutional directives that an artifact cannot trigger execution or deployment without an explicit human review turn or authorized host qualification.

### AST Fitness & Inward Purity (`PRIME_02`)
The AST import boundaries are audited continuously. If a domain module imports from `use_cases/`, `infrastructure/`, or `controllers/`, the gate fails closed:
```python
# Prohibited in domain/
from omega_engine_operations.infrastructure.storage import CasStore  # Raises ASTBoundaryViolation!
```

---

## 4. Check for Understanding

1. **What occurs when an agent attempts an action that violates `PRIME_05` (Claim Hygiene)?**  
   *Answer:* The Old Man Red Team fireproof audit detects forbidden hype vocabulary (e.g. ungrounded claim verbs and absolute descriptors) and raises an `OMC-HYP-*` defect, rejecting the pull request or task execution.
2. **Under what conditions can `PRIME_00` be overridden?**  
   *Answer:* Under zero conditions; human supremacy is the absolute root axiom of the system.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports the 10 constitutional Prime Directives that govern repository safety fences and agent behavior.
2. **What it does not support:** Does not claim that prompt instructions alone enforce compliance; mechanical enforcement requires AST linters, local tests, and fail-closed gates.
3. **Narrowest defensible claim:** The 10 Prime Directives provide an explicit, checkable rule contract backed by local Python verification scripts.
4. **Next test needed:** Exploration of OEAGS Swarm Architecture in Track 1110.
