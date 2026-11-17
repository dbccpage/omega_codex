---
documentation_contract: symbol-game-documentation/v1
title: "01. Apparatus Bureaus, Directorates, and Swarm Dynamics"
kind: concept-exposition
status: active
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/apparatus_bureaus.py
  - omega_engine_cognitive_operations/domain/apparatus_directorates.py
  - omega_engine_cognitive_operations/domain/apparatus_swarm.py
  - omega_engine_cognitive_operations/domain/bout.py
  - omega_engine_cognitive_operations/domain/antibody.py
last_verified: 2026-10-01
---

# 01. Apparatus Bureaus, Directorates, and Swarm Dynamics

**AuthorityEffect:** None.

## 1. The CCRIC Apparatus Specification

The cognitive apparatus architecture (`ccric_apparatus.yaml`) organizes specialized agent groupings into structured **Directorates** and **Bureaus**:

```mermaid
graph TD
    A["Apparatus Swarm"] --> B["Directorate: Epistemological"]
    A --> C["Directorate: Security & Counter-Measures"]
    A --> D["Directorate: Operational Governance"]
    
    B --> B1["Bureau of Proof Auditing"]
    B --> B2["Bureau of Dialectical Elenchus"]
    
    C --> C1["Bureau of Exploit Probing"]
    C --> C2["Bureau of Antibody Synthesis"]
    
    D --> D1["Bureau of Council Fibration"]
    D --> D2["Bureau of Procedural Invariants"]
```

---

## 2. Bouts, Probes, and Antibody Generation

### The Bout Lifecycle
A **Bout** represents a bounded adversarial interaction between a candidate artifact (code, paper claim, or prompt proposal) and an adversarial probing bureau:
1. **Initiation**: The subject artifact is isolated in a temporary worktree fixture.
2. **Probing**: Probing bureaus execute structured semantic and boundary tests.
3. **Scoring**: Defect detections, unhandled fall-throughs, or claim overreaches are tallied into a verified score vector.
4. **Resolution**: If an authentic vulnerability is isolated, an **Antibody** record is synthesized.

### Antibody Specifications
An antibody is a formal defensive countermeasure:
- **Target Defect Signature**: The exact pattern, AST structure, or prompt sequence that caused the breakdown.
- **Defensive Invariant**: The negative constraint rule or type firewall required to prevent recurrence.
- **Verification Witness**: A unit test fixture reproducing the rejection.

---

## 3. Council Vulnerability Auditing

The `use_cases/audit_council_vulnerability.py` pipeline subjects council deliberation protocols to simulated adversarial pressures:
- **Sycophancy Injection**: Probing whether review agents abandon negative findings when pressured by senior personas.
- **Consensus Cascades**: Measuring whether independent verification is compromised by early affirmative votes.
- **Fibration Stability**: Verifying that council deliberative state preserves fiber boundaries across multi-agent exchanges.
