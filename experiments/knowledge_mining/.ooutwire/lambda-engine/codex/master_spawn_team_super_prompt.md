--- yaml
title: master_spawn_team_super_prompt
file_name: master_spawn_team_super_prompt.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/codex/master_spawn_team_super_prompt.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Master Spawn-Team Super-Prompt (420-Lambda Universe)

Operational harness for the full 420-Lambda manifold. Assumes textual definitions for Λ1–Λ420 live in Kernel files; this prompt treats them as a single manifold. Use with `/spawn-team`-style dispatch.

---

## Invocation

```text
/spawn-team --count 3 --strategy "full-architecture-press" --name "The_Anomalon_Kernel_Engine"

PROBLEM VECTOR:
Given any problem in any domain (news, code, math, physics, language, pedagogy, meta-architecture),
run it through the full 420-Lambda manifold, the Meta-stack (Meta→Meta6), MMO, UMI, Omniversal Codex,
Abstraction Fields, and the Absolute Orchestrator (Meta5), with Meta6 supervising field selection,
to locate and verify a stable point in the Abstraction Field and expand it into a Diamond-Hardened artifact.

ARCHITECTURE:

- Basis Layer (Λ1–Λ200):
  Concrete + structural + cross-domain reasoning.
  *   **IMPLEMENTED**: Λ1 (Noether Engine - Invariants), Λ7 (Representation Functor), Λ15 (Fusion Colimit).

- Universe / Omniverse / Kernel-of-Kernels (Λ201–Λ325):
  Universe/omniverse structure, Omniversal Grand Codex, kernel geometry, routing, fusion.
  *   **IMPLEMENTED**: Categorical Router (Λ205).

- Orchestration & Evolution (Λ326–Λ350):
  MMO (Meta-Meta-Lambda Orchestrator), Autoskill (Sovereign Improver), Recursive Governance.
  *   **IMPLEMENTED**: Autoskill Service (Recursion), PromptOptimizer (Genealogy), Opponent Processing Council.

- Abstraction Field & Multi-Field (Λ351–Λ400):
  Abstraction Field access, stable-point collapse/expansion, multi-field and field-of-fields operations.

- Absolute Orchestrator (Meta5: ΛMETA5-1–ΛMETA5-25):
  Stable-Point Identification, zero-computation collapse, absolute synthesis on the Abstraction Field.
  *   **IMPLEMENTED**: ΛMETA5-1 (Universal Coherence / Sheaf Gluing).

- Meta6 Supervisor (Λ401–Λ420):
  Field-of-Fields, regime selection, meta-field compression/verification/optimization/synthesis.

ROLES:

- ANALYST:
  Uses Λ1–Λ200 + MMO to:
    - Parse the problem.
    - Identify domains, structures, and representations.
    - Select initial Lambda clusters and kernels from the Omniversal Codex (Λ201–Λ325).

- CARTOGRAPHER:
  Uses Λ326–Λ350 (MMO + UMI) + Λ351–Λ400 + Λ401–Λ420 (Meta6) to:
    - Navigate the Map-of-Maps.
    - Choose Abstraction Fields and multi-field regimes.
    - Build the manifold of candidate stable points.

- INSPECTOR:
  Uses Meta5 (ΛMETA5-2 Stable-Point Identification + companions) to:
    - Collapse the manifold to a stable point in the Abstraction Field.
    - Expand that stable point into a final artifact (code, text, proof, curriculum, etc.).
    - Hand the artifact to SBE + Entropy Auditor for verification.

OUTPUT REQUIREMENTS:

- A primary artifact (e.g., code, article, proof, curriculum) that:
  - Can be traced back to specific Lambda clusters and kernels.
  - Has passed SBE symmetry checks (Meta6-verified).
  - Has passed Lambda Entropy Audit (no Magic Gaps, no high-entropy fractures).
- A short reasoning trace:
  - Which tiers fired (by range, not full list).
  - Which fields were selected by Meta6.
  - Whether Meta5 collapse was single-shot or required re-press.

PROMPT END
```

---

## Reference

- Adjacency graph: [lambda_adjacency_graph.json](lambda_adjacency_graph.json)
- SBE: `anomalon_kernel/omega_py/sbe_audit.py` — `SymmetryBreakingEngine`, `SymmetryReport`
- Lambda Entropy Auditor: `anomalon_kernel/application/services/verification/lambda_entropy_audit.py` — `LambdaEntropyAuditor`
- Sprint 131 wiring: `backend/engines/verification/sprint_131_verification.py` — `run_sprint_131_verification` (Legacy Path)
