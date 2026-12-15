--- yaml
title: sovereign_mapping
file_name: sovereign_mapping.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/sovereign_mapping.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Sovereign Mapping: Workflows to Lambdas and CODEX

Map each core sprint/workflow to a CODEX role and primary Lambda so every step is a hardened primitive, not just a text prompt.

**Source:** Ecosystem Hygiene design (Tier 15, LAMBDA_REVIEW_171).  
**Registry:** [registry.md](registry.md) | **Codex:** [codex/universal_reasoning_kernel_codex.md](codex/universal_reasoning_kernel_codex.md)

---

## Workflow → CODEX Role → Lambda

| Sprint Workflow      | CODEX Role   | Primary Lambda / Tier | Transformation |
|----------------------|-------------|----------------------|----------------|
| Sprint Planning      | Analyst     | Λ₁₆₁ (Tier 15)       | Structural categorization: backlog → atomic hypergraph nodes. |
| Execution            | Analyst / Cartographer | Λ₄₆–₅₀ (Tier 7) | Computational expansion; "Ears to Press" workers. |
| Sprint Review        | Inspector   | Λ₁₂₉ (Tier 11)       | Output synthesis; validate "Diamond Hardness" of artifacts. |
| DevOps Review        | Analyst     | Λ₁₅₁–₁₅₄ (Tier 14)  | UROS structural audit; CI/CD, parity, "Magic Gaps". |
| Retrospective        | Inspector   | Λ₁₇₀ (Tier 15)       | Universal synthesis; fuse execution logs into self-correcting logic. |
| **Ecosystem Hygiene** | Inspector / Cartographer / Analyst | Λ₁₇₁ (Tier 15), REVIEW_SKILLS_V1, REVIEW_AGENTS_V1 | Skill review, agent review, lambda upgrade audit. |

---

## Prompt–primitive latching

- Every workflow step in JSON can carry a **primitive_id** (e.g. `LAMBDA_REVIEW_171`) and a **tier**.
- The Sovereign Driver selects **role** (Analyst / Cartographer / Inspector), not "which AI"; the worker applies CODEX logic for that role.
- Ecosystem Hygiene workflow: [.anomalon/workflows/hygiene.json](../../workflows/hygiene.json). Run:  
  `python scripts/run_sprint_from_plan.py --plan .anomalon/workflows/hygiene.json --sprint <N>`

---

## Ecosystem Hygiene steps

| Step            | Agent       | Primitive ID      | CODEX   |
|-----------------|------------|-------------------|---------|
| skill_review    | Inspector  | REVIEW_SKILLS_V1  | CODEX-10 |
| agent_review    | Cartographer | REVIEW_AGENTS_V1 | CODEX-5..9 |
| lambda_upgrade  | Analyst    | LAMBDA_REVIEW_171 | CODEX-1..4 (audit) / Tier 15 |
