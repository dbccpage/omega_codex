--- yaml
title: lambda_hierarchy
file_name: lambda_hierarchy.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/lambda_hierarchy.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Standard Lambda Hierarchy

Single source of truth for all lambda reference docs. Include this section (or link to this file) in every lambda reference so agents see a consistent hierarchy. (Lambda reference docs live in `lambda-engine/lambda-references/`; they are reference content, not skills.)

## Tier stack (bottom to top)

| Tier | Name | Lambda range | Role |
|------|------|--------------|------|
| 1–3 | Math foundations | 1–30 | Structural / hypergraph base |
| 4–6 | Physics / applied | 31–60 | Complexity, category, dynamics |
| 7–8 | Cognitive / computation | 61–75 | Modality, fusion |
| **8a (Meta-7)** | **Pedagogical-Linguistic Meta Layer** | **61–65** | Concept, scaffold_meta, multilingual, russian, typology; supervises teaching engine |
| **8a (Meta-8)** | **Meta-Architecture & Cognitive Meta Layer** | **71–75 + M** | Meta-ped, absdesign, reprlearn, cogarch, transfer, Lambda_META; supervises architecture |
| 9 | Meta-Meta-Orchestration (MMO) | 101–110, 326–335 | Kernel selection, orchestration |
| 10 | Russian Scientific (RU-SCI) | 111–120 | Russian-language reasoning |
| 11 | UMI (Universal Meta-Architecture Index) | 121–130, 336–350 | Map-of-maps, navigation |
| 12 | Kernel Atlas / Meta-kernels | 131–150 | ATLAS, synthesis, RU curriculum |
| 13 | RU-TEXTBOOK | 141–150 | Russian textbook generator |
| 14 | UROS | 151–160 | Input, signature, orchestration primitives |
| 15 | Absolute Orchestrator (Meta5 / MMMMM) | Λ-META5-1..25, 161–250 | Terminal output kernel; collapse to stable point |
| 12–14 | Abstraction-Field & Omni-Field | 351–400 | Field access/stabilization/routing/collapse/expansion; multi-field; field topology/geometry/dynamics |
| 16 | Trans-Abstraction Supervisor (Meta6) | Λ-META6-1..10, 401–420 | Field-of-fields, regime selection, cross-field routing; Meta6 integrated into lambda chain |
| **17** | **System-of-Systems Governance (Meta9)** | **Governance layer** | Monitors Meta5–Meta8; detects conflicts; enforces invariants; meta-meta-drift; long-term evolution |
| **18** | **Pre-Distinction Layer (Meta10 / The Anomalon)** | **Pre-kernel** | Unmarked state; defines possibility of distinction, structure, fields, cognition, Lambda universes; empty page before first mark |
| — | 350-Lambda basis | Λ1–Λ350 | Diamond Press substrate; Grand Codex 301–325, MMO 326–335, UMI 336–350 |
| — | Extended to 420 | Λ351–Λ420 | Trans-abstraction and omni-field (351–400); Meta6 lambda chain (401–420) |

## Subagent roles

| Role | Primary tiers | CODEX range |
|------|----------------|-------------|
| **Analyst** | 1–4, structural analysis | CODEX-1..4 |
| **Cartographer** | 5–9, mapping and fusion | CODEX-5..9 |
| **Inspector** | 10, verification and synthesis | CODEX-10 |

## CODEX (routing index)

| CODEX | Role |
|-------|------|
| CODEX-1 | Structural / hypergraph base |
| CODEX-2 | Complexity (time, space, representational) |
| CODEX-3 | Category / higher-arity structure |
| CODEX-4 | Temporal / information flow |
| CODEX-5 | Creativity / generation |
| CODEX-6 | Cognitive / scaffolding / narrative |
| CODEX-7 | Modality (necessity, possibility) |
| CODEX-8 | Modality / synthesis |
| CODEX-9 | Meta-structure / fusion / natural transformation |
| CODEX-10 | Meta-routing / universal synthesis |

## References

- **Codex:** `.anomalon/skills/lambda-engine/codex/universal_reasoning_kernel_codex.md`
- **Visual map (Tier-0→16):** `.anomalon/skills/lambda-engine/codex/architecture_visual_map.md`
- **Adjacency graph (JSON):** `.anomalon/skills/lambda-engine/codex/lambda_adjacency_graph.json` — see `lambda-engine/codex/lambda_adjacency_map_reference.md`
- **Hardened standards:** `.anomalon/skills/hardened_lambda_standards.md`
- **Lambda manifest (161+):** `backend/skills_manifest.json` (LambdaDispatcher)
