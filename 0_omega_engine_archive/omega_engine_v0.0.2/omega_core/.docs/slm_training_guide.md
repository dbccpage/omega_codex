---
title: slm_training_guide
file_name: slm_training_guide.md
file_location: ~/anomalon_kernel/omega_core/.docs/
status: Crystal
invariance_level: Tier 8
logic_system: Subobject Classifier (Ω)
substrate: Markdown
version: 3
---
# SLM Training Guide & Dataset Integration

This document outlines the methodology for training Small Language Models (SLMs) using the Omega Engine's data lake. Two specific SLMs are planned, plus a general conditioning regime.

---

## The Two Target SLMs

### SLM-1: English → auto-P (The Translator)

**Purpose:** Understand natural-language math/logic descriptions and produce formal `.atp` specifications.

| Parameter | Value |
|-----------|-------|
| Target size | 1B–3B |
| Training method | SFT on paired (English, .atp) examples |
| Data needed | 500–2000 paired examples |
| Data available | ~87 `.atp` files in `omega_core/src/ascent/` (need English descriptions) |

### SLM-2: auto-P → Rust (The Compiler)

**Purpose:** Transform verified `.atp` specs into Tower-compatible Rust lambda code.

| Parameter | Value |
|-----------|-------|
| Target size | 1B–3B |
| Training method | SFT + DPO (success/failure pairs from trace) |
| Data needed | Paired (.atp, working .rs) examples |
| Data available | 721 lambda registry entries + Rust files in tower |

---

## The Cognitive Datasets (Verified Locations)

### 1. Universal Basis (Pre-Training / CPT)

The condensed knowledge base for Continued Pre-Training.

| File | Location | Size |
|------|----------|------|
| `universal_basis.jsonl` | `.intelligence/.knowledge/.universal_basis/` | **57MB** |
| `universal_morphisms.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 31KB |
| `basis_cognitive_exploits.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 10MB |
| `basis_cognitive_warfare.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 5.4MB |
| `basis_mathematics.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 478KB |
| `basis_physics.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 290KB |
| `basis_religion.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 1.4MB |
| `basis_countries.jsonl` | `.intelligence/.knowledge/.universal_basis/` | 2.8MB |
| + 9 more domain-specific basis files | | |

### 2. The Dynamic Triad (Fine-Tuning / RAG / Alignment)

#### A. Master Lambda Registry — SFT Gold
*   **Location:** `.intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl`
*   **Size:** 721 entries, 240K
*   **Use:** Train SLM-2 to generate verified Omega-structure code on zero-shot.

#### B. Promoted Prompts — Reward Model Training
*   **Location:** `.intelligence/.knowledge/.promoted_prompts/`
*   **Contents:** 30 domain-specific `.morphisms.jsonl` files (physics, biology, condensed matter, QFT, etc.)
*   **Prompt fitness scores:** `.promoted_prompts/.prompt_cache/prompt_fitness.jsonl`
*   **Use:** Train a "Judge" SLM to score incoming prompts by correlating structure with evolutionary success.

#### C. Unified Global Trace — DPO Alignment
*   **Location:** `.intelligence/.knowledge/unified_oe_trace.jsonl`
*   **Size:** 184 entries, 496K
*   **Contents:** Per-run records: perception geometry, SBE state, verdict (Diamond/Coal/Composted), failure modes.
*   **Use:** DPO pairs: **(Perception → Successful Lambda)** vs. **(Perception → Failed Lambda with failure_modes)**. The SLM learns to route around traps.

### 3. External Knowledge (Domain Vocabulary)

*   **Location:** `.intelligence/.knowledge/.external_knowledge/`
*   **Size:** 365 JSONL files, 14MB total
*   **Contents:** Domain-classified parsed knowledge (entities, patterns, country profiles, exploits, deployment vectors, etc.)
*   **Use:** CPT supplement for domain vocabulary conditioning.

### 4. Fine-tuning Pairs (Ready-to-Train)

| File | Location | Rows |
|------|----------|------|
| `instruction_pairs.jsonl` | `.intelligence/.knowledge/.finetuning/` | 82 |
| `morphism_pairs.jsonl` | `.intelligence/.knowledge/.finetuning/` | 249 |
| `converted_tower_md.jsonl` | `.intelligence/.knowledge/.finetuning/` | 20 |
| `corpus.txt` | `.intelligence/.knowledge/.finetuning/` | 157K lines |

---

## Active Maintenance Pipeline

To prepare datasets for a new training epoch:

1. **Normalize raw files:**
   `python -m courage normalize`
2. **Ingest to JSONL:**
   `python -m courage ingest`
3. **Crystallize pipeline traces:**
   `python -m courage crystallize`

---

## Advanced Telemetry Structures (Planned)

> [!NOTE]
> The following features are **designed but not yet implemented** in the actual trace/registry data.

### 1. AST Delta Trajectories
Track token-by-token diffs of how the Generator modified code between rounds. Target: `ast_delta_trajectories` arrays in `unified_oe_trace.jsonl`.

### 2. AST Embeddings
`tree_sitter_graph_vector` in `lambda_registry.jsonl` — graph-structural code embeddings for detecting structural anomalies.

### 3. Koroviev/Woland Critique Embeddings
`koroviev_critique_embeddings` in the trace — the exact tensor of Woland's rejection reason, for training a 1B "Critic" model.

### 4. AutoP Geometric Trajectories
Homological coordinates ($H^1$ tears, $H^2$ unverified proofs) from `.atp` → Rust compilation failures.
