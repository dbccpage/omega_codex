--- yaml
title: local_ollama_model_fine_tuning
file_name: local_ollama_model_fine_tuning.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/.000/local_ollama_model_fine_tuning.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Local & Cloud Model Fine-Tuning Architecture

**Status:** Active | **Last Updated:** 2026-02-19 | **Sprint:** 116+

---

## Table of Contents

1. [Pipeline Overview](#pipeline-overview)
2. [What Was Built](#what-was-built)
3. [Generated Datasets](#generated-datasets)
4. [How to Use](#how-to-use)
5. [Architecture: Two-Tier Inference](#architecture-two-tier-inference)
6. [Local Tier (Ollama)](#local-tier-ollama)
7. [Cloud Tier (Together AI / Fireworks)](#cloud-tier-together-ai--fireworks)
8. [Cost Comparison](#cost-comparison)
9. [Cloud Fine-Tuning Target Model](#cloud-fine-tuning-target-model)
10. [Together AI / Fireworks Adapter](#together-ai--fireworks-adapter)
11. [Concrete Next Steps](#concrete-next-steps)
12. [Data Volume Roadmap](#data-volume-roadmap)
13. [Local Hardware Constraints](#local-hardware-constraints)
14. [LM Studio vs Ollama](#lm-studio-vs-ollama)
15. [Training Workflow (When Ready)](#training-workflow-when-ready)

---

## Pipeline Overview

```
Raw Files (.cognition/)
    |
    v
Phase 0: external_knowledge_parser.py
    Parse PDF/HTML/TXT/SQL -> JSONL chunks (4000 char, domain-classified)
    Output: .intelligence/.knowledge/.external_knowledge/ext_*.jsonl
    |
    v
Phase 1: knowledge_vectorizer.py
    Embed chunks via Ollama (nomic-embed-text, 768d)
    Output: .intelligence/.knowledge/external_knowledge_vectors.jsonl
    |
    v
Phase 2: finetuning_dataset_builder.py
    Stitch genealogy + lambdas + morphisms -> training formats
    Output: .intelligence/.knowledge/.finetuning/
        - instruction_pairs.jsonl  (Alpaca-style Q&A)
        - morphism_pairs.jsonl     (type signature -> implementation)
        - corpus.txt               (CPT continuous text)
    |
    v
Phase 3: training_pipeline.py --phase 3
    Generate Ollama Modelfile
    Output: .intelligence/Modelfile.physics
    |
    v
Phase 4 (future): Cloud fine-tuning
    Upload instruction_pairs.jsonl to Together AI / Fireworks
    Fine-tune Qwen2.5 14B -> get API endpoint
    Output: OpenAI-compatible API at $0.30/$0.60 per M tokens
```

---

## What Was Built

### Pipeline Files

| File | Purpose | Lines |
|------|---------|-------|
| `application/services/knowledge_vectorizer.py` | Phase 1: Embed external knowledge chunks into vector JSONL via Ollama | ~260 |
| `application/services/finetuning_dataset_builder.py` | Phase 2: Generate instruction pairs, morphism pairs, and CPT corpus | ~330 |
| `application/services/training_pipeline.py` | Orchestrator: Runs all phases + prints LoRA fine-tuning guide | ~380 |

### Modelfiles

| File | Base Model | Purpose |
|------|-----------|---------|
| `.intelligence/Modelfile.apprentice` | `qwen2.5:0.5b` | Tier 1 micro-model (Diamond Press protocol) |
| `.intelligence/Modelfile.physics` | `codegemma:2b` | Physics-domain (to be updated to `qwen2.5:3b`) |

---

## Generated Datasets

Current as of 2026-02-19. Rebuilds automatically via `--phase 2`.

| Output | Count | Size | Format |
|--------|-------|------|--------|
| `instruction_pairs.jsonl` | 82 pairs | ~50 KB | `{instruction, input, output}` |
| `morphism_pairs.jsonl` | 249 pairs | ~100 KB | `{instruction, input, output}` |
| `corpus.txt` | 1,831 docs | 6.5 MB | `<\|endoftext\|>`-separated text |

### Dataset Sources

| Source | Contribution | Notes |
|--------|-------------|-------|
| Lambda registry (44 diamond-tier) | 42 instruction pairs | Semantic anchors + code implementations |
| Prompt genealogy (8 problems) | 40 instruction pairs | Tiered categorical strategies |
| External knowledge (2,244 chunks) | 1,790 stubs (no outputs yet) | Need teacher model to fill outputs |
| Promoted prompts (34 files) | 249 morphism pairs | Type signature -> implementation patterns |
| Hardened lambda source code (31 .py) | Included in corpus.txt | Raw code for CPT |

### Data Volume Assessment

**Current: 82 complete pairs -- insufficient for fine-tuning.**
**Target: 500-2000 pairs for meaningful LoRA improvement.**

The 1,790 instruction stubs from external knowledge are the expansion opportunity.
As new data is ingested and the pipeline re-runs, these counts grow automatically.

---

## How to Use

```bash
# Full pipeline (parse raw -> embed -> build datasets -> modelfile)
python -m anomalon_kernel.application.services.training_pipeline

# Phase 0 only: Parse raw files into JSONL
python -m anomalon_kernel.application.services.training_pipeline --phase 0

# Phase 1 only: Embed math/physics into RAG index (requires Ollama)
python -m anomalon_kernel.application.services.training_pipeline --phase 1 --domains mathematics physics

# Phase 2 only: Regenerate training datasets
python -m anomalon_kernel.application.services.training_pipeline --phase 2

# Phase 3 only: Generate Modelfile
python -m anomalon_kernel.application.services.training_pipeline --phase 3

# Query the RAG index
python -m anomalon_kernel.application.services.knowledge_vectorizer --query "hydrogen atom radial wave function"

# Dry-run (preview, no writes, no Ollama calls)
python -m anomalon_kernel.application.services.training_pipeline --dry-run

# Print the LoRA fine-tuning guide
python -m anomalon_kernel.application.services.training_pipeline --train
```

### Ollama Setup (for Phase 1 embedding)

```bash
ollama serve &
ollama pull nomic-embed-text    # 768d embeddings
ollama pull qwen2.5:3b          # Recommended local inference model
```

---

## Architecture: Two-Tier Inference

```
                    +---------------------------+
                    |      Anomalon Kernel       |
                    |   (Routing / Omphalos)     |
                    +------+------------+-------+
                           |            |
              Tier 0-1     |            |    Tier 2+
              (fast/free)  |            |    (deep reasoning)
                           v            v
                  +-----------+   +------------------+
                  |  LOCAL    |   |     CLOUD        |
                  |  Ollama   |   |  Together AI /   |
                  |           |   |  Fireworks       |
                  | qwen2.5:3b|   | Qwen2.5 14B     |
                  | (Q4, 2GB) |   | (fine-tuned)     |
                  |           |   |                  |
                  | Tasks:    |   | Tasks:           |
                  | - Embed   |   | - Derivations    |
                  | - RAG     |   | - Sign problems  |
                  | - Simple  |   | - Kan extensions |
                  |   lookups |   | - Code synthesis |
                  | - Tier 0-1|   | - Tier 2-15     |
                  |           |   |                  |
                  | Cost: $0  |   | Cost: ~$0.50/M   |
                  +-----------+   +------------------+
```

### Routing Logic

- **Recognized intents** (MemoryBridge similarity > threshold): Use cached lambda, no model call.
- **Simple queries** (Tier 0-1, low entropy): Local Ollama (qwen2.5:3b).
- **Complex reasoning** (Tier 2+, high novelty): Cloud fine-tuned model via API.
- **Fallback**: Claude/GPT-4o for tasks that exceed the fine-tuned model's capability.

---

## Local Tier (Ollama)

### Recommended Model: Qwen2.5 3B

**Why not CodeGemma 2B:** CodeGemma is a code-completion model. It was not designed for
instruction-following or mathematical reasoning. Qwen2.5 3B has significantly better math
and reasoning capabilities at a similar VRAM footprint.

| Model | Size (Q4) | 4GB GPU | 8GB GPU | Math/Code Strength |
|-------|-----------|---------|---------|-------------------|
| Qwen2.5-Coder 1.5B | ~1.2 GB | Runs fine | Runs fine | Strong |
| **Qwen2.5 3B** | **~2.0 GB** | **Runs fine** | **Runs fine** | **Very strong math** |
| Phi-3.5-mini 3.8B | ~2.5 GB | Tight | Runs fine | Best reasoning at size |
| CodeGemma 2B | ~1.5 GB | Runs fine | Runs fine | Decent code, weak math |
| Mistral 7B | ~4.5 GB | Won't fit | Runs (tight) | General purpose |

### What the Local Model Handles

1. **Embedding** (nomic-embed-text): Vector generation for RAG retrieval.
2. **Recognition** (MemoryBridge): Intent matching against vector index.
3. **Simple completions**: Tier 0-1 tasks, code formatting, basic lookups.
4. **Offline operation**: Works without internet (Sovereign AI).

---

## Cloud Tier (Together AI / Fireworks)

### Why Cloud Fine-Tuning

Once training data exceeds 500+ instruction pairs, a cloud-hosted fine-tuned model provides:
- 10-20x cheaper inference than Claude/GPT-4o/Gemini APIs
- Domain-specialized reasoning (physics, category theory, QM)
- OpenAI-compatible API (drop-in replacement in existing code)
- No GPU management or idle costs (pay-per-token)

### Provider Comparison

| Feature | Together AI | Fireworks AI |
|---------|------------|-------------|
| Fine-tuning | Built-in (upload JSONL) | Built-in (upload JSONL) |
| Inference hosting | Included (API endpoint) | Included (API endpoint) |
| Input cost | ~$0.30/M tokens | ~$0.20/M tokens |
| Output cost | ~$0.60/M tokens | ~$0.90/M tokens |
| Fine-tune cost (14B, 1k examples) | ~$5-15 | ~$5-15 |
| API format | OpenAI-compatible | OpenAI-compatible |
| Qwen2.5 14B support | Yes | Yes |
| LoRA fine-tuning | Yes | Yes |
| Full fine-tuning | On request | On request |
| Serverless | Yes (pay per token) | Yes (pay per token) |

### Cloud Fine-Tuning Workflow

```
1. Generate data locally
   python -m anomalon_kernel.application.services.training_pipeline --phase 2

2. Upload to provider
   together files upload .intelligence/.knowledge/.finetuning/instruction_pairs.jsonl

3. Start fine-tuning job
   together fine-tuning create \
     --model Qwen/Qwen2.5-14B \
     --training-file <file-id> \
     --n-epochs 3

4. Get API endpoint
   Model available at: https://api.together.xyz/v1/chat/completions
   Model name: <your-org>/anomalon-physics-14b

5. Wire into pipeline
   Set CLOUD_MODEL_PROVIDER=together in .env
   Set CLOUD_MODEL_NAME=<your-org>/anomalon-physics-14b
```

---

## Cost Comparison

Monthly estimate at 10M tokens (input + output combined):

| Provider | Input $/M | Output $/M | Monthly Cost | vs. Claude |
|----------|-----------|------------|-------------|------------|
| Claude Sonnet | $3.00 | $15.00 | ~$180 | baseline |
| GPT-4o | $2.50 | $10.00 | ~$125 | 0.7x |
| Gemini 1.5 Pro | $1.25 | $5.00 | ~$62 | 0.3x |
| **Fine-tuned Qwen 14B (Together)** | **$0.30** | **$0.60** | **~$9** | **0.05x** |
| **Fine-tuned Qwen 14B (Fireworks)** | **$0.20** | **$0.90** | **~$11** | **0.06x** |
| Local Qwen 3B (Ollama) | $0 | $0 | $0 | free |

**Fine-tuning one-time cost:** ~$5-15 per training run.
**Break-even vs. Claude:** First month of usage.

---

## Cloud Fine-Tuning Target Model

### Primary: Qwen2.5 14B

| Attribute | Value |
|-----------|-------|
| Parameters | 14B |
| License | Apache 2.0 (fully open) |
| Math benchmark | Top tier at size class |
| QLoRA VRAM | 20 GB (A100 40GB) |
| Fine-tune cost | ~$5-15 on Together AI |
| Inference cost | $0.30/$0.60 per M tokens |
| Context window | 32k tokens |

### Alternative: DeepSeek-R1-Distill-Qwen-14B

Same VRAM footprint, but trained for chain-of-thought reasoning. Better for step-by-step
physics derivations. Worse for fast code generation. Consider if derivation quality matters
more than code output speed.

### Why Not Bigger

| Model | Fine-Tune VRAM | Cost/M Tokens | Marginal Gain |
|-------|---------------|--------------|---------------|
| Qwen2.5 7B | 12 GB | ~$0.20/$0.40 | Good but weaker math |
| **Qwen2.5 14B** | **20 GB** | **~$0.30/$0.60** | **Sweet spot** |
| Qwen2.5 32B | 40 GB | ~$0.60/$1.20 | Diminishing returns |
| Qwen2.5 72B | 80 GB (2xA100) | ~$1.20/$2.40 | Near-frontier but 4x cost |

The 14B model hits the quality/cost inflection point. Going to 32B or 72B doubles or
quadruples cost with logarithmic improvement.

---

## Together AI / Fireworks Adapter

### Integration Point

Both Together AI and Fireworks expose OpenAI-compatible APIs. The adapter is a thin
configuration layer -- no new SDK needed. The existing `requests` or `openai` library
works directly.

### API Format (Both Providers)

```python
# Both Together AI and Fireworks use OpenAI-compatible format
import requests

response = requests.post(
    f"{base_url}/v1/chat/completions",
    headers={"Authorization": f"Bearer {api_key}"},
    json={
        "model": model_name,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "temperature": 0.1,
        "max_tokens": 4096,
    },
)
```

### Provider Configuration

```
# .env file
CLOUD_MODEL_PROVIDER=together          # or "fireworks"

# Together AI
TOGETHER_API_KEY=your-key-here
TOGETHER_BASE_URL=https://api.together.xyz
TOGETHER_MODEL_NAME=your-org/anomalon-physics-14b

# Fireworks AI
FIREWORKS_API_KEY=your-key-here
FIREWORKS_BASE_URL=https://api.fireworks.ai/inference
FIREWORKS_MODEL_NAME=accounts/your-org/models/anomalon-physics-14b
```

### Adapter Module Location

File: `anomalon_kernel/infrastructure/adapters/cloud_inference.py` (to be built)

```
CloudInferenceAdapter
    |
    +-- together_ai(prompt, model, temperature) -> Result[str, str]
    +-- fireworks_ai(prompt, model, temperature) -> Result[str, str]
    +-- route(prompt, tier) -> Result[str, str]
        |
        +-- tier <= 1 -> local Ollama
        +-- tier >= 2 -> cloud provider
        +-- fallback  -> Claude API (existing)
```

### Integration with Existing Infrastructure

The adapter slots into the existing architecture at the inference layer:

```
Omphalos / Diamond Press
    |
    v
MemoryBridge.is_recognized()
    |
    +-- RECOGNIZED -> use cached lambda (no model call)
    |
    +-- UNIQUE -> CloudInferenceAdapter.route(intent, tier)
                    |
                    +-- Tier 0-1 -> Ollama (qwen2.5:3b, local, free)
                    +-- Tier 2+  -> Together/Fireworks (qwen2.5:14b, $0.50/M)
                    +-- Fallback -> Claude API ($15/M)
```

---

## Concrete Next Steps

### Phase A: Data Generation (IN PROGRESS)

**Status:** Active. Generating data through daily physics/math work sessions.

1. Keep ingesting raw files into `.cognition/.external_knowledge_raw_data_source/`
2. Run `python -m anomalon_kernel.application.services.training_pipeline --phase 0`
   after each batch to parse and chunk.
3. Run `--phase 2` to rebuild datasets. Monitor `instruction_pairs.jsonl` count.
4. **Target: 500+ complete instruction pairs before proceeding to cloud fine-tuning.**

### Phase B: RAG Activation (NEXT)

1. Run Phase 1 with Ollama live:
   ```bash
   ollama pull nomic-embed-text
   python -m anomalon_kernel.application.services.training_pipeline --phase 1 --domains mathematics physics
   ```
2. Update `Modelfile.physics` base model from `codegemma:2b` to `qwen2.5:3b`.
3. Wire `knowledge_vectorizer.query_knowledge()` into the Diamond Press context injection.
4. Test: physics queries should now pull relevant chunks from the vector index.

### Phase C: Cloud Fine-Tuning (WHEN DATA READY)

Trigger: `instruction_pairs.jsonl` reaches 500+ entries.

1. Create Together AI account (https://api.together.xyz).
2. Upload `instruction_pairs.jsonl`.
3. Fine-tune Qwen2.5 14B (LoRA, 3 epochs, ~$10).
4. Test the API endpoint against known physics problems.
5. Build `cloud_inference.py` adapter.
6. Wire tier-based routing into Omphalos.

### Phase D: Feedback Loop (ONGOING)

1. Log all cloud model responses with quality scores.
2. Promote high-quality responses back into `instruction_pairs.jsonl`.
3. Re-fine-tune periodically as dataset grows (incremental improvement).
4. Track cost per query to verify savings vs. Claude/GPT-4o.

---

## Data Volume Roadmap

| Milestone | Instruction Pairs | Action | Expected Quality |
|-----------|------------------|--------|-----------------|
| **Current** | 82 | RAG only, no fine-tuning | Baseline (system prompt + retrieval) |
| Sprint 117-118 | ~200-300 | Continue generating | Still RAG-only |
| **500 pairs** | 500 | **Cloud fine-tune v1** | Noticeable domain improvement |
| 1,000 pairs | 1,000 | Cloud fine-tune v2 | Strong domain specialization |
| 2,000+ pairs | 2,000+ | Consider full fine-tune | Near-expert on trained domains |

### How Pairs Grow

Each physics/math work session with the pipeline running generates new data:
- New hardened lambdas -> instruction pairs (code + semantic anchor)
- New prompt genealogy entries -> tiered strategy pairs
- New external knowledge files -> corpus text + stubs for teacher-model filling
- Promoted prompts from Diamond Press -> morphism pairs

The pipeline's `--phase 2` rebuilds all datasets from current knowledge stores.
No manual curation needed -- the data grows as the system is used.

---

## Local Hardware Constraints

### Available GPUs

| Machine | GPU | VRAM | Role |
|---------|-----|------|------|
| Laptop A | GPU | 4 GB | Embedding (nomic-embed-text), small inference |
| Laptop B | GPU | 8 GB | Local inference (qwen2.5:3b), local QLoRA if needed |

### VRAM Budget for Local Operations

| Operation | Model | VRAM | Card |
|-----------|-------|------|------|
| Embedding | nomic-embed-text | ~0.5 GB | Either |
| RAG inference | qwen2.5:3b (Q4) | ~2.0 GB | Either |
| Local QLoRA training | qwen2.5:3b | ~6.0 GB | 8GB only |
| Local QLoRA training | qwen2.5:14b | ~20 GB | **Cloud only** |

### Why Cloud for 14B

QLoRA on Qwen2.5 14B requires ~20GB VRAM (gradients + optimizer states).
This cannot fit on either local card. Together AI / Fireworks handle this
on their A100 infrastructure. You only pay for the training run (~$10).

---

## LM Studio vs Ollama

| Feature | LM Studio | Ollama |
|---------|-----------|--------|
| Purpose | Inference (GUI) | Inference (CLI + API) |
| Fine-tuning | No | No |
| GGUF support | Yes | Yes |
| API endpoint | Local HTTP | Local HTTP |
| Pipeline integration | Manual | Already wired (MemoryBridge, SovereignEmbedder) |
| Model management | GUI (drag and drop) | CLI (`ollama pull/create`) |

**Verdict:** Use Ollama for pipeline integration (already wired into the codebase).
Use LM Studio for manual experimentation and model comparison if desired.
Neither tool can fine-tune -- that happens via Unsloth (local) or Together/Fireworks (cloud).

---

## Training Workflow (When Ready)

### Option A: Cloud Fine-Tuning (Recommended)

```bash
# 1. Rebuild datasets from current knowledge
python -m anomalon_kernel.application.services.training_pipeline --phase 2

# 2. Upload to Together AI
together files upload .intelligence/.knowledge/.finetuning/instruction_pairs.jsonl

# 3. Start fine-tuning
together fine-tuning create \
  --model Qwen/Qwen2.5-14B \
  --training-file <file-id> \
  --n-epochs 3 \
  --learning-rate 2e-4

# 4. Test the model
together chat --model <your-fine-tuned-model> \
  "Derive the radial wave function for hydrogen n=2, l=1"

# 5. Set in .env and use via pipeline
TOGETHER_MODEL_NAME=<your-fine-tuned-model>
```

### Option B: Local QLoRA (8GB card, smaller model)

```bash
# Only viable for qwen2.5:3b on the 8GB card
pip install unsloth transformers datasets peft bitsandbytes trl

# See: python -m anomalon_kernel.application.services.training_pipeline --train
# for the full Unsloth workflow (loads model in 4-bit, adds LoRA, trains, exports GGUF)
```

### Option C: Combined CPT + SFT (Best Quality)

1. **CPT** on `corpus.txt` first (domain vocabulary expansion, ~6.5 MB text)
2. **SFT** on `instruction_pairs.jsonl` (task-specific fine-tuning)

This two-stage approach generally yields the best results because the model first
learns the vocabulary and patterns of physics/math text, then learns to follow
instructions within that domain.

---

## File Reference

| File | Location | Purpose |
|------|----------|---------|
| `knowledge_vectorizer.py` | `application/services/` | Phase 1: JSONL -> vector embeddings |
| `finetuning_dataset_builder.py` | `application/services/` | Phase 2: Knowledge -> training datasets |
| `training_pipeline.py` | `application/services/` | Orchestrator (all phases) |
| `external_knowledge_parser.py` | `application/services/` | Phase 0: Raw files -> JSONL chunks |
| `memory_bridge.py` | `application/services/` | Vector index + recognition gate |
| `vectorization_handler.py` | `application/services/` | Async post-crystallize embedding |
| `local_ollama_embedder.py` | `infrastructure/adapters/` | Ollama embedding adapter |
| `embedding.py` | `infrastructure/adapters/` | EmbeddingProtocol (abstract) |
| `cloud_inference.py` | `infrastructure/adapters/` | **TODO:** Together/Fireworks adapter |
| `Modelfile.apprentice` | `.intelligence/` | Tier 1 micro-model (qwen2.5:0.5b) |
| `Modelfile.physics` | `.intelligence/` | Physics domain model (to update base) |
| `instruction_pairs.jsonl` | `.intelligence/.knowledge/.finetuning/` | Training data (instruction format) |
| `morphism_pairs.jsonl` | `.intelligence/.knowledge/.finetuning/` | Training data (type signatures) |
| `corpus.txt` | `.intelligence/.knowledge/.finetuning/` | Training data (CPT raw text) |

---

## Prep Normalizer

  prep_normalizer.py — Summary

  Location: anomalon_kernel/application/services/prep_normalizer.py

  Pipeline position:
  prep_area/ (dirty files)  →  prep_normalizer  →  raw_data_source/ (clean .md)  →  external_knowledge_parser  →  .jsonl

  What it handles (tested against all 14 prep_area files):
  ┌───────────────────┬───────┬───────────────────────────────────────────────────────────────────────┐
  │  Format Detected  │ Count │                             What Happens                              │
  ├───────────────────┼───────┼───────────────────────────────────────────────────────────────────────┤
  │ valid_json        │ 2     │ Parse, flatten to ## / ### headed markdown with YAML frontmatter      │
  ├───────────────────┼───────┼───────────────────────────────────────────────────────────────────────┤
  │ broken_json       │ 1     │ Repair (missing {, broken arrays, bare key-value lines), then convert │
  ├───────────────────┼───────┼───────────────────────────────────────────────────────────────────────┤
  │ clean_markdown    │ 9     │ Add frontmatter if missing, pass through                              │
  ├───────────────────┼───────┼───────────────────────────────────────────────────────────────────────┤
  │ headless_markdown │ 3     │ Add frontmatter + # Title, wrap long paragraphs in ## Section N       │
  └───────────────────┴───────┴───────────────────────────────────────────────────────────────────────┘
  JSON repair strategies (in order):
  1. Wrap in missing outer {} or []
  2. Add missing { to lines that end with } but don't start with {
  3. Line-by-line parsing: extract top-level scalars + detect array patterns, wrap bare object fragments

  The three original test cases:
  - audit_report.json — valid JSON → clean headed markdown with convergence dimensions as subsections
  - kill_report.json — valid JSON → each RED violation becomes a ### RED-001 (CODE_DRIFT, HIGH) section
  - synthesis_report.md — broken JSON (missing braces everywhere) → repaired, all 7 GREEN fixes recovered as ### GREEN-001 through ### GREEN-007

  Usage:
  python -m anomalon_kernel.application.services.prep_normalizer           # normalize all
  python -m anomalon_kernel.application.services.prep_normalizer --dry-run # preview only
  python -m anomalon_kernel.application.services.prep_normalizer -f file   # single file