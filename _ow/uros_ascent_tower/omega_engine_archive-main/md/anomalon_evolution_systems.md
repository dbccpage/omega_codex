# Anomalon Evolution Systems

Reference map of the existing system-wide diamond pressing, evolutionary improvement,
and adversarial orchestration pipelines.

---

## 1. Stress Test Runner — `scripts/run_stress_test.py`

Orchestrates the Diamond Press pipeline against stress test definitions (markdown files with YAML frontmatter). Runs the **Monkey → Jester → Sentinel → ARE** four-phase loop.

```bash
python scripts/run_stress_test.py 001                          # Run test 001
python scripts/run_stress_test.py 001 --dry-run                # Mock (no API)
python scripts/run_stress_test.py 001 --tier-map "expand=2,prune=5,compress=2,audit=5"
```

Test definitions live in `anomalon_kernel/.sprints/.stress-tests-done/stress_tests/` (calculus, special relativity, quantum category errors, genetic category errors). Outputs Noether receipts and phase artifacts to `.anomalon/sprints/{NNN}/outputs/`.

---

## 2. Hyper-Meta Prompt Driver — `anomalon_kernel/application/engines/evolution/hyper_meta_prompts/driver.py`

A **recursive fixed-point SAGA loop** that runs 1-5 rounds of LLM-driven system refinement. Each round:

- Assembles prior SAGA headers + kernel source as context
- Invokes 4 orthogonal personas: **Topos Architect**, **Void-Smith**, **Physicist**, **Woland Retinue**
- Evaluates halt criteria: `topological_tears == 0`, `void_coefficient >= 0.95`, `convergence == "FIXED_POINT"`, or 3 consecutive rounds with 0 new rules
- Writes witness documents to `.sagas/SAGA-NNN_recursive_witness.md`

```bash
python -m engines/evolution/hyper_meta_prompts/driver --dry-run          # Validate context assembly
python -m engines/evolution/hyper_meta_prompts/driver --max-rounds 3     # Run 3 SAGA rounds
```

---

## 3. Diamond Press — `backend/engines/diamond_press.py`

The core **data-into-invariance** pipeline. Four phases per iteration:

```
EXPAND (Monkey, Tier 2)  →  PRUNE (Jester, Tier 5)  →  COMPRESS (Sentinel, Tier 2)  →  AUDIT (ARE, Tier 5)
```

- Loops until `quality_score >= threshold` or `max_iterations` reached or auditor says "abort"
- Feedback from audit feeds back into the next expansion
- Tracks phase receipts: iteration, agent, tier, provider, tokens, latency, cost

Three files:

| File | Role |
|------|------|
| `backend/engines/diamond_press.py` | Core engine (382 lines) |
| `backend/engines/diamond_press_content.py` | Content adapter: monkey→jester→pedagogy→cartographer |
| `backend/engines/diamond_audit.py` | Post-Sentinel ARE audit; recommends commit/iterate/abort |

Canonical doc: `anomalon_kernel/.canon/the_diamond_press.md`

---

## 4. Evolutionary Loop (Genetic Algorithm) — `anomalon_kernel/.sprints/SAGAS/EPICS/epic_005/evo/`

A **multi-objective genetic algorithm** evolving code detectors (Arrows) and transforms (Natural Transformations):

| File | Purpose |
|------|---------|
| `run_evo.py` | CLI entry point |
| `loop.py` | GA loop: population, mutation, Pareto selection |
| `metrics.py` | Fitness vector: law_score, quality, stability, speed, novelty |
| `categorical.py` | Executable law checkers (associativity, functor composition, naturality) |
| `kill_switch.py` | Emergency halt: EFF < 1.0 (Utility/Cost), Entropy < 0.15, Demand > 0.7 |
| `uros.py` | UROS escalation: U=Tier 1 (Unknown), R=Tier 2 (Recognized), O=Tier 3 (Organized), S=Tier 4 (Sovereign) |
| `nat_pipelines.py` | Lifts legacy NatTrans to DetectionNat functors |

```bash
python run_evo.py --paths . --gens 5 --pop 6 --keep 3 --pre-emit
```

---

## 5. Category-Theoretic Core Stack (11 Kernel Files)

```
TIER 0: FOUNDATION
  bedrock.py ............. Immutable byte constants, SHA3-256, GenesisLedger
  witness.py ............. Merkle DAG proof chain, zombie detection, fuel accounting
  morphism.py ............ Meta-lambda monoidal morphisms, linear resources, no-cloning
  sovereign_impossible_constructs.py ... Linear type simulation, CrystallizationToken

TIER 1: LOGIC
  heyting.py ............. 4-element Heyting algebra (FALSE < UNKNOWN < INDETERMINATE < TRUE)
  coend_calculus.py ...... Ends/coends, profunctors, Fubini, sprint workflow coherence
  profunctor_gate.py ..... Quality gate abstraction: A -> S with dimap

TIER 3: DOMAIN
  void.py ................ Topos objects, sheaf sections, compose, dimap
  result.py .............. Result monad (Ok/Err), bifunctor, pipeline composition

TIER 4: APPLICATION
  omega_assignment.py .... Omega classifier: witness + test evidence -> truth value
  omega_morphism.py ...... Profunctorial dimap pipeline: observation -> kernel -> audit report
```

### Full File Paths

| File | Path |
|------|------|
| void.py | `anomalon_kernel/domain/primitives/void.py` |
| result.py | `anomalon_kernel/domain/primitives/result.py` |
| morphism.py | `anomalon_kernel/infrastructure/morphism.py` |
| sovereign_impossible_constructs.py | `anomalon_kernel/infrastructure/sovereign_impossible_constructs.py` |
| profunctor_gate.py | `anomalon_kernel/application/gates/profunctor_gate.py` |
| witness.py | `anomalon_kernel/domain/invariants/witness.py` |
| bedrock.py | `anomalon_kernel/domain/invariants/bedrock.py` |
| coend_calculus.py | `anomalon_kernel/domain/invariants/coend_calculus.py` |
| heyting.py | `anomalon_kernel/domain/invariants/heyting.py` |
| omega_assignment.py | `anomalon_kernel/application/engines/omega_assignment.py` |
| omega_morphism.py | `anomalon_kernel/application/engines/omega_morphism.py` |

---

## 6. Woland's Retinue & CLI

### The 10 Characters

| Tier | Character | Phase |
|------|-----------|-------|
| T0 | Master | CRYSTALLIZE |
| T1 | Hella | FILTER |
| T2 | Monkey (Behemoth) | EXPAND |
| T3 | Koroviev | TRANSLATE |
| T4 | Jester (Azazello) | PRUNE |
| T5 | Woland | JUDGE |
| T6 | Margarita | MAP |
| T7 | Yeshua | VERIFY |
| T8 | God | (silence) |
| T9 | Anomalon | MANIFEST |

### Entry Point

`anomalon_kernel/interfaces/ui/woland_cli.py`

```bash
python -m anomalon_kernel.ui.woland_cli --unleash -C 3 -p "Find magic numbers"
python -m anomalon_kernel.ui.woland_cli --unleash --scenario ball --targets file.py
python -m anomalon_kernel.ui.woland_cli --crystallize --audio
```

### Retinue Engine Files

| File | Purpose |
|------|---------|
| `anomalon_kernel/application/engines/retinue/orchestrator.py` | Main async pipeline |
| `anomalon_kernel/application/engines/retinue/character_invoker.py` | LLM dispatch per character |
| `anomalon_kernel/application/engines/retinue/model_router.py` | Backend selection (Ollama/Gemini/Anthropic/OpenAI) |
| `anomalon_kernel/application/engines/retinue/scenarios.py` | Novel scene presets (ponds, ball, flight, master) |
| `anomalon_kernel/application/engines/retinue/scene_converter.py` | Turn output to markdown |
| `anomalon_kernel/application/engines/retinue/saga_compiler.py` | Novella generation |
| `anomalon_kernel/application/engines/retinue/distillery.py` | Self-replacement corpus recording |

### CLI Tools

| Tool | Purpose |
|------|---------|
| `cli/sprint_orchestrator.py` | 7-phase sprint construction with visual UI |
| `cli/agent_sync.py` | Filesystem agents → PostgreSQL UPSERT |
| `cli/sovereign_git.py` | Git ops via profunctor rebase recipes |
| `cli/news_pipeline.py` | Multi-engine scraper orchestrator |

### Output Directories

```
anomalon_kernel/.woland/
├── .diamond_press/              # Live adversarial audit output
│   ├── retinue_[timestamp]/     # Per-run session outputs
│   │   ├── 01_hella_FILTER.md
│   │   ├── 02_monkey_EXPAND.md
│   │   ├── 04_jester_PRUNE.md
│   │   ├── 07_yeshua_COMPRESS.md
│   │   └── SAGA_RETINUE_[timestamp].md
│   └── NOVELLA_SAGA_005.md
├── .patriarchs_ponds/           # Unverified inception stage
├── .the_great_ball_of_satan/    # Adversarial stress test stage
└── .she_who_knows_knows/        # Context anchoring stage
```

---

## 7. The Three-Part Play (Monkey → Jester → Cartographer)

This pattern appears at **three levels**:

1. **Diamond Press** (`backend/engines/diamond_press.py`): EXPAND → PRUNE → COMPRESS → AUDIT
2. **Woland Retinue** (`anomalon_kernel/interfaces/ui/woland_cli.py`): Monkey generates → Jester attacks → Cartographer verifies semiotic alignment
3. **Evolutionary Loop** (`epic_005/evo/`): Candidates mutate (Monkey-like) → categorical laws enforce (Jester-like) → Pareto front selects (Cartographer-like)

All three share the same invariant: **expand entropy, then adversarially prune, then verify conservation**. The Diamond Press is the deterministic version, Woland is the live LLM version, and the Evo loop is the genetic algorithm version.

---

## 8. Sovereign Local AI (Memory Stack)

The system now operates a **Sovereign Long-Term Memory** using local hardware vector embeddings.

- **Provider**: `local` (Ollama)
- **Model**: `qwen2.5:0.5b` (Dimension: 896) or `gemma:2b` (Dimension: 2560)
- **Wiring**: `LocalOllamaEmbedder` -> `VertexVectorSearch` (Adapter Pattern)
- **Status**: **ACTIVE**. Replaces Google Vertex AI for embedding generation.

## 9. The UROS Lattice (Escalation Protocol)

The universal classification for all anomalies and code signals.

- **U (Unknown / Unfiltered)**: **Tier 1**. Raw signals that pass basic hash filters but trigger static analysis (e.g., "Cyclomatic Complexity > 10").
- **R (Recognized)**: **Tier 2**. Matches a known Vector Pattern (e.g., "SQL Injection Variant A"). Handled by existing immunity/rules.
- **O (Organized)**: **Tier 3**. Novel anomaly triaged by LLM (Sonnet). Classified as "Benign Novelty" or "Malicious Mutation".
- **S (Sovereign)**: **Tier 4**. Validated threat forwarded to Opus Forge to synthesize a new immutable **Rule** (e.g., "Ban `os.system`").

## 10. Evolutionary Budget (The Constraints)

Defined in `backend/engines/marketing/kill_switch.py`. The "Brakes" for the evolutionary loop.

1. **EFF Emergency Floor (1.0)**: Kill if `Utility / Cost < 1.0`. The system must produce more value than it consumes.
2. **Entropy Floor (0.15)**: Kill if compression ratio < 0.15. Prevents "gray goo" (repetitive/hallucinated content).
3. **Phantom Demand (0.7)**: Kill if demand score > 0.7 but crystallized supply is 0. Prevents chasing ghosts.

## 11. Ground Truth

Where does the system look for "Truth"?

- **Cognitive Domain**: **YES**. `universal_basis.jsonl` contains the labeled corpus for Biases, Fallacies, and Cognitive Domains.
- **Code Domain**: **NO**. We rely on **Metamorphic Laws** (Tier 0/1 invariants) and **Stability Metrics** (Drift Detection) rather than a labeled "Correct Code" corpus.

---

## 8. Diagnostics: Vector Memory Gap Analysis

**Verdict:** The Diamond Press stack is currently **severed from its long-term memory** (Vertex AI).

### Current Memory Architecture

| Memory Type | Mechanism | Status |
|-------------|-----------|--------|
| Short-Term (SQL) | `sentinel.crystallizer_memory` table | Working |
| Short-Term (Disk) | `.intelligence/retinue_corpus.jsonl`, `.sagas/`, sprint artifacts | Working |
| Associative Long-Term (Vectors) | Vertex AI Vector Search | **NOT CONNECTED** |

### What Exists (Ready to Use)

| Component | File | Status |
|-----------|------|--------|
| `VertexVectorSearch.upsert()` | `anomalon_kernel/infrastructure/vector_search.py:~280` | **Stub** -- returns success without actual SDK call |
| `vertex_upsert.py` (real SDK) | `epic_005/vertexai/vertex_upsert.py` | Working -- uses `IndexServiceClient.upsert_datapoints()` |
| `embeddings_vertex.py` | `epic_005/vertexai/embeddings_vertex.py` | Working -- `gemini-embedding-001` via Vertex AI SDK |
| `query_vectors.py` | `epic_005/vertexai/query_vectors.py` | Working -- `MatchServiceClient.find_neighbors()` |
| `VertexRecognizer` | `epic_005/vertexai/vertex_recognizer.py` | Working -- embed + query + threshold gate |
| `EmbeddingEngine` | `backend/engine_lib/engines/embedding_engine.py` | Working -- OpenAI/Voyage/mock modes |
| `Metabolism.query_similar()` | `anomalon_kernel/application/engines/metabolism.py:217` | Read path only -- no write path |

### What's Severed (No Write Path)

**Zero callers** of any upsert/vectorize function exist in the production pipeline:

| Producer | Output | Goes to Disk/SQL | Goes to Vertex |
|----------|--------|-------------------|----------------|
| Distillery | `retinue_corpus.jsonl` entries | JSONL append | **NO** |
| Saga Compiler | `SAGA_COMPILED_*.md` + `anomalon_sagas_index.jsonl` | File write | **NO** |
| Diamond Press | `HardenedLambdaResult` | Returned to caller -> artifacts | **NO** |
| Crystallizer | `sentinel.crystallizer_memory` rows | PostgreSQL INSERT/UPDATE | **NO** |
| Lambda Commit | `backend/hardened_lambdas/*.py` | File write + event store | **NO** |
| Workflow Step Recorder | `orchestration.workflows.workflow_steps` | PostgreSQL INSERT | **NO** |

### Hook Points for Vectorization

1. **Distillery** -- `anomalon_kernel/application/engines/retinue/distillery.py` line ~189, after `f.write(json.dumps(entry))`. Entry dict has `title`, `description`, `metadata.finding_tags`, `metadata.confidence`.

2. **Saga Compiler** -- `anomalon_kernel/application/engines/retinue/saga_compiler.py` lines 519-521, between `saga_md = writer.render_markdown()` and `output_path.write_text()`.

3. **Diamond Press** -- `backend/engines/diamond_press.py` line ~364, before returning `EngineOutput`. Has `best_code`, `phase_history`, `audit_report`, `best_quality`.

4. **Crystallizer** -- `anomalon_kernel/agents/crystallizer.py` line ~93, after the `RETURNING` clause in `upsert_patterns_sql()`. Has `pattern_hash`, `resolution_text`, `occurrence_count`.

5. **Lambda Commit** -- `backend/engines/lambda_commit.py` after `commit()` succeeds. Has full code string + `CommitResult`.

### The `upsert()` Stub Problem

`VertexVectorSearch.upsert()` in `vector_search.py` is a **placeholder** -- it returns a success string without calling the actual SDK. The real upsert logic lives separately in `epic_005/vertexai/vertex_upsert.py` using `IndexServiceClient.upsert_datapoints()`. These two must be unified.

### UROS R-Tier is Also Disconnected

The evolutionary loop's `UROSHooks.is_recognized()` in `evo/laws/uros.py` defaults to returning `False` for everything. The `VertexRecognizer` in `epic_005/vertexai/vertex_recognizer.py` implements the real logic (embed -> query -> threshold), but the `--vdb` CLI flag in `run_evo.py` isn't wired yet.

### Correction Pattern

1. Promote `epic_005/vertexai/vertex_upsert.py` logic into `VertexVectorSearch.upsert()` (replace the stub)
2. Create an `AsyncVectorizationHandler` that accepts `(text, metadata, source_type)` and calls `embed() -> upsert()`
3. Attach it as a post-write hook at the 5 points above
4. Wire `VertexRecognizer.is_recognized_text()` into `UROSHooks` via the `--vdb` flag

---

## 9. Sovereign Memory: Local GPU Embedding Strategy

**Verdict: YES. This is a massive strategic advantage.**

The 8GB + 4GB GPU setup is insufficient for training (which we don't need yet) but perfect for **Sovereign Inference** of optimized models like `gemma-2b` or `gemma-7b-it` (quantized).

### The Strategic Win: Sovereign Memory

Currently, the `DiamondPress` stack has a "lobotomy" -- it generates code but **cannot remember it** because it lacks a vector database connection (as per the diagnostics in Section 8).

Connecting to Google Vertex AI costs money and requires cloud credentials. Running EmbeddingGemma locally solves this instantly:

- **Zero Cost:** We can run millions of vector embeddings for free.
- **Zero Latency:** Local GPU inference eliminates network round-trips.
- **Zero Dependency:** No cloud credentials, no API keys, no rate limits.
- **Sovereign Control:** Embeddings never leave the machine.

### Architecture: Dual-Path Embedding

```
Production Path (Cloud):
  Text -> Vertex AI gemini-embedding-001 (3072 dims) -> Vertex AI Vector Search
  Cost: ~$0.025 per 1000 embeddings
  Use: Production deploys, cross-machine search

Sovereign Path (Local GPU):
  Text -> EmbeddingGemma / gemma-2b (768-1024 dims) -> Local vector store (pgvector / FAISS)
  Cost: $0 (GPU electricity only)
  Use: Development, stress tests, retinue corpus, SAGA indexing, crystallizer patterns
```

### What This Unlocks

| Capability | Before (Lobotomized) | After (Sovereign Memory) |
|------------|----------------------|--------------------------|
| Diamond Press remembers prior runs | No | Yes -- embed phase_history + code |
| Crystallizer detects semantic duplicates | Hash-only (exact match) | Vector similarity (semantic match) |
| Retinue corpus is searchable | Linear JSONL scan | ANN similarity search |
| UROS R-tier works locally | Always returns False | Local pattern matching via embeddings |
| SAGA knowledge retrieval | Read all files | Vector query for relevant sections |
| Evo loop fitness: novelty score | Jensen-Shannon on findings | Embedding distance from prior generations |

### Implementation Priority

1. **Ollama + nomic-embed-text** (384 dims, runs on 4GB VRAM) -- immediate, zero setup
2. **gemma-2b via Ollama** (quantized, fits in 4GB) -- higher quality, still free
3. **pgvector** in existing PostgreSQL 18 -- vector storage with zero new infrastructure
4. Wire `AsyncVectorizationHandler` to all 5 hook points from Section 8
