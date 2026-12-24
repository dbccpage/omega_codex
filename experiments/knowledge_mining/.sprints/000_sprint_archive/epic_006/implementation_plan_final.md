# Epic 06: Anomalon Evolution Systems (Final Plan)

> [!NOTE]
> **Status**: Planning Complete.
> **Objective**: Sovereign Evolution, Immunity, and Hybrid Control.

## 1. Sovereign AI (Local)

* **Embeddings**: `qwen2.5:0.5b` / `codegemma:2b` via `LocalOllamaEmbedder`.
* **Inference**: Local `codegemma:2b` for lightweight tasks, escalation to Opus 4.6 for heavy lifting.
* **Vector Search**: Local `vertex_vector_search` adapter (simulated or sovereign implementation).

## 2. The Evolutionary Daemon

* **Core**: `EvoLoop` (Opponent-Process).
* **Driver**: `hyper_meta_prompts/driver.py` (The SAGA Writer).
* **Symmetry Hunter**: The Janitor (File Hygiene & Semaphores).
* **Lambda Hunter**: The Auditor (Semantic Integrity & UROS).

## 3. Sovereign Immunity (The Laws)

* **Constitution**: `domain/invariants/laws.py`.
* **Functor Laws**: `map(id) == id`, `map(f.g) == map(f).map(g)`.
* **Syntax Law**: Code must compile.
* **Verdict**: The Daemon kills any mutation that violates these laws.

## 4. Hybrid Architecture (The Glass Cockpit)

* **Frontend**: ASP.NET Core MVC (`Anomalon.Frontend`).
* **Controller**: `ProcessController` wraps Python scripts.
* **Features**:
  * "New Sprint" (Giant Text Box).
  * "Turn On/Off Evolution".
  * "Run - The Master and Margarita".

## 5. Verification

* **Combinators**: `scripts/verify_combinators.py` [PASS]
* **Laws**: `scripts/verify_laws.py` [PASS]
* **Frontend**: `dotnet build` [PASS]
* **Evolution**: `run_evo.py` [VERIFIED]

* **Evolution**: `run_evo.py` [VERIFIED]

## 6. Knowledge Management (Research & Cognition)

* **Inbox**: `.cognition` (Raw Uploads/Paste).
* **Pipeline**: Scrubbing -> Categorization -> Vectorization.
* **Storage Targets**:
  * **FileSystem**: `.intelligence` (Vectors/Processed Text).
  * **Vertex AI**: `vertex_vector_search` (Semantic Index).
  * **PostgreSQL**: Metadata for Education/SDLC (Relational).
* **UI**: `ResearchController` (ASP.NET MVC) for management.

## Next Steps (Execution)

1. Run `LambdaHunter` to audit `lambda_registry.jsonl`.
2. Deploy `Anomalon.Frontend`.
3. Establish `rules_registry.md` as the ultimate Source of Truth.
