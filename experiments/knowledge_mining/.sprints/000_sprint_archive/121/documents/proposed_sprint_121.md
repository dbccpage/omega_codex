# Proposed Sprint 121: Scale & Shield (Tiered Inference)

**Theme:** Tiered Inference & Active Defense
**Goal:** Operationalize the "Scale" (Tier 1 & 2) and the "Shield" (Cognition Defender).

* **Scale:** Reduce token costs by ~90% by offloading routing and drafting to local models.
* **Shield:** Convert SBE from "Passive Logging" to "Active Blocking" of hallucinations.

**Strategic Context:**

* **Sprint 119:** Built the **Diamond Press** (Cost: High, Output: Tier 0).
* **Sprint 120:** Built the **Quantum Detector** (SBE) to see truth.
* **Sprint 121 (This Sprint):** Builds the **Infrastructure** to run it all without bankruptcy.

---

## STORY-121-001: The Task Router (Tier 1 Micro-Model)

**Points:** 8
**Goal:** Implement `task_router_micro` using a lightweight local model (e.g., Qwen2.5-0.5B via Ollama).

* **Logic:** Analyze task metadata (complexity, risk, novelty).
* **Output:** `{"recommended_tier": 2, "confidence": 0.95}`.
* **Why:** Acts as the "Traffic Cop" to prevent sending simple "rename this variable" tasks to Opus. The Kernel will consult this before every agent invocation.

## STORY-121-002: Local Inference Provider (Tier 2 Integration)

**Points:** 8
**Goal:** Create `backend/engines/local_inference.py` to wrap local endpoints (Ollama/vLLM).

* **Capabilities:**
  * `local_reason(context)`: Uses DeepSeek-R1-Distill-Llama-8B for logic loops.
  * **Integration:** Wires into `anomalon_kernel` as a fallback provider.
  * **The Sovereign Inversion:** The Sovereign (Opus) writes the code to call `local_reason`, but the actual reasoning happens for free locally.

## STORY-121-003: Cognition Defender (Active Shield)

**Points:** 5
**Goal:** Wire `CognitionDefender` to the `WarEngine` and `SBE`.

* **Mechanism:**
  * **Interception:** If `SBE.detect_divergence()` flag a **Magic Gap > Threshold**, the Defender intercepts the workflow.
  * **Action:** Triggers a `HardenedLambda` reset or outright rejection of the artifact.
  * **Why:** Moves SBE from "Observing Lies" to "Stopping Lies" in real-time.

## STORY-121-004: Diamond Press Content Adapter

**Points:** 3
**Goal:** Adapt the `DiamondPressEngine` (Sprint 119) to handle **Text/Content** workloads.

* **Why:** Sprint 119 focused on *Code*. This story enables the Monkey->Jester->Pedagogy loop for *Lesson Content* (Text), automating the production of Lesson 003+ using the Diamond Tree.

---

## Technical Stack (Tier 2)

* **Runtime:** Ollama (localhost:11434)
* **Tier 1 Model:** Qwen2.5-0.5B (Router)
* **Tier 2 Model:** DeepSeek-R1-Distill-Llama-8B (Reasoning/Drafting)
* **Orchestration:** Python `anomalon_kernel` tools (No LangChain).
