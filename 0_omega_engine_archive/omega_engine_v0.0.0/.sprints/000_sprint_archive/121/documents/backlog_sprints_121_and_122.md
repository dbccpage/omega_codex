Based on the executed plans for **Sprint 119** (The Diamond Press) and **Sprint 120** (The Quantum Detector), and analyzing the remaining backlog in `epic_education_system.md` and `tiered_inference_optimizing_llm_spend.md`, here is the deterministically derived plan for **Sprints 121 and 122**.

These sprints transition the system from "capable but manual" (Phase 1) to "scalable and autonomous" (Phase 2).

---

### **Sprint 121: "The Muscle & The Shield" (Scale)**
**Theme:** Tiered Inference & Active Defense
**Strategic Rationale:**
Sprint 120 built the "Eyes" (SBE/Detection) but relied on expensive computation or manual orchestration. Sprint 119 built the "Refinery" (Diamond Press) but lacked a cheap local runtime. Sprint 121 implements the **Tiered Inference Architecture** to offload reasoning to local models (Tier 2) and activates the **Cognition Defender** to move SBE from "passive logging" to "active blocking."

#### **Goal**
Operationalize the **Tier 1 (Router)** and **Tier 2 (Local)** infrastructure to reduce token costs by 90%, and wire the **Cognition Defender** to block hallucinations detected by the SBE.

#### **Stories**
1.  **STORY-121-001: The Task Router (Tier 1 Micro-Model)**
    *   **Source:** `tiered_inference_optimizing_llm_spend.md` / `layer11.md`
    *   **Task:** Implement `task_router_micro` using a lightweight local model (e.g., Qwen2.5-0.5B via Ollama).
    *   **Logic:** Analyze task metadata (complexity, risk, novelty). Output: `{"recommended_tier": 2, "confidence": 0.95}`.
    *   **Why:** Acts as the "Traffic Cop" to prevent sending simple tasks to Claude Opus.

2.  **STORY-121-002: Local Inference Provider (Tier 2 integration)**
    *   **Source:** `tiered_inference_optimizing_llm_spend.md`
    *   **Task:** Create `backend/engines/local_inference.py`. Wrap local endpoints (Ollama/vLLM) for `local_reason`, `local_summarize`, and `local_code`.
    *   **Context:** Enables the **Monkey** to draft content/code for $0.00 before the Jester/Sentinel see it.

3.  **STORY-121-003: Cognition Defender (SBE-004)**
    *   **Source:** `proposed_sprint_120.md` (Deferred) / `quantum.md`
    *   **Task:** Wire `CognitionDefender` to the `WarEngine`.
    *   **Logic:** If `SBE.detect_divergence()` returns a **Magic Gap > Threshold**, the Defender must intercept the workflow and trigger a `HardenedLambda` reset or rejection.
    *   **Why:** Moves SBE from "Observing Lies" to "Stopping Lies."

4.  **STORY-121-004: Diamond Press Content Adapter**
    *   **Source:** `sprint_120_plan.md` (ADR-120-004)
    *   **Task:** Adapt the `DiamondPressEngine` (built for code in Sprint 119) to handle **Text/Content** workloads.
    *   **Why:** Sprint 120 produced Lesson 003 *manually*. This story automates the Monkey $\to$ Jester $\to$ Pedagogy loop for future lessons.

---

### **Sprint 122: "The God Pipeline & Publishing" (Ship)**
**Theme:** Autonomous Publishing & Visuals
**Strategic Rationale:**
With the engine affordable (Sprint 121) and verified (Sprint 120), Sprint 122 focuses on **Layer 3 (Publishing)** and **Layer 7 (Orchestration)** from the Epic. This sprint connects the creation engine to the public internet, satisfying the "Release-and-Go" strategy.

#### **Goal**
Wire the automated **"God Pipeline"** (`full_lesson_to_publish`) that takes a topic, generates content, validates it, creates visual proofs, and publishes to WordPress without human intervention.

#### **Stories**
1.  **STORY-122-001: Quality Gate Orchestrator (L2-005)**
    *   **Source:** `epic_education_system.md`
    *   **Task:** Implement the sequential gate runner: `Bias Check` $\to$ `LaTeX Validation` $\to$ `SEO Check`.
    *   **Constraint:** All must pass for content to move from "Draft" to "Ready."

2.  **STORY-122-002: Matplotlib Visual Proofs (NEW-001)**
    *   **Source:** `epic_education_system.md` (Debate Consensus)
    *   **Task:** Implement a Python plotting agent (The "AI Scientist" pattern) to generate 300 DPI static visual proofs (PNG/SVG) for blog posts.
    *   **Decision:** Replaces/defers the expensive `Manim` video work for the Blog MVP.

3.  **STORY-122-003: WordPress Publisher (L3-001)**
    *   **Source:** `epic_education_system.md`
    *   **Task:** Finalize `backend/publishers/wordpress.py`. Authenticate with `outwire.com`, upload featured images (from Matplotlib), set Yoast SEO metadata, and publish.

4.  **STORY-122-004: The God Pipeline Wiring (L7-005)**
    *   **Source:** `epic_education_system.md`
    *   **Task:** Stitch it all together. Trigger `lesson_development` $\to$ `content_production` (Diamond Press) $\to$ `quality_assurance` (Gates) $\to$ `publishing` (WordPress).
    *   **Outcome:** A single CLI command triggers the creation and publication of Lesson 004 ("Similar Triangles").

---

### **Summary of the Trajectory**

| Sprint | Name | Primary Focus | Key Artifact |
| :--- | :--- | :--- | :--- |
| **119** | **Diamond Press** | **Refinery** (Code Hardening) | `DiamondPressEngine` (Tier 0 Code) |
| **120** | **Quantum Detector** | **Verification** (Truth Detection) | `SymmetryBreakingEngine` (SBE) |
| **121** | **Scale & Shield** | **Efficiency** (Tiered Inference) | `TaskRouter` & `CognitionDefender` |
| **122** | **God Pipeline** | **Autonomy** (Publishing) | `full_lesson_to_publish` & `outwire.com` Post |

This path ensures you are not just generating content (which is expensive), but building the **"Self-Feeding Digital Organism"** described in your manifesto—one that is verified by physics (SBE) and economically viable (Tiered Inference).