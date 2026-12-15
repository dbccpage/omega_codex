# Proposed Sprint 120: The Quantum Detector (SBE)

**Theme:** The Symmetry Breaking Engine (SBE)
**Goal:** Operationalize the "Quantum Eyes" of the system. Map agent thoughts to Hilbert Space to mathematically distinguish between "Emergent Intelligence" (Stabilizer States) and "Hallucinations" (Magic States).

**Strategic Context:**

* **Sprint 119 (Diamond Tree):** Built the "Press" to make code cheap and deterministic.
* **Sprint 120 (This Sprint):** Builds the "Detector" to make truth visible.
* **Sprint 121 (Next):** Builds the "Scale" (Tiered Inference/Local Models) to make it fast.

---

## STORY-120-001: SBE Core & Hilbert Space Mapping

**Points:** 8
**Goal:** Implement `SymmetryBreakingEngine` and the mathematical transformation of text into state vectors.

* **Components:**
  * `backend/engines/sbe.py`: The engine class.
  * `CognitiveState`: Dataclass for `(hilbert_vector, coherence, entropy, symmetry_group)`.
  * `text_to_hilbert(text)`: Integration with `sentence-transformers` (Tier 1 model) to embed text.
  * `compute_coherence(vector)` & `compute_entropy(vector)`: Implementation of the physics formulas from `quantum_semantic_detection.md`.

## STORY-120-002: The Symmetry Schema (The Territory)

**Points:** 5
**Goal:** Database infrastructure to store "Minds" and "Breaks".

* **Tables:**
  * `symmetry.minds`: Registered cognitive state vectors of agents.
  * `symmetry.symmetry_breaks`: Log of detected anomalies (distance > threshold).
  * `symmetry.phase_transitions`: Log of valid "Aha!" moments (stabilizer state shifts).
* **Deliverable:** Alembic migration `120_symmetry_schema`.

## STORY-120-003: Symmetry Hunter Integration (The Hunter)

**Points:** 5
**Goal:** Upgrade Symmetry Hunter from regex-based auditing to **Physics-based auditing**.

* **Mechanics:**
  * **Mahalanobis Distance:** Calculate distance between `previous_state` and `new_claim`.
  * **Magic Gap ($M_{gap}$):** If the jump is orthogonal ("Teleportation") without a causal chain, flag as **Adversarial Drift**.
  * **Action:** Write violations to `symmetry.symmetry_breaks` and trigger `Jester` to attack the gap.

## STORY-120-004: Async Command Dispatcher (The Accelerator)

**Points:** 5
**Goal:** Parallelize SBE calculations to prevent Sentinel lag.

* **Problem:** SBE math (embedding + matrix ops) is CPU-bound. Sequential execution kills pipeline latency.
* **Solution:** Upgrade `workflow/commands/dispatcher.py` to use `asyncio.TaskGroup` for parallel execution of detection logic alongside content generation.

---

## Key Decisions (from `Sprint 120_ Architecture...md`)

1. **Defer Full Tiered Inference:** We will NOT build the full `TaskRouter` or generic Local Model capability in Sprint 120. We only implement the specific Tier 1 model (`sentence-transformers`) needed for SBE.
2. **Focus on Detection:** This sprint is about *seeing* the truth. Sprint 121 is about *automating* the reaction to it at scale.
