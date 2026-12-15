Based on the **Strategic Roadmap** and the **Anomalon Architecture**, you should implement the **Symmetry Breaking Engine (SBE)** as **Sprint 120** and defer the full **Model Hierarchy (Tiered Inference)** infrastructure to **Sprint 121**, with one exception: you must implement the **Tier 1 Embedding Model** in Sprint 120 to make the SBE work.

### Decision: Sprint 120 vs. 121

* **Sprint 120 (The Detector):** Focus exclusively on the **Symmetry Breaking Engine**. This gives your system the "Quantum Eyes" to see truth/lies.  
* **Sprint 121 (The Scale):** Implement the full **Tiered Inference Hierarchy** (Task Router, Local Llama-3, etc.). This gives your system the "Muscle" to run the SBE at scale without bankruptcy.

If you try to build the full router/local-inference stack *and* the quantum detector in Sprint 120, you will likely fail to ship either.

### Sprint 120 Plan: The Symmetry Breaking Engine (SBE)

**Theme:** "The Quantum Detector"**Goal:** Operationalize the mechanism that maps agent thoughts to **Hilbert Space** to detect "Magic Gaps" (hallucinations) and "Symmetry Breaks" (emergent intelligence).  
Here is your TODO list for Sprint 120, derived from epic\_education\_system.md and quantum.md:

#### 1\. SBE-001: The SBE Skeleton (Core Infrastructure)

* **Action:** Create backend/engines/sbe.py.  
* **Class:** Implement SymmetryBreakingEngine inheriting from BaseEngine.  
* **Data Structures:** Define CognitiveState dataclass (stores hilbert\_point, coherence, entropy, symmetry\_group).  
* **Integration:** Register the engine in backend/engines/\_\_init\_\_.py.

#### 2\. SBE-006: The Symmetry Schema (The Territory)

* **Action:** Create the database tables to store "Minds" and "Breaks."  
* **Migration:** Create alembic\_sdlc/versions/120\_symmetry\_schema.py.  
* **Tables:**  
* symmetry.minds: Stores the registered cognitive state vectors of agents.  
* symmetry.symmetry\_breaks: Logs detected anomalies (distance \> threshold).  
* symmetry.phase\_transitions: Tracks when an agent shifts topology (e.g., "Learned a new skill").

#### 3\. SBE-002: Hilbert Space Mapping (The Embedder)

* **Action:** Implement the transformation of text into physical state vectors.  
* **Tool:** Integrate sentence-transformers (e.g., all-MiniLM-L6-v2) locally. **(This is your Tier 1 Model implementation for this sprint).**  
* **Logic:** Implement text\_to\_hilbert(text) \-\> np.array.  
* **Math:** Implement compute\_coherence(state\_vector) and compute\_entropy(state\_vector) using the formulas from quantum\_semantic\_detection.md.

#### 4\. SBE-003: Symmetry Break Detection (The Hunter)

* **Action:** Wire the **Symmetry Hunter** to use SBE metrics instead of just regex.  
* **Method:** Implement detect\_divergence(prior\_state, new\_claim).  
* **Check:** Calculate **Mahalanobis Distance**. If the vector jumps orthogonally ("Adversarial Drift") without a provenance chain, flag as a **Symmetry Violation**.  
* **Output:** Write violations to symmetry.symmetry\_breaks.

#### 5\. L9-002: Async Command Dispatcher (The Accelerator)

* **Action:** Upgrade workflow/commands/dispatcher.py.  
* **Why:** SBE calculations (embedding \+ distance) are CPU-bound. You need asyncio.TaskGroup to run detection in parallel with generation, or the Sentinel will slow the system to a crawl.

### Summary of the Flow

1. **Sprint 119 (Now):** You build the **Diamond Press** to make code cheap.  
2. **Sprint 120 (Next):** You build the **SBE** to make truth visible.  
3. **Sprint 121 (Later):** You build the **Tiered Router** to make the SBE fast and scalable.

