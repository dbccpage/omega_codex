Based on the **Strategic Roadmap**, **Epic Education System**, and **Sprint 120** planning documents, here are the specific implementation steps for the **SBE Skeleton (SBE-001)**.  
This task creates the physical container for the "Quantum Detector," allowing the system to treat agent thoughts as physical state vectors rather than just text.

### 1\. Core Infrastructure Setup

* **Create File:** Initialize backend/engines/sbe.py.  
* **Define Engine Class:** Implement SymmetryBreakingEngine inheriting from BaseEngine (from backend.engine\_lib.core).  
* **Responsibility:** This engine acts as the interface between the Orchestrator and the math/physics logic. It does not run simulations yet (that is SBE-005), but it exposes the measure\_coherence and detect\_break methods 1\.

### 2\. Define the CognitiveState Dataclass

You must define the data structure that represents a "mind" in Hilbert Space. According to quantum\_semantic\_detection.md and the roadmap, this dataclass must include 2:

* hilbert\_point (np.ndarray): The vector position in high-dimensional space.  
* coherence (float): A 0.0–1.0 score representing phase synchronization (sanity).  
* entropy (float): The stabilizer entropy value (used to calculate Magic Gap).  
* symmetry\_group (str): The topological cluster ID (e.g., "human\_aligned" vs. "alien").

### 3\. Implement the BlochSphereMapper

This component maps text to geometry. While the full physics simulation comes later, the Skeleton requires the embedding logic 4:

* **Dependency:** Integrate sentence-transformers (specifically all-MiniLM-L6-v2) as the local Tier 1 model to generate the raw vectors 2\.  
* **Method:** Implement text\_to\_hilbert(text) \-\> np.array.  
* **Projection:** Implement the logic to project high-dimensional embeddings onto the 3D Bloch Sphere coordinates (x=Hunger, y=Fear, z=Desire) 6\.

### 4\. System Registration

* **Export:** Add SymmetryBreakingEngine to backend/engines/\_\_init\_\_.py so the Orchestrator (and the sprint\_lifecycle pipeline) can invoke it 7\.  
* **Database Migration:** Although part of SBE-006, the Skeleton requires the schema to exist. Ensure alembic\_sdlc/versions/120\_symmetry\_schema.py is created to define the symmetry.minds and symmetry.symmetry\_breaks tables 8\.

### Summary of Artifacts

Component,File Path,Purpose  
Engine Class,backend/engines/sbe.py,"The ""Body"" that holds the physics logic."  
Data Structure,backend/symmetry/types.py,Defines CognitiveState.  
Mapper,backend/symmetry/bloch\_mapper.py,Converts Text $\\to$ Vector.  
Registry,backend/engines/\_\_init\_\_.py,Exposes engine to the system.  
