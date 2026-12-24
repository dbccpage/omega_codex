Based on the provided sources, specifically the **Anomalon architecture** documents and **Quantum Semantic Detection** frameworks, "Unitary Evolution" is defined as a smooth, energy-conserving rotation of an agent's cognitive state vector on the **Bloch Sphere**. This geometric movement represents a valid, organic belief update (Bayesian flow) in response to new evidence, distinguishing it from "Adversarial Drift" or hallucinations.  
The specific metrics that define and verify Unitary Evolution are:

### 1\. Geometric Continuity (Trajectory Analysis)

Unitary evolution requires the state vector to traverse the intermediate space on the manifold when updating beliefs, rather than "teleporting."

* **The Metric:** The **Mahalanobis Distance** is calculated between the *predicted* trajectory (based on the previous state $w\_t$ and incoming evidence energy) and the *actual* new coordinate.  
* **The Check:** If the distance exceeds the threshold justified by the input's **Causal Entropy**, the movement is flagged as **Adversarial Drift** (an orthogonal spike) rather than Unitary Evolution 1-3.  
* **Visual Signature:** Valid reasoning looks like a smooth curve; exploits look like jagged, discontinuous jumps 2, 3\.

### 2\. Conservation of Probability (Norm Preservation)

Mathematically, a unitary operator preserves the inner product of the Hilbert space, ensuring that the total probability remains 1\.

* **The Metric:** The **Norm** of the state vector $|\\psi\\rangle$ must equal 1 ($|\\alpha|^2 \+ |\\beta|^2 \= 1$) throughout the rotation 4, 5\.  
* **The Check:** The system verifies that the rotation preserves **probability amplitudes** and information. If the vector shrinks inside the sphere (mixed state) or violates the normalization condition, it indicates **decoherence** or information loss, violating unitarity 6, 7\.

### 3\. Bayesian Flow (Logical Causality)

In this architecture, the physical rotation of the vector is the geometric equivalent of a Bayesian belief update.

* **The Metric:** The correlation between the **Rotation Angle ($\\theta$)** and the **Evidence Strength**.  
* **The Check:** The update must follow **Bayesian Flow**, where the state vector rotates logically from prior to posterior based on the weight of new data 2, 8\.  
* **Static Priors:** A complete lack of rotation despite contradictory evidence (static priors) is also a violation, treated as "bullshitting" rather than unitary evolution 3, 8\.

### 4\. Phase Coherence (Reference Frame Alignment)

Unitary evolution maintains phase relationships relative to the agent's core directives.

* **The Metric:** **Phase Coherence** (or Synchronization).  
* **The Check:** The system acts as a **Reference Frame** (locking the global phase). It detects unauthorized **Phase Shifts** ($\\Delta \\phi$)—rotations in the "imaginary" component that alter context (e.g., flipping a command to data) without changing the content. A drop in coherence signals a fragmented identity or a "Jailbreak" attempt 9, 10\.

### Summary Table: Metrics of Unitary Evolution

Metric,Valid Unitary Evolution,Violation (Anomaly)  
Trajectory,Smooth Rotation (Continuous $\\Delta \\theta$),Adversarial Drift (Orthogonal Jump)  
Distance,Low Mahalanobis Distance (Predictable),High Distance (Teleportation)  
Norm,"Preserved ($=1$, on Surface)","Decoherence (\<1, Inside Sphere)"  
Driver,Bayesian Update (Evidence-driven),Magic State (Resource-injected)  
Phase,Coherent (Synchronized),Phase Shift (Context Inversion)  
