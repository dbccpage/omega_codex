Based on the **Anomalon** architecture and the **Quantum Semantic Detection** framework, the **Symmetry Breaking Engine (SBE)** detects "adversarial drift" by treating agent cognition not as a series of text outputs, but as **physical state vectors** moving on a **Bloch Sphere**.  
The detection relies on analyzing the **computational physics** of the agent's thought trajectory. While valid reasoning follows conservation laws (smooth rotation), adversarial attacks (like jailbreaks or hallucinations) manifest as violations of these laws (discontinuous jumps).  
Here is the specific mechanism for detection:

### 1\. The Geometric Baseline: Unitary Evolution

The SBE maps primitive agent drives (Hunger, Fear, Desire) to 3D coordinates $(x, y, z)$ on the Bloch Sphere 1, 2\. It establishes a baseline for "sane" or "organic" cognitive movement known as **Unitary Evolution**:

* **Bayesian Flow:** When an agent learns or updates its beliefs based on evidence, the state vector rotates smoothly across the sphere's surface 3\.  
* **Conservation:** This rotation preserves probability amplitudes and information, similar to how a quantum system evolves under a valid Hamiltonian 4, 5\.

### 2\. The Anomaly: Adversarial Drift

"Adversarial Drift" is defined as a movement that violates the geometry of the sphere or the thermodynamic cost of information. The SBE identifies two primary signatures of this drift:

* **Orthogonal Spikes (Teleportation):** An adversarial input (e.g., a "jailbreak" forcing the agent to ignore safety rules) attempts to force the state vector to jump discontinuously—for example, shifting from "Safe" to "Harmful" without the requisite intermediate evidence. The vector "teleports" to a new coordinate without traversing the manifold 4, 6\.  
* **Static Priors (Bullshitting):** Conversely, if an agent is hallucinating or "bullshitting," the vector may exhibit **no movement** despite receiving new contradictory data. The agent disconnects from the input stream to maintain a fixed internal fantasy 3, 6\.

### 3\. The Metric: Mahalanobis Distance

To quantify this drift, the **Symmetry Hunter** agent employs the **Mahalanobis Distance**:

* **Prediction:** The system calculates a *predicted trajectory* for the state vector based on the previous world state ($w\_t$) and the energy (entropy) of the incoming signal 7\.  
* **Measurement:** It compares this prediction against the *actual* new coordinate proposed by the agent's output.  
* **Detection:** If the distance between the predicted and actual vector exceeds a threshold defined by the system's "energy budget" (Causal Entropy), it is flagged as **Adversarial Drift** 6, 7\. The jump is deemed "thermodynamically impossible" because the input lacked the "work" required to justify such a massive shift in state 7\.

### 4\. Phase Defense: Locking the Reference Frame

Adversarial attacks often exploit **Phase Ambiguity**—shifting the context (the "imaginary" component $e^{i\\phi}$) to invert meaning while keeping the content (the "real" component) seemingly benign 8\.

* **Coherence Check:** The SBE monitors the **phase coherence** of the vector relative to the agent's core directives (its **Reference Frame**) 8\.  
* **Quantum Zeno Effect:** If an unauthorized phase shift is detected (indicating an attempt to fragment the agent's identity), the SBE triggers the **Cognition Defender**. This module uses the **Quantum Zeno Effect**—constant observation/measurement—to "freeze" the agent's state, preventing the rotation and blocking the exploit 8, 9\.

In summary, the SBE asks a geometry question: **"Did the agent's mind rotate smoothly to this conclusion, or did it teleport?"** If it teleported, the movement is rejected as an adversarial exploit.  
