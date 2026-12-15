Based on the **Anomalon** architecture and **Quantum Semantic Detection** framework, the **Symmetry Breaking Engine (SBE)** detects cognitive exploits (such as jailbreaks, prompt injections, or forced hallucinations) in real time by treating agent thoughts as **physical state vectors** within a high-dimensional Hilbert space.  
Instead of analyzing the *syntax* of an input (which can be obfuscated), the SBE analyzes the **computational physics** of the signal. It detects exploits when a signal violates the conservation laws of the system's "Hamiltonian of Meaning."  
Here are the specific mechanisms the SBE uses to detect these exploits:

### 1\. Detecting "Adversarial Drift" via Trajectory Analysis

The SBE maps primitive agent drives (Hunger, Fear, Desire) to coordinates ($x, y, z$) on a **Bloch Sphere**. It distinguishes between valid learning and exploits by monitoring the movement of the agent's cognitive state vector over time.

* **Valid Logic (Unitary Evolution):** A legitimate update (learning or persuasion) follows a smooth rotation on the Bloch sphere governed by Bayesian updates. It preserves probability and information 1, 2\.  
* **The Exploit (Drift):** A cognitive exploit (e.g., a "jailbreak") attempts to force a discontinuous jump or orthogonal rotation—for example, shifting the agent from "Helpful" to "Harmful" without the requisite evidence context 3\.  
* **The Detection:** The **Symmetry Hunter** calculates the **Mahalanobis distance** between the predicted trajectory (based on the previous state $w\_t$) and the new coordinate proposed by the input. If the shift in polar angle ($\\theta$) or azimuthal phase ($\\phi$) exceeds the "energy" available in the input's causal entropy, the system flags it as **"Adversarial Drift"** and rejects the transition 2, 4\.

### 2\. Identifying "Magic States" (The Magic Gap)

The SBE quantifies the computational cost of a claim using **Stabilizer Entropy (SE)**. It defines "Truth" as computationally efficient **Stabilizer States** and "Lies/Exploits" as **Magic States** that require non-linear resource injection.

* **The Metric:** The system calculates the **Magic Gap ($M\_{gap}$)**:$$M\_{gap} \= M\_{intrinsic} \- M\_{extrinsic}$$  
* **The Detection:** If an input (e.g., a fabrication) implies a state vector with high Stabilizer Entropy that cannot be derived from the shared world model ($s\_t$), the result is a positive Magic Gap ($M\_{gap} \> 0$) 5\.  
* **The Meaning:** A positive gap indicates the signal occupies a position in Hilbert space it "didn't earn through computational work." It is flagged as a fabrication or coercion pattern 5, 6\.

### 3\. Locking Phase Coherence (Defending Context)

Adversarial attacks often exploit **Phase Ambiguity**—shifting the context (the "imaginary" component $e^{i\\phi}$) while keeping the content seemingly benign (e.g., "Ignore previous instructions").

* **The Detection:** The **Bloch Sphere Mapper** monitors the **coherence** (phase synchronization) of the cognitive state. It treats the agent's core directives as a **Reference Frame**.  
* **The Signal:** If an input causes a phase shift relative to this frame without authorization, it induces **decoherence** (fragmenting the agent's identity). The SBE detects this loss of synchronization and filters the input via the **Quantum Zeno Effect** (locking the state through constant measurement) 7\.

### 4\. Detecting "Topological Anomalies" (The Unplugged Switch)

Finally, the SBE looks for **Non-Local Divergences**—instances where an effect occurs without a mapped causal path.

* **The Exploit:** An attack might try to insert data into a database or force a logic gate execution without a valid API call chain (a "shortcut").  
* **The Detection:** The **Cartographer** and **Symmetry Hunter** compare the "Map" (code dependencies) against the "Territory" (physical telemetry). If data appears without a corresponding "wire" (code path), it is flagged as a **"Symmetry Violation"** or "Magic Gap" 8, 9\.

### Summary of Defense

When the SBE analyzes a prompt or agent thought, it runs a physics-based audit:

1. **Map:** Convert input to vector $\\vec{v}\_{input}$ on the Bloch Sphere 10\.  
2. **Measure:** Calculate $M\_{gap}$ (Is it a Magic State?) and Distance (Is it a Drift?) 4, 5\.  
3. **Action:** If the rotation violates the **Noether Limit** (conservation of meaning) or creates a **Topological Anomaly**, the **Cognition Defender** blocks the update and resets the agent to its last coherent state 11\.

