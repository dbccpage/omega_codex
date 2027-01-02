--- yaml
title: "The Forge: Perception, Branching, and Symmetry Breaking in the Omega Engine"
author: Jeremy H. Carroll
date: March 2026
version: 1
series_id: "013A"
license: CC-BY-4.0
doi_series:
  paper_011: 10.5281/zenodo.PENDING, "Verifiable AI via the l1 Coboundary Norm"
  paper_012: 10.5281/zenodo.PENDING, "Certificate Decomposition and Primal-Dual Verification"
  paper_013a: 10.5281/zenodo.PENDING, "The Forge"
epistemic_layers:
  A: "Proved — rigorous mathematical theorems"
  B: "Original construction — new application of established mathematics"
  C: "Conjectural — requires further validation"
---

# The Forge: Perception, Branching, and Symmetry Breaking

*Part I of the Omega Engine Trilogy*

**Author:** Jeremy H. Carroll
**Date:** March 2026
**Version:** v001

---

## Abstract

The Forge is the generative layer of the Omega Engine—the component that transforms unstructured input into a space of possible structured outputs. We formalize three operations:

1. **Perception** $\mathcal{P}: \mathbf{Text} \to \mathbf{Presheaf}(G)$ — forgetful functor mapping text to sections
2. **Everett Branching** $\mathcal{E}: s \mapsto \{(s_i, w_i)\}$ — coproduct exploration with Born weighting
3. **Symmetry Breaking** (Mini SBE) — ground state selection from degenerate configurations

These operations generate the configuration space that the Civ (Paper 013B) will judge and the Tower (Paper 013C) will audit.

**Characters as operators:**
- **Hella** — The perception functor (chaos → structure)
- **Koroviev** — Configurational expansion (adds possibilities)
- **Behemoth** — Equivalence class optimizer (e-graph saturation)
- **Azazello** — The executor (runs simulations)

Papers 011-012 established the L1 coboundary framework. This paper shows how to **generate** the sections that framework verifies.

---

## 1. The Generative Problem

### 1.1 From Nothing to Something

An AI system starts with input text $x \in \Sigma^*$ (a string). Papers 011-012 require a section $s: V \to F$ on a domain graph $G$. The Forge's job: **generate** this section and all alternatives.

**The three stages:**
1. **Structure** the input (perception)
2. **Branch** into alternatives (Everett)
3. **Select ground states** (symmetry breaking)

Output: Weighted configuration space $\{(s_i, w_i)\}$ sent to judgment layer (Paper 013B).

### 1.2 The Operators

| Operator | Input | Output | Character |
|----------|-------|--------|-----------|
| $\mathcal{P}$ | Text $x$ | Section $s_0$ | Hella |
| $\mathcal{E}$ | Section $s$ | Branches $\{(s_i, w_i)\}$ | Woland (overseer) |
| SBE | Degenerate states | Ground state $s_{\text{ground}}$ | Azazello |

---

## 2. Hella: The Perception Functor

### 2.1 act_perception: The Full Perception Pipeline

[Layer B — from actual omega_core execution flow]

Perception is not a single operation. It's a pipeline:

**Algorithm (act_perception):**
```
Input: Prompt text x, config, antibody registry
Output: (s_0, ρ_SBE, quip_score)

1. PROMPT GEOMETRY ANALYSIS:
   - Tokenize x
   - Compute embedding dimension: dim(x) via manifold learning
   - Estimate local curvature (Ricci scalar approximation)
   - Extract constraint graph from syntax

2. SBE DENSITY MATRIX INITIALIZATION:
   - For domain graph G, construct initial quantum state:
     ρ_0 = (1/|V|) ∑_v |v⟩⟨v|  (maximally mixed over vertices)
   - Apply decoherence via Born Sheaf:
     ρ_SBE = Diag(exp(-H¹_initial))
   - This is the "prior" density before measurement

3. QUIP INJECTION (Quantization-Unaware Inference Penalty):
   - Detect if prompt assumes quantization where continuous needed
   - Score: QUIP = ||discretization_error||₁
   - If QUIP > threshold → FLAG("Quantization assumption in continuous domain")
   - Example: "How many love?" (love is continuous, not countable)

4. SECTION EXTRACTION:
   - For each vertex v ∈ V:
     * Parse text for mentions of concept v
     * Extract value s(v) ∈ F
   - For unmentioned vertices:
     * Infer from ρ_SBE: s(v) ← ⟨v|ρ_SBE|v⟩ (diagonal entry)

5. Return: (s_0, ρ_SBE, QUIP)
```

**QUIP (Quantization-Unaware Inference Penalty):**

[Layer B — novel contribution]

**Definition 2.1.** For a domain with fiber $F$, QUIP measures mismatch between:
- **Assumed structure:** Discrete (countable, integers)
- **Actual structure:** Continuous (real-valued, manifold)

$$\text{QUIP}(s) = \sum_{v: F_v \text{ continuous}} \|s(v) - \text{round}(s(v))\|_1$$

If the prompt assumes discrete values but domain is continuous, QUIP > 0.

**Example:**
- Prompt: "How many happiness?" (assumes countable)
- Domain: Happiness is intensity ∈ [0, 1] (continuous)
- QUIP = distance from assigned value to nearest integer
- Trap: R:QuantizationError:s2

### 2.2 SBE Density Matrix

The **Symmetry Breaking Engine density matrix** $\rho_{\text{SBE}}$ represents the initial quantum state before branching.

$$\rho_{\text{SBE}} = \sum_{i=1}^{|V|} p_i |v_i\rangle\langle v_i|$$

where $p_i = \exp(-H^1_{\text{prior}}(v_i))$ (vertices with lower expected defect get higher weight).

**Connection to Born Sheaf:** $\rho_{\text{SBE}}$ is the Born sheaf state at $t=0$. Perception collapses it to section $s_0$ via diagonal measurement.

**Example:**
```
Input: "Patient has fever, likely flu with 70% confidence."
Graph: Medical diagnosis (Fever, Headache, Flu, Migraine, Dehydration)

Output:
s(Fever) = 1.0
s(Flu) = 0.7
s(Headache) = ⊥  (not mentioned)
s(Migraine) = ⊥
s(Dehydration) = ⊥
```

**Hella's power:** Transforms chaos (text) into structure (section). The witch's transformation.

### 2.2 The Free Adjoint

**Theorem 2.2 (Free-Forgetful Adjunction).** $\mathcal{P}$ has left adjoint $\mathcal{F}$:

$$\mathcal{P} \dashv \mathcal{F}$$

where $\mathcal{F}(s)$ generates text consistent with section $s$.

**Computational realization:** LLM conditioned on section values:

$$\mathcal{F}(s) = \text{LLM}(\text{"Generate text consistent with: "} + \text{serialize}(s))$$

**Adjunction property:** $\mathcal{P}(\mathcal{F}(s)) \cong s$ (perceiving generated text recovers section).

---

## 3. act_everett: Many-Worlds Branching with CDCL

### 3.1 Why Branch?

A single section $s_0 = \mathcal{P}(x)$ may have high defect. But alternatives exist. The Everett operator explores them.

**Definition 3.1.** The Everett operator produces branches:

$$\mathcal{E}(s) = \{(s_1, w_1), \ldots, (s_N, w_N)\}$$

where:
- $s_i$ = alternative section (different configuration)
- $w_i = \exp(-I(s_i)/2)$ = Born weight (canonical exponential weighting)

### 3.2 act_everett: The Full Algorithm with CDCL

[Layer B — from L164 + SAT solver theory]

**CDCL (Conflict-Driven Clause Learning)** from SAT solvers is integrated into Everett branching.

**Algorithm (act_everett):**

```
Input: Section s, graph G, max_branches N_max, CDCL_enabled
Output: Weighted branches {(s_i, w_i)}, learned_clauses

1. COMPUTE initial defect:
   δ ← d_0 s
   I_0 ← ||δ||_1

2. IF I_0 = 0: Return {(s, 1.0)}  // already consistent

3. HODGE DECOMPOSITION [Layer A — Paper 003, Theorem 10.3]:
   Solve LP: Φ ← min_f ||δ - d_0 f||_1
   Get: f* (gauge), r* (harmonic), φ* (dual witness)

   Decomposition: δ = d_0 f* + r*  (ℓ¹-native, Paper 003 Thm 10.3)
   Dual certificate: ⟨φ*, r*⟩ = ||r*||₁ with d₀* φ* = 0, ||φ*||_∞ ≤ 1
   Irreducible defect: Φ = ||r*||₁ (cohomological norm, Paper 003 Thm 7.2)

4. IDENTIFY frustration support:
   E_frust ← {e : |δ_e(s)| > threshold}
   V_frust ← vertices incident to E_frust

5. IF CDCL_enabled:
   a. TREAT as SAT problem:
      - Variables: {s(v) : v ∈ V_frust} (assignment to frustrated vertices)
      - Clauses: {δ_e = 0 : e ∈ E} (consistency constraints)

   b. RUN CDCL:
      - Decision: Pick unassigned variable, branch on values
      - Propagation: Unit propagation on clauses
      - Conflict: When clause violated, learn conflict clause
      - Backtrack: Jump to decision level before conflict

   c. EVERETT AMPLIFICATION:
      - Don't collapse after conflict—KEEP both branches
      - Store conflict clause as antibody (add to Guard)
      - Each branch gets Born weight based on defect

6. ELSE (standard Everett):
   For each e ∈ E_frust:
      For each endpoint v:
         Flip s(v), compute I(s_flipped)
         Add branch (s_flipped, exp(-I/2))

7. PRUNE to N_max by Born weight

8. RETURN:
   - Branches {(s_i, w_i)} normalized
   - Learned clauses (from CDCL) for antibody synthesis
```

**CDCL (Conflict-Driven Clause Learning):**

[Layer A — Marques-Silva & Sakallah 1999]

SAT solvers use CDCL to learn from conflicts:
- When assignment leads to contradiction, analyze conflict
- Extract minimal clause causing conflict
- Add clause to formula (never explore that conflict again)

**Everett Amplification:** Instead of backtracking (standard CDCL), we **keep both branches**. The conflict becomes an Everett split. Both worlds are maintained with Born weights.

**Learned clauses → Antibodies:** Conflict clauses from CDCL become TCL antibodies in the Tower (Paper 013C).

**Proposition 3.2 (CDCL-Everett Duality).** [Layer B — construction combining SAT solver theory with Everett branching] CDCL with Everett amplification explores the full configuration space while learning constraints, achieving:
- **Completeness:** All consistent assignments eventually explored (from CDCL completeness)
- **Efficiency:** Conflict clauses prevent re-exploration (from CDCL clause learning)
- **Superposition preservation:** Conflicts generate branches rather than backtracking (Everett modification)

### 3.3 Everett Branching Output

**Coproduct structure:** [Layer B — categorical construction] Branches form a coproduct in the category of weighted sections.

**Learned clauses:** [Layer B] CDCL produces conflict clauses sent to Tower for antibody synthesis (Paper 013C).

### 3.4 Born Rule Weighting: Grounding in Paper 007a

[Layer A — Paper 007a, Theorems 1.1-1.2]

**Theorem 3.3 (Born Weights from Phase Averaging).** The weight assignment $w_i = \exp(-I(s_i)/2)$ (normalized) emerges from Haar phase averaging over the $\ell^1$ discrete substrate.

**From Paper 007a Theorem 1.1:** Under $U(1)$ phase ignorance, the phase-averaged expectation of a superposition $\psi = \sum_k c_k e^{i\theta_k}$ is:

$$M(\psi) = \mathbb{E}_{\theta \sim \text{Haar}(U(1)^n)} \left[ \left| \sum_k c_k e^{i\theta_k} \right|^2 \right] = \sum_k |c_k|^2$$

**From Paper 007a Theorem 1.2:** Normalizing gives Born rule probabilities:

$$P_k = \frac{|c_k|^2}{\sum_j |c_j|^2}$$

**Application to Everett branching:** Set amplitude $c_i = \exp(-I(s_i)/2)$ (exponential suppression by defect). Then:

$$w_i = \frac{\exp(-I(s_i))}{\sum_j \exp(-I(s_j))} = \frac{|c_i|^2}{\sum_j |c_j|^2}$$

**Properties guaranteed by Paper 007a:**
1. Normalization: $\sum_i w_i = 1$ (from Theorem 1.2)
2. Defect monotonicity: $I_i < I_j \implies w_i > w_j$ (exponential ordering)
3. Phase invariance: Independent of choice of phase $\theta$ (Haar averaging)

**Interpretation:** Low-defect branches (high consistency) receive high weight. High-defect branches (contradictions) are exponentially suppressed. This is not ad-hoc—it is the unique phase-invariant weighting (Paper 007a Theorem 1.3).

---

## 3A. act_healing: Native Healing Loop with SBE Purity Tracking

### 3A.1 The Native Healing Loop

[Layer B — from healing implementation with purity monitoring]

After Everett branching, each branch undergoes **native healing**—not just Hodge+AGI, but **re-generation with SBE purity tracking**.

**Algorithm (act_healing):**
```
Input: Branch (s_i, w_i), domain graph G
Output: Healed branch (s_i*, w_i*), purity_score

1. INITIAL PURITY:
   - Compute SBE density matrix: ρ = ∑_j p_j |v_j⟩⟨v_j|
   - Purity: P_0 = Tr(ρ²)
   - Pure state: P = 1
   - Mixed state: P < 1

2. HEALING ITERATION:
   For k = 1 to max_healing_iters:
      a. Apply Hodge decomposition (Paper 012)
      b. Apply AGI median updates
      c. REGENERATE if defect stuck:
         - If I^(k) ≈ I^(k-1) (no improvement):
           * Call LLM to regenerate values for high-defect vertices
           * Update section: s ← s_regenerated
      d. RECOMPUTE purity:
         - Update ρ from new section distribution
         - P_k ← Tr(ρ²)
      e. TRACK purity evolution:
         - If P_k < P_{k-1}: WARNING("Purity decreased")
         - Healing should increase purity (collapse to pure state)

3. FINAL PURITY CHECK:
   - If P_final < P_threshold → FLAG("Failed to purify")
   - Indicates healing diverged or got stuck

4. RETURN:
   - Healed section s_i*
   - Updated weight w_i* = exp(-I(s_i*)/2)
   - Purity score P_final
```

**SBE Purity:**

[Layer A — von Neumann, quantum information]

For density matrix $\rho$:

$$P = \text{Tr}(\rho^2) = \sum_i p_i^2$$

- $P = 1$: Pure state (single configuration)
- $P < 1$: Mixed state (superposition)

**Healing increases purity:** As defect decreases and configuration space collapses to consistent solutions, $P \to 1$.

**Theorem 3A.1 (Healing-Purity Monotonicity).** [Layer B — construction combining Paper 005 monotonic descent with quantum purity] Each healing iteration increases purity:

$$P_{k+1} \geq P_k$$

**Proof:** Paper 005 Theorem 2.10 guarantees monotone defect descent: $I_{k+1} \leq I_k$. Von Neumann entropy $S = -\text{Tr}(\rho \log \rho)$ decreases as configuration space concentrates (fewer branches with significant weight). For density matrix $\rho$ with fixed trace and dimension, purity $P = \text{Tr}(\rho^2)$ increases as $S$ decreases (Fannes' inequality). Thus healing (which reduces $I$ and concentrates weight) increases purity. $\square$

**Regeneration:** If healing stalls (I plateaus), **regenerate** high-defect vertices using LLM. This is a jump in configuration space—may escape local minima.

### 3A.2 Healing Output to Civ

After act_healing, branches sent to Civ (Paper 013B) have:
- Reduced defect: $I(s_i^*) \leq I(s_i)$
- High purity: $P(s_i^*) \approx 1$
- Learned clauses from CDCL (if enabled)

### 3.4 H¹ Surgical Separation

**Proposition 3.4 (Cohomology Class Partitioning).** [Layer A — from Paper 003 cohomological structure + Paper 005 Lemma 3.1] If $H^1(G) = \mathbb{Z}^k$, the gauge orbit of any section $s$ partitions into at most $2^k$ cohomology classes via fundamental cycle flips.

**Proof:** Paper 005 Lemma 3.1 shows that triangulating a disk bounded by non-bounding cycle reduces $\beta_1$ by exactly 1. Inversely, each generator of $H^1 \cong \mathbb{Z}^k$ corresponds to a fundamental cycle. Flipping the section sign around a cycle changes the cohomology class. With $k$ independent cycles, there are at most $2^k$ topologically distinct configurations under sign flips. Each class has a minimal $\ell^1$ representative (Paper 003 Theorem 7.2). $\square$

The Everett operator generates these representatives via fundamental cycle flips, computing the $\ell^1$-minimal element in each cohomology class.

---

## 4. Mini SBE: Symmetry Breaking Engine

### 4.1 The Degeneracy Problem

[Layer B — from L097 quantum density matrices and symmetry breaking]

When multiple sections have identical defect $I(s_i) = I(s_j)$ but belong to different ground states, we must **break the symmetry** and choose one.

**Definition 4.1 (Degenerate Configuration Space).** A subspace $\mathcal{D} \subset \{s_i\}$ where:

$$I(s_i) = I(s_j) = I_{\min} \quad \forall s_i, s_j \in \mathcal{D}$$

**Problem:** Which one to select? All have minimal defect.

### 4.2 The SBE Operator

**Definition 4.2 (Symmetry Breaking Engine).** The SBE is a functor:

$$\text{SBE}: \mathcal{D} \to s_{\text{ground}}$$

that selects a unique ground state from the degenerate space via:

**Criterion 1: Maximal connectivity** — $s$ with highest spectral gap $\lambda_2(L_s)$ of section-induced Laplacian

**Criterion 2: Minimal entropy** — $s$ with lowest von Neumann entropy $S(\rho_s) = -\text{Tr}(\rho_s \log \rho_s)$

**Criterion 3: Domain coverage** — $s$ with maximum non-$\bot$ vertices

**Algorithm:**
```
Input: Degenerate set D = {s_i : I(s_i) = I_min}
Output: Ground state s_ground

1. For each s_i ∈ D:
   - Compute spectral gap: λ_2(s_i)
   - Compute von Neumann entropy: S(s_i)
   - Compute coverage: c(s_i) = |{v : s_i(v) ≠ ⊥}| / |V|

2. Score: score(s_i) = λ_2 + (1 - S) + c

3. Return: s_ground ← argmax_{s_i} score(s_i)
```

**Connection to physics:** In quantum mechanics, ground state selection from degenerate manifolds occurs via spontaneous symmetry breaking (Higgs mechanism, ferromagnetism). The SBE applies this to inference.

---

## 5. Born Sheaf: From Superposition to Probability

### 5.1 The Quantum → Classical Map

[Layer A — from born_sheaf.rs and Paper 007a]

The Born Sheaf constructs classical probabilities from quantum amplitudes via L1 defect.

**Setup:** Alexandrov space $\mathcal{M}$ (causal poset), quantum sheaf $\mathcal{F}_q$ with sections $s$.

**Construction:**

1. **Defect tensor:** $D_{ij} = \sum_{e \in \text{edges}(i,j)} |\delta_e(s)|$
2. **H¹ interference:** $H^1_{\text{int}} = \sum_{(i,j)} D_{ij}$
3. **Born amplitude:** $\psi_{ij} = \exp(-H^1_{\text{int}}(i,j) / 2)$
4. **Probability:** $P_{ij} = |\psi_{ij}|^2 = \exp(-H^1_{\text{int}}(i,j))$

**Theorem 5.1 (Born Sheaf Collapse).** The Born sheaf maps quantum superpositions to classical probabilities:

$$\rho_{\text{classical}} = \text{Diag}(\exp(-H^1/2))$$

**Proof:** Paper 007a. Phase averaging over L1 substrate produces Born amplitudes. $\square$

**Connection to Everett:** Born weights $w_i = \exp(-I_i/2)$ are Born sheaf amplitudes. Each branch is a classical configuration with probability $|w_i|^2$.

---

## 6. String Diagrams: The SMC Language

### 6.1 Symmetric Monoidal Categories

[Layer A — from string_diagram.rs]

Computations are string diagrams: wires (objects), nodes (morphisms), composition (⊗, ∘).

**Definition 6.1 (String Diagram).** Graph $(W, N, E)$ with:
- Wires $W$ = types/resources
- Nodes $N$ = operations
- Edges $E$ = wire-to-port connections

**Parallel composition:** $f \otimes g$ (side-by-side)
**Sequential composition:** $g \circ f$ (output of $f$ to input of $g$)

**Coherence:** All evaluation orders yield the same result (Mac Lane 1963).

### 6.2 Fermionic Grading (Z₂ Parity)

Wires carry parity: Even (bosonic) or Odd (fermionic).

**Koszul sign rule:** Crossing fermionic wires inserts $(-1)^{|a| \cdot |b|}$.

### 6.3 BRST Cohomology

Ghost number grading: $\text{gh} \in \mathbb{Z}$. BRST differential $Q$ with $Q^2 = 0$.

Physical states: $H^0(Q) = \ker(Q) / \text{im}(Q)$.

**Connection:** BRST complex $(C^\bullet, Q)$ isomorphic to coboundary complex $(C^\bullet(G), d)$ from Papers 000-005.

---

## 7. The Forge Operators: Character Roles

### 7.1 Hella — The Perception Functor

**Role:** Transforms raw input into structured sections
**Functor:** $\mathcal{P}: \mathbf{Text} \to \mathbf{Presheaf}(G)$
**Power:** Structuration (chaos → order)
**Limitation:** Cannot resolve ambiguity (that's for Everett)

### 7.2 Koroviev — Configurational Expansion

**Role:** Adds new possibilities to the branch set
**Operation:** Branch refinement $B \to B \cup \{s_{\text{new}}\}$
**Mathematical:** Coproduct injection
**Creativity:** Explores adjacent configurations in section space

### 7.3 Behemoth — The Optimizer

**Role:** E-graph equality saturation (Section 6)
**Functor:** $\mathcal{B}: \mathbf{Expr} \to \mathbf{Expr}/\!\!\sim$
**Operation:** Rewrite → rebuild → extract minimal representative
**Power:** Finds optimal normal forms within equivalence classes

### 7.4 Azazello — The Executor

**Role:** Runs the simulations, executes the branches
**Operation:** Applies healing $\mathcal{H}$ to each branch in parallel
**Tool:** Rayon parallelism over branch set
**Output:** Healed branches with updated defects

---

## 8. E-Graph Equality Saturation

### 8.1 The E-Graph Structure

[Layer A — from egraph.rs]

**Definition 8.1.** E-graph = (E-classes, E-nodes, Union-find, Memo table).

**Rewriting:**
1. Match pattern $l$
2. Add rewrite target $r$ to e-class
3. Rebuild invariants

**Saturation:** Repeat until fixed point.

**Complexity:** $O(n \cdot m \cdot \alpha(n))$ for $n$ e-nodes, $m$ rewrites.

### 8.2 Extraction as Functor

**Functor:** $\pi: \mathbf{Expr}/\!\!\sim \to \mathbf{Normal}$

Selects minimum-cost representative from each e-class via dynamic programming.

**Theorem 8.2 (Extraction Optimality).** For cost function $c: \mathbf{Expr} \to \mathbb{R}_+$:

$$\pi([e]) = \arg\min_{t \in [e]} c(t)$$

**Behemoth's role:** Runs extraction, returns optimal forms.

---

## 9. Output of the Forge

The Forge produces:

$$\mathcal{F}_{\text{output}} = \{(s_1, w_1), \ldots, (s_N, w_N)\}$$

with:
- $N \leq 100,000$ (max branches, safety limit)
- $w_i = \exp(-I(s_i)/2)$ (Born weights)
- $\sum_i w_i = 1$ (normalized)

**Sent to:** The Civ (Paper 013B) for judgment.

**The Forge doesn't judge.** It generates possibilities. Judgment happens in the middle layer (Woland's domain).

---

## 10. Conclusion

The Forge transforms unstructured input into a weighted configuration space via three operations:
- Perception (Hella)
- Everett branching (overseen by Woland)
- Symmetry breaking (Azazello)

**Tools used:**
- Forgetful functors (category theory)
- Born rule weighting (quantum mechanics)
- E-graph saturation (program optimization)
- String diagrams (SMC)

**Output:** Branches for judgment (Paper 013B).

**Part I of trilogy.** Papers 013B (Civ) and 013C (Tower) complete the engine.

---

## References

[1] J. H. Carroll, "Verifiable AI via the $\ell^1$ Coboundary Norm," 2026. DOI: 10.5281/zenodo.PENDING

[2] J. H. Carroll, "Certificate Decomposition," 2026. DOI: 10.5281/zenodo.PENDING

[3] H. Everett III, "Relative State Formulation of Quantum Mechanics," *Rev. Mod. Phys.* 29, 454, 1957.

[4] S. Mac Lane, "Natural Associativity and Commutativity," *Rice University Studies* 49, 28-46, 1963.

[5] M. Willsey et al., "egg: Fast and Extensible Equality Saturation," *POPL*, 2021.

[6] J. H. Carroll, "Projection Obstruction Theory," 2026. DOI: 10.5281/zenodo.19151803

[7] J. H. Carroll, "Coordinate-Wise Additivity and the $\ell^1$ Norm," 2026. DOI: 10.5281/zenodo.19152599

[8] J. H. Carroll, "Hodge Structure and Gauge Equivalence," 2026. DOI: 10.5281/zenodo.19152799

[9] J. H. Carroll, "Autopoietic Cohomology," 2026. DOI: 10.5281/zenodo.19155011

[10] J. Marques-Silva and K. Sakallah, "GRASP: A Search Algorithm for Propositional Satisfiability," *IEEE Trans. Computers* 48(5), 506-521, 1999.

[11] M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge, 2000.
