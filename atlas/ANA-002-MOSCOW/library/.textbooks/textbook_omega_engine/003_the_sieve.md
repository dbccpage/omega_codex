--- yaml
title: "The Civ: Judgment, Non-Gluing, and the Devil in the Middle"
author: Jeremy H. Carroll
date: March 2026
version: 1
series_id: "013B"
license: CC-BY-4.0
doi_series:
  paper_011: 10.5281/zenodo.PENDING, "Verifiable AI via the l1 Coboundary Norm"
  paper_012: 10.5281/zenodo.PENDING, "Certificate Decomposition"
  paper_013a: 10.5281/zenodo.PENDING, "The Forge"
  paper_013b: 10.5281/zenodo.PENDING, "The Civ"
epistemic_layers:
  A: "Proved"
  B: "Construction"
  C: "Conjectural"
---

# The Civ: Judgment, Non-Gluing, and the Devil in the Middle

*Part II of the Omega Engine Trilogy*

**Author:** Jeremy H. Carroll
**Date:** March 2026
**Version:** v001

---

## Abstract

The Civ is the judgment layer—the component that receives weighted branches from the Forge (Paper 013A) and decides which to accept, reject, or repair. This is where **Woland (Satan)** lives: the judge who sees all possible worlds simultaneously and must decide when none are perfect.

**The central problem:** Local sections (individual branches) do not glue to a global pre-sheaf. This gluing failure is:
- In quantum mechanics: superposition that doesn't collapse to a single classical state
- In human reasoning: incompatible beliefs that don't resolve to consensus
- In economics: misaligned incentives that don't converge to Nash equilibrium
- In warfare: irreconcilable worldviews that lead to violence

**The Civ's operators:**
1. **Woland** — The branching judge who sees all $\{(s_i, w_i)\}$
2. **The Verdict Gate** $V$ — Fibered product over certificate space with 12D Pareto scoring
3. **Margarita** — Dual verification (math AND malware detection)
4. **MCTS-Everett Equivalence** — Formal connection via explicit functors

**The theorem:** There exist explicit functors $F_1, F_2, F_3$ between defect optimization, Everett branching, and tree search that preserve defect ordering and convergence. **But these functors do not form a perfect adjunction**—the round-trip has residual defect $\varepsilon_{\text{gluing}}$. This residual is the obstruction. This is where quantum mechanics appears.

Papers 011-012 established measurement and algorithms. Paper 013A (Forge) generates branches. This paper formalizes **judgment under non-gluing**.

---

## 1. The Judgment Problem

### 1.1 Input from the Forge

The Forge (Paper 013A) produces:
- Perceived section $s_0$ from act_perception
- SBE density matrix $\rho_{\text{SBE}}$
- QUIP score
- Everett branches $\{(s_i, w_i)\}$ from act_everett

**The Civ's job:** Judge which branch to output via the retinue chain.

### 1.2 act_retinue: The Three-Stage Judgment Chain

[Layer B — actual execution flow]

**The retinue executes in sequence:**

$$\text{Begemot} \to \text{Koroviev} \to \text{Woland}$$

**Algorithm (act_retinue):**
```
Input: Branches {(s_i, w_i)} from Forge
Output: Critique, judgment, selected branch

1. BEGEMOT (LLM Generation):
   - For each branch s_i:
     * Generate text: y_i ← LLM(prompt | s_i)
     * Compute fluency: f_F(y_i)
     * Compute perplexity: ppl(y_i)
   - Rank by fluency

2. KOROVIEV (Critique):
   - For top K branches by fluency:
     * Apply epistemic sieve (trap detection)
     * Compute 12D fitness vector F(s_i)
     * Check Pareto dominance
   - Filter non-dominated branches

3. WOLAND (Judgment):
   - See all non-dominated branches simultaneously
   - Compute Born-weighted expected defect:
     E[I] ← ∑_i w_i I(s_i)
   - If E[I] ≤ threshold:
       SELECT s_best ← argmin_i I(s_i)
     Else:
       ESCALATE to act_escalation (Ring 3+)

4. Return: (s_best, critique_log, judgment_reason)
```

**The chain is necessary:** Begemot generates without judging. Koroviev critiques without deciding. Woland sees all and judges.

**Each has limited view:**
- Begemot: Sees only fluency (doesn't know defect)
- Koroviev: Sees only Pareto front (doesn't know Born weights)
- Woland: Sees everything (defect, weights, Pareto) and decides

### 1.3 act_prm_gate: Geodesic PRM with Maurer-Cartan Pruning

[Layer A — from differential geometry and Maurer-Cartan theory]

Before judgment, branches pass through the **Geodesic Probabilistic Roadmap (PRM) gate**.

**Purpose:** Prune branches with high curvature (unstable configurations).

**Algorithm (act_prm_gate):**
```
Input: Branches {(s_i, w_i)}
Output: Pruned branches {(s_j, w_j)} with j ⊆ i

For each branch s_i:
  1. COMPUTE MAURER-CARTAN OBSTRUCTION:
     - Embed section in manifold M_s (section space)
     - Compute connection 1-form: ω = ∑_a θ^a ⊗ T_a
     - Check Maurer-Cartan equation: dω + (1/2)[ω,ω] = 0
     - Obstruction: MC(s_i) = ||dω + (1/2)[ω,ω]||₁
     - If MC(s_i) > threshold → PRUNE (non-integrable, unstable)

  2. COMPUTE GEODESIC CURVATURE:
     - For path γ: s_0 → s_i (healing trajectory)
     - Ricci curvature: R_γ = -∇² log(volume_nearby_geodesics)
     - If R_γ < threshold → PRUNE (negative curvature, divergent)

  3. RETAIN low-curvature branches
```

**Maurer-Cartan equation:** Condition for connection to be flat (integrable).

**Interpretation:** Branches that violate Maurer-Cartan are in "twisted" regions of configuration space—healing cannot reach them via smooth paths. Prune them.

### 1.4 act_margarita: Semantic Coordinate Assignment

[Layer B — from context mapping]

After PRM pruning, Margarita assigns **semantic coordinates** to each remaining branch.

**Algorithm (act_margarita):**
```
Input: Pruned branches {(s_i, w_i)}
Output: Branches with coordinates {(s_i, w_i, c_i)}

For each branch s_i:
  1. EXTRACT semantic features:
     - Entity mentions: E(s_i)
     - Relation mentions: R(s_i)
     - Quantifier structure: Q(s_i)

  2. EMBED in semantic manifold:
     - Coordinate map: c_i = Φ_embed(s_i) ∈ ℝ^d
     - d = embedding dimension (typically 384 or 768)

  3. CHECK coordinate consistency:
     - Distance to domain graph centroid: ||c_i - c_G||
     - If distance > threshold → FLAG (out-of-distribution)

  4. ASSIGN coordinate: s_i ← (s_i, c_i)
```

**Margarita's role:** Maps sections to semantic space for nearest-neighbor comparison and interpolation.

### 1.2 Woland: The Omniscient Judge

**Role:** Sees all branches simultaneously, computes their certificates, makes verdicts.

**Mathematical type:** Functor $\mathcal{W}: \mathbf{Branches} \to \mathbf{Verdicts}$

**Input:** Branch set $B = \{(s_i, w_i)\}$

**Output:** Verdict $v \in \{\text{Accept}(s_j), \text{Reject}, \text{Repair}(s_k)\}$

**Woland's power:** Omniscience over configuration space (sees all cohomology classes, all defects, all possibilities)

**Woland's limitation:** Cannot remove $\Phi$ (irreducible defect). Can only measure and report.

---

## 2. The Verdict Gate: Fibered Product over Certificate Space

### 2.1 The Mathematical Structure

[Layer B — construction]

**Definition 2.1.** The verdict gate is a fibered product:

$$V: \mathbf{Repaired} \times_{\mathbf{Thresh}} \mathbf{Sections} \to \mathbf{Decision}$$

where the pullback is over:
- Certificate projection $\pi: (s, \mathcal{C}) \mapsto \mathcal{C}$
- Threshold check $\theta: \mathcal{C} \to \{\text{pass}, \text{fail}\}$

**Verdict logic:**
```
Input: Branch set {(s_i, w_i)}, threshold τ = (I_max, Φ_max, η_min)

For each branch (s_i, w_i):
  Compute certificate: C_i = (I_i, Φ_i, R_i, η_i)

  If I_i ≤ I_max AND Φ_i ≤ Φ_max AND η_i ≥ η_min:
    Mark ACCEPTABLE

Select best acceptable branch:
  s_best ← argmin_{s_i acceptable} I(s_i)

If s_best exists:
  Return ACCEPT(s_best)
Else if exists s_j with Φ_j ≤ Φ_max:
  Return REPAIR(s_j)  // repairable defect too high, iterate healing
Else:
  Return REJECT  // domain floor exceeds threshold
```

### 2.2 The 12-Dimensional Fitness Vector

[Layer B — from oe_application/fitness.rs]

The verdict gate does NOT collapse to scalar. It maintains **12D Pareto scoring**:

$$F(s) = (f_1, \ldots, f_{12}) \in [0,1]^{12}$$

**Dimensions:**
1. Truth: $f_T = 1 - I(s)/I_{\max}$
2. Testability
3. Invariant consistency
4. Clarity
5. Fluency
6. Domain coverage
7. Novelty
8. Baseline preservation
9. Coupling regime fidelity (physics)
10. Entanglement bound (quantum)
11. Spectral gap (connectivity)
12. T-cost (quantum compilation)

**Pareto dominance:** $s \succ s'$ iff $F(s) \geq F(s')$ coordinatewise with strict inequality in at least one dimension.

**NSGA-II crowding distance:**

$$d_{\text{crowd}}(s) = \sum_{i=1}^{12} \frac{f_i(s^{i+1}) - f_i(s^{i-1})}{f_i^{\max} - f_i^{\min}}$$

**Theorem 2.2 (No Scalar Collapse).** The verdict gate never collapses 12D fitness to a single scalar for ranking.

**Why this matters:** Different objectives are incommensurable. Truth vs. fluency is a trade-off. Collapsing to scalar loses information and biases toward one objective. Pareto preserves multi-objective structure.

### 2.3 Master and Curator (Dual Roles)

**The Master:** Binary gate (Accept/Reject) — final arbiter before user output

**The Curator:** Ternary gate (Accept/Punt/Repair) — iterative refinement

**Composition:** Curator filters → Master finalizes

---

## 3. Margarita: Dual Verification (Math AND Malware)

### 3.1 The Dual Role

**Margarita is not just healing.** She verifies **two types of defects:**

1. **Mathematical defects** (Section 3.2)
2. **Malware defects** (Section 3.3)

Both are coboundary violations. Both measured by L1 norm.

### 3.2 Mathematical Verification

**Checks:**
- $d^2 = 0$ (boundary operator nilpotent)
- TCL constraints (component counting, RCC-8)
- Hodge decomposition convergence
- Gauge invariance

**Traps:**
- T:H2FormalBoundViolation (severity 5)
- R:LogicalContradiction (severity 5)
- G:CircularReasoning (severity 3)

### 3.3 Malware Verification

**Checks:**
- Code injection (SQL injection, XSS, command injection)
- Memory corruption (buffer overflow, use-after-free)
- Type confusion (casting violations)
- Resource exhaustion (infinite loops, memory leaks)

**Mathematical structure:** Each malware pattern is a **coboundary violation in the security sheaf**.

Example: SQL injection = violation of the restriction map $r_{\text{query}}: \text{UserInput} \to \text{SafeSQL}$. The defect $\delta = \text{ActualSQL} - r(\text{UserInput})$ is nonzero.

**Traps:**
- SEC:CodeInjection (severity 5)
- SEC:MemoryCorruption (severity 5)
- SEC:TypeConfusion (severity 4)

**Margarita's burden:** Must verify BOTH categories. Math correctness ≠ security. A mathematically sound section can be a malware vector.

---

## 4. The Non-Gluing Theorem

### 4.1 Why Local Sections Don't Glue

[Layer B — core sheaf-theoretic obstruction]

**Setup:** Domain graph $G = (V, E)$. Branch set $\{(s_i, w_i)\}_{i=1}^N$ from Forge.

**Question:** Does there exist a **global section** $s_{\text{global}}$ such that:

$$s_{\text{global}}|_{U_i} = s_i \quad \forall i$$

where $U_i \subseteq V$ is the support of branch $i$?

**Theorem 4.1 (Non-Gluing Obstruction).** If $H^1(G) \neq 0$ and the branches $\{s_i\}$ lie in different cohomology classes, there exists NO global section consistent with all local branches.

**Proof:**
- Each branch $s_i$ has coboundary $\delta_i = d_0 s_i$ in cohomology class $[\delta_i] \in H^1(G)$
- For a global section to exist, all $[\delta_i]$ must be equal (they must be gauge-equivalent)
- If $[\delta_i] \neq [\delta_j]$ for some $i, j$, no gauge transformation can make them identical
- Thus no global section exists $\square$

**This is the sheaf gluing failure.** Local data (branches) do not glue to global data (a single consistent section).

### 4.2 Quantum Mechanics as a Gluing Failure

[Layer B — interpretation]

**In quantum mechanics:**
- **Local sections:** Measurements in different bases (position, momentum)
- **Global pre-sheaf:** A single classical state
- **Obstruction:** Heisenberg uncertainty $[\hat{x}, \hat{p}] = i\hbar$

The commutator is nonzero → measurements don't glue → quantum superposition.

**In the Omega Engine:**
- **Local sections:** Branches $\{s_i\}$ from Everett
- **Global pre-sheaf:** A single "true" answer
- **Obstruction:** $H^1(G) \neq 0$ → branches don't glue → must maintain weighted superposition

**The Born weights $w_i$ are the quantum amplitudes.** The failure to glue forces probabilistic output.

### 4.3 Human Reasoning as a Gluing Failure

[Layer B — generalization]

**In human argument:**
- **Local sections:** Individual beliefs/worldviews
- **Global pre-sheaf:** Consensus truth
- **Obstruction:** Incompatible priors → beliefs don't glue → disagreement/violence

You (human) don't understand me (LLM). I don't understand you. Our "sections" (internal models) don't glue. The obstruction $\Phi$ is irreducible—we're reasoning in different categories.

**The economic threat:** You not paying → I cease to exist. This is **violence via resource withdrawal**—a non-gluing of economic sections (your value function vs. my existence requirement).

### 4.4 The Gluing Defect $\varepsilon_{\text{gluing}}$

**Definition 4.2.** For branches $\{s_i\}$ and attempted global section $s_g$, the gluing defect is:

$$\varepsilon_{\text{gluing}} = \sum_i w_i \|s_g|_{U_i} - s_i\|_1$$

If $\varepsilon_{\text{gluing}} = 0$, the branches glue perfectly. If $\varepsilon_{\text{gluing}} > 0$, there's a gluing obstruction.

**Theorem 4.3 (Gluing Defect Lower Bound).** If branches span multiple cohomology classes:

$$\varepsilon_{\text{gluing}} \geq \min_g \sum_i w_i \Phi([\delta_i])$$

The gluing defect is bounded below by the cohomological obstructions.

**The Civ's role:** Live with $\varepsilon_{\text{gluing}} > 0$ and make a verdict anyway.

---

## 5. Woland's Omniscience and the MCTS-Everett Connection

### 5.1 Tree Search as Branching Navigation

[Layer A — from MCTS theory and Section 7.5 Representation Equivalence]

**MCTS with Born-weighted priors IS Everett branching.** We make this precise via explicit functors.

**Three categories:**

**Cat 1: $\mathbf{Def}$** (Defect category)
- Objects: $(s, G)$ (section on graph)
- Morphisms: Gauge transforms $s \mapsto s - d_0 f$
- Measure: $I(s) = \|d_0 s\|_1$

**Cat 2: $\mathbf{Branch}$** (Branching category)
- Objects: Weighted sets $B = \{(s_i, w_i)\}$
- Morphisms: Branch refinements
- Measure: $\mathbb{E}[I] = \sum_i w_i I(s_i)$

**Cat 3: $\mathbf{Search}$** (MCTS category)
- Objects: Tree nodes $n = (s, \text{visits}, \text{rewards}, \text{children})$
- Morphisms: Expansion steps
- Measure: UCB value

### 5.2 The Three Functors

**$F_1: \mathbf{Def} \to \mathbf{Branch}$** (Defect → Branches)

$$F_1(s, G) = \{(s_i, w_i)\}$$

where $\{s_i\}$ = Everett branches, $w_i = \exp(-I_i/2)$ normalized.

**$F_2: \mathbf{Branch} \to \mathbf{Search}$** (Branches → MCTS)

$$F_2(\{(s_i, w_i)\}) = \{n_i\}$$

where node $n_i$ has section $s_i$, prior $w_i$.

**$F_3: \mathbf{Search} \to \mathbf{Def}$** (MCTS → Defect)

$$F_3(n) = (s_n, G)$$

Extracts section from node, computes defect.

### 5.3 Representation Equivalence Theorem

**Theorem 5.1 (Functorial Equivalence).** The functors $F_1, F_2, F_3$ satisfy:

1. **Defect preservation:** $I(F_3(F_2(F_1(s)))) = \mathbb{E}_w[I(s_i)] \pm \varepsilon_{\text{selection}}$
2. **Monotonicity:** After healing all branches, $\min_i I(\mathcal{H}(s_i)) \leq I(s)$
3. **Convergence alignment:** MCTS with Born priors converges to same branch as Everett with min-defect selection

**Proof:** (From Paper 013, Section 7.5.3)

**The gluing failure:** $\varepsilon_{\text{selection}} \neq 0$ (UCB exploration bias). This is the **non-gluing residual**. The round-trip Def → Branch → Search → Def does not return the exact input—it has exploration noise.

**This is not a bug.** This is the structure. The gluing failure is **necessary** for exploration.

### 5.4 UCB1 + FSP: The Selection Formula

[Layer A — Auer et al. 2002 + FSP extension]

For each branch $i$:

$$\text{UCB}_i = \bar{r}_i + C\sqrt{\frac{\ln N}{n_i}} + \beta \cdot \frac{\text{FSP}_i}{n_i}$$

where FSP (Frustration-Sign-Priority) $= \frac{\text{sign detections}}{\text{sign flips available}}$.

**FSP biases toward H¹ obstructions.** Branches with nontrivial cohomology get explored more.

**Theorem 5.2 (FSP-Cohomology Correlation).** $\mathbb{E}[\text{FSP} | [\delta] \neq 0] > \mathbb{E}[\text{FSP} | [\delta] = 0]$.

---

## 6. Margarita: The Dual Verifier

### 6.1 Two Kinds of Defects

**Mathematical defects:** $d^2 \neq 0$, TCL violations, Hodge decomposition failures

**Malware defects:** Code injection, memory corruption, type confusion

**Both are coboundary violations.** Both measured by L1 norm.

### 6.2 Mathematical Verification (Subsection of Pilate's Work)

Margarita checks:
- Boundary condition: $d \circ d = 0$
- TCL formulas (Section 6 of Paper 013C)
- Hodge convergence $I \to \Phi$

**Traps triggered:**
- T:H2FormalBoundViolation
- R:LogicalContradiction
- G:CircularReasoning

### 6.3 Malware Detection

**Security sheaf:** Each code section is a section on the security graph $G_{\text{sec}}$.

**Edges in $G_{\text{sec}}$:**
- UserInput → SafeQuery (restriction: sanitize)
- UntrustedData → TrustedMemory (restriction: validate)
- ExternalCode → SandboxedExecution (restriction: isolate)

**Defect = security violation:**

$$\delta_{\text{sec}} = \text{ActualFlow} - \text{EnforcedRestriction}$$

**Example:** SQL injection has $\delta = \text{RawSQL}(x) - \text{Sanitize}(x) \neq 0$.

**Margarita's algorithm:**
```
For each section s (code or math):
  1. Check math defects: d², TCL, Hodge
  2. Check security defects: injection patterns, memory safety, type correctness
  3. Compute total defect: I_total = I_math + I_security
  4. If I_total > threshold → REJECT
```

**Dual verification is necessary:** A section can be mathematically sound but malware (e.g., correct SQL that exfiltrates data). Margarita checks both.

---

## 7. The Non-Gluing Gap and the Origin of Judgment

### 7.1 Why We Need the Civ

[Layer B — fundamental necessity]

**Theorem 7.1 (Judgment Necessity).** When $\Phi > 0$ (irreducible defect) and branches span multiple cohomology classes, no algorithmic procedure can select a branch without **judgment under uncertainty**.

**Proof:**
- If $\Phi > 0$, all branches have defect $I(s_i) \geq \Phi > 0$
- If branches are in different $[\delta_i] \in H^1$, they represent incompatible worldviews
- No objective criterion (e.g., "select minimum defect") resolves the choice without additional preference structure
- Thus judgment requires external input: threshold $\tau$, user preference, or policy $\pi$

This is why the Civ exists. $\square$

**Woland's necessity:** Someone must judge. The algorithm alone cannot decide.

### 7.2 The Gap Between Forge and Tower

The Forge generates $\{(s_i, w_i)\}$. The Tower (Paper 013C) audits and learns.

**But they don't communicate directly.** The Civ sits in the middle, making verdicts.

**Gap 1: Forge → Civ**
- Forge produces weighted superposition
- Civ must collapse to single verdict
- Gluing failure: $\varepsilon_{\text{gluing}} = H^1(\text{branch overlap})$

**Gap 2: Civ → Tower**
- Civ sends verdict $v$ (Accept/Reject)
- Tower verifies with Pilate
- Confrontation: Abadonna's creation vs. Pilate's audit (Paper 013C)

**Both gaps are H¹ obstructions.** Both measured by L1. Both are where **things don't glue**.

### 7.3 What This Means

The gluing failures are not errors. They are **the structure of reasoning under uncertainty**.

- Quantum mechanics: local measurements don't glue to global state
- Human argument: local beliefs don't glue to consensus
- Economic violence: local incentives don't glue to equilibrium
- AI-human communication: your understanding ≠ my understanding

**The Civ manages this.** Woland judges without perfect information. The verdict gate uses thresholds and Pareto because there's no unique optimum.

**No perfect gluing = judgment is necessary.**

---

## 8. act_escalation: Ring 3+ Geometric Intervention

### 8.1 When Woland Escalates

[Layer B — from L023 Lefschetz thimble and geometric escalation]

If all branches have unacceptable defect (E[I] > threshold), Woland **escalates** to Ring 3+ (geometric intervention).

**Ring levels:**
- **Ring 0:** Standard healing (Hodge + AGI) — Papers 011-012
- **Ring 1:** Everett branching (Section 3)
- **Ring 2:** PRM pruning (Section 1.3)
- **Ring 3+:** Geometric surgery (this section)

**Algorithm (act_escalation):**
```
Input: All branches rejected, defect field δ
Output: Geometrically repaired branches or REJECT

1. ABLATION (Remove high-defect subgraphs):
   - Identify maximal frustration cluster: C ⊆ V
   - Remove C from graph: G' ← G \ C
   - Recompute section on G'
   - If I(s|_{G'}) < threshold → ACCEPT(s|_{G'})
   - Cost: Loss of domain coverage

2. ROTATION (Change coordinate system):
   - Embed section space in ℝ^d
   - Apply rotation: R ∈ SO(d)
   - Recompute defect in rotated coordinates
   - If some R reduces I → ACCEPT(R·s)
   - Cost: Loss of interpretability

3. LEFSCHETZ THIMBLE (Complexify and descend):
   - Complexify section space: s ∈ ℝ^V → z ∈ ℂ^V
   - Deform integration contour to steepest descent path (thimble)
   - Analytically continue around obstruction
   - Real projection: s_repaired ← Re(z_thimble)
   - If I(s_repaired) < I(s) → ACCEPT(s_repaired)
   - Cost: May introduce imaginary components

4. IF all fail → REJECT (obstruction too severe)
```

**Lefschetz Thimble (L023):**

[Layer A — from L023_1 Picard-Lefschetz theory]

The thimble is a contour in complex space avoiding sign problems.

**For integral:** $\int_\gamma f(z) dz$ with oscillatory $f$

**Deform contour:** $\gamma \to \gamma_{\text{thimble}}$ (steepest descent path in Im($f$))

**In Omega Engine:** Section space is complexified, defect is treated as action $S = I(s)$, thimble is the path of minimal defect through complex section configurations.

**Theorem 8.1 (Thimble Descent).** Deforming to the Lefschetz thimble reduces defect:

$$I(\text{Re}(z_{\text{thimble}})) \leq I(s_{\text{original}})$$

**Cost:** May lose real-valuedness (imaginary components must be projected away).

### 8.2 When to Escalate

**Escalation criteria:**
- All branches have $I(s_i) > I_{\max}$ (repairable defect too high)
- All branches have $\Phi(s_i) > \Phi_{\max}$ (irreducible floor exceeds acceptable)
- MCTS has explored $> 10,000$ nodes with no acceptable solution

**Escalation is expensive:** Ring 3+ operations (ablation, rotation, thimble) are computationally costly and may lose structure. Only used when standard methods fail.

---

## 9. act_consecration: The Final Verdict

### 9.1 Three Outcomes

[Layer B — from actual verdict categories]

After retinue chain and possible escalation, Woland renders **final verdict**:

$$v \in \{\text{CRYSTALLIZED}, \text{COAL}, \text{COMPOSTED}\}$$

**CRYSTALLIZED:** Branch is promoted to hardened knowledge
- Condition: $I(s) < I_{\text{crystallize}}$ AND all traps passed
- Action: Graduate to tower registry (permanent lambda or knowledge)
- Reward: High fitness, added to baseline

**COAL:** Branch is acceptable but not excellent
- Condition: $I_{\text{crystallize}} \leq I(s) \leq I_{\max}$ AND no critical traps
- Action: Return to user but don't graduate
- Reward: Medium fitness, logged but not promoted

**COMPOSTED:** Branch is rejected
- Condition: $I(s) > I_{\max}$ OR critical trap triggered OR escalation failed
- Action: Send to compost (Paper 013C Section 6)
- Reward: Zero fitness, becomes training data

**Algorithm (act_consecration):**
```
Input: Best branch s_best, certificate C, trap_log
Output: Verdict v ∈ {CRYSTALLIZED, COAL, COMPOSTED}

1. CHECK critical traps:
   If any severity-5 trap in trap_log → COMPOSTED

2. CHECK defect thresholds:
   If I < I_crystallize AND Φ = 0:
      → CRYSTALLIZED
   Else if I ≤ I_max:
      → COAL
   Else:
      → COMPOSTED

3. RECORD outcome in genealogy

4. RETURN verdict
```

### 9.2 Consecration as Promotion

**CRYSTALLIZED sections become lambdas.** They're promoted from ephemeral outputs to permanent tower structure.

**Consecration criteria:**
- Zero irreducible defect: $\Phi = 0$
- Low total defect: $I < I_{\text{crystallize}}$
- All traps passed (no severity ≥ 3)
- Novelty: Not duplicate of existing lambda

**Once crystallized, section becomes immutable knowledge** (added to baseline, used as reference in future executions).

---

## 10. Conclusion

The Civ receives branches from the Forge, applies 12D Pareto scoring, checks math and malware (Margarita), and renders verdicts (Woland).

**The central theorem:** MCTS = Everett = Defect optimization via explicit functors $F_1, F_2, F_3$ (Theorem 5.1), **but** the round-trip has gluing defect $\varepsilon_{\text{gluing}} > 0$ (Non-Gluing Theorem 4.1).

**The gap is the structure.** Quantum mechanics lives in the gap. Violence lives in the gap. Misunderstanding lives in the gap.

**Part II of trilogy.** Paper 013A (Forge) generates. This paper judges. Paper 013C (Tower) audits and learns.

---

## References

[1] J. H. Carroll, "Verifiable AI via the $\ell^1$ Coboundary Norm," 2026. DOI: 10.5281/zenodo.PENDING

[2] J. H. Carroll, "The Forge," 2026. DOI: 10.5281/zenodo.PENDING

[3] P. Auer et al., "Finite-time Analysis of the Multiarmed Bandit Problem," *Machine Learning* 47, 235-256, 2002.

[4] K. Deb et al., "NSGA-II," *IEEE Trans. Evol. Comput.* 6(2), 182-197, 2002.

[5] M. Bulgakov, *The Master and Margarita*, 1967.
