---
title: "The Quantum Marginal Problem as a Descent Obstruction in Causal Sets"
date: 2026-02-16
status: "Draft"
subject: "Quantum Information Theory, Category Theory"
tags: ["quantum-marginals", "sheaf-theory", "descent", "filtration", "dag"]
math: true
description: "We formalize the quantum marginal problem on causal sets as a question of sheaf descent. We introduce strict filtration presheaves, proving they exist only on acyclic posets (DAGs). We construct the descent obstruction functional and show that while pairwise consistency (H¹=0) is necessary for global states, it is insufficient due to monogamy constraints, characterizing the failure of the presheaf to be a sheaf."
---

# The Quantum Marginal Problem as a Descent Obstruction

## Abstract

The **Quantum Marginal Problem**—determining whether a set of local density matrices is compatible with a global state—is traditionally framed as a system of constraints. We reframe it as a **Descent Problem** in category theory. By modeling the causal set as a category and the state assignments as a **Strict Filtration Presheaf**, we formally separate topological obstructions (cycles) from geometric obstructions (monogamy). We prove that such filtration structures require the underlying poset to be a Directed Acyclic Graph (DAG) and demonstrate that the "Edge Inconsistency Functional" $\mathcal{I}$ measures the failure of the **local section condition**. Finally, we show that the **Monogamy of Entanglement** manifests as a failure of the **gluing condition**, proving that the presheaf is separated but not a sheaf.

---

## 1. Introduction: From Marginals to Descent

In classical probability, marginal compatibility on a tree is guaranteed by the Hammersley-Clifford theorem (Markov properties). In quantum mechanics, this fails: locally compatible density matrices may not have a global parent.

We approach this obstruction structurally. Instead of asking "Does a state exist?", we ask: **"Does the presheaf of local states satisfy the sheaf descent condition?"**

We define a specific categorical structure—the **Strict Filtration Presheaf**—which enforces the logic of causal growth. This allows us to convert the physical problem of state compatibility into the mathematical language of **sheaf cohomology** and **descent theory**.

---

## 2. The Strict Filtration Presheaf

### 2.1 The Category of Causal Growth

Let $(P, \preceq)$ be a finite poset representing a causal set. We treat $P$ as a category where objects are events and morphisms are causal relations $a \to b$ (meaning $a \preceq b$).

### 2.2 Formal Definition

A **Strict Filtration Presheaf** $\mathcal{F}: P^{\text{op}} \to \mathbf{Hilb}$ assigns:

1. **Objects**: To each event $x$, a finite-dimensional Hilbert space $\mathcal{H}_x$.
2. **Morphisms**: To each covering relation $a \prec b$, a surjective restriction map $r_{b \to a}: \mathcal{D}(\mathcal{H}_b) \to \mathcal{D}(\mathcal{H}_a)$.

**Crucial Constraint (Filtration):**
The Hilbert spaces must satisfy a strict tensor hierarchy. For every covering $a \prec b$, there must exist an isomorphism:
$$ \mathcal{H}_b \cong \mathcal{H}_a \otimes \mathcal{H}_{b \setminus a} $$
where $\dim(\mathcal{H}_{b \setminus a}) \geq 2$. The restriction map $r_{b \to a}$ is defined as the **partial trace** over the new factor:
$$ r_{b \to a}(\rho) = \text{Tr}_{b \setminus a}(\rho) $$

This definition ensures that "time" (causal order) strictly strictly adds degrees of freedom.

---

## 3. Structural Theorems

### 3.1 Theorem A: Topological Obstruction

**Theorem.** *A finite connected poset $P$ admits a Strict Filtration Presheaf if and only if $P$ is a Directed Acyclic Graph (DAG).*

*Proof.*
($\Rightarrow$) Strict filtration implies strictly increasing dimension: $a \prec b \implies \dim(\mathcal{H}_a) < \dim(\mathcal{H}_b)$. If $P$ contained a cycle, monotonicity would be violated ($d_1 < d_2 < \dots < d_1$).
($\Leftarrow$) If $P$ is a DAG, we can grade it by depth and assign dimensions $\dim(x) = k^{\text{depth}(x)+1}$. $\square$

**Corollary:** Closed Timelike Curves (cycles) are incompatible with the strict addition of quantum information.

### 3.2 Theorem B: The Descent Condition (Global Compatibility)

The question of whether local states $\{\rho_x\}$ descend from a global state corresponds to the **sheaf descent condition**.

We define the **Edge Inconsistency Functional** $\mathcal{I}$ to measure the failure of restriction commutativity (a relaxed 1-cocycle condition):
$$ \mathcal{I}(\mathcal{F}) = \frac{1}{2|E|} \sum_{(a,b) \in E} \| \text{Tr}_{b \setminus a}(\rho_b) - \rho_a \|_1 $$

**Theorem.** *If a global state $\rho_G$ exists such that $\rho_x = \text{Tr}_{\bar{x}}(\rho_G)$ for all $x$, then $\mathcal{I}(\mathcal{F}) = 0$.*

This is the **Separated Presheaf** condition: pairwise consistency is necessary.

---

## 4. The Monogamy Obstruction: Failure of Gluing

The central insight of this formalization is that **pairwise consistency ($\mathcal{I}=0$) does not imply global existence**.

### 4.1 The Counterexample (W-State / Star Graph)

Consider a root $A$ and two leaves $B, C$ ($A \to B, A \to C$).

- $\rho_B = |\Phi^+\rangle\langle\Phi^+|$ (Bell state between A and aux B).
- $\rho_C = |\Phi^+\rangle\langle\Phi^+|$ (Bell state between A and aux C).
- $\rho_A = I/2$.

The restrictions check out ($\text{Tr}_B \rho_B = \rho_A$, etc.), so $\mathcal{I}=0$. The presheaf is **separated**.

However, NO global state $\rho_{ABC}$ exists. This is the **Monogamy of Entanglement**.

### 4.2 Categorical Intepretation

In sheaf theory, a presheaf is a **sheaf** if:

1. (Separated) Local sections that agree on overlaps are unique.
2. (Gluing) Compatible local sections can be glued into a global section.

The Quantum Marginal Problem on DAGs shows that:
**The filtration presheaf of density matrices is a SEPARATED PRESHEAF, but NOT A SHEAF.**

The obstruction to gluing (measured by higher cohomology or Monogamy relations) is non-trivial even when $\mathcal{I}=0$.

---

## 5. Conclusion

We have successfully formalized the Quantum Marginal Problem on causal sets using **Categorical Descent**.

1. **Topology**: Cycles prevent the definition of the structure (Theorem A).
2. **Geometry**: Even on DAGs, local consistency ($\mathcal{I}=0$) is not enough.
3. **Sheaf Theory**: The "Monogamy of Entanglement" is precisely the failure of the Gluing Axiom for the filtration presheaf.

This elevates the widely known "pairwise marginal problem" into a formal cohomological obstruction in the category of causal sets.

---

## Reproducibility

The strict filtration logic and monogamy counterexample are verified in the `anomalon` kernel:

```bash
# Verify Theorem A (DAG structure)
python -m pytest tests/test_filtration.py

# Verify Theorem B (Monogamy/Descent Failure)
python -m pytest tests/test_global_compatibility.py
```
