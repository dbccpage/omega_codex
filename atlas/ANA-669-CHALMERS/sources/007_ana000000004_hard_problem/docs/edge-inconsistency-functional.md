---
title: "A Normalized Edge Inconsistency Functional on Density-Matrix Presheaves over Finite Posets"
date: 2026-02-16
status: "Draft"
subject: "Presheaf Theory, Operator Algebras, Causal Networks"
tags: ["presheaf", "density-matrix", "causal-sets", "edge-inconsistency", "trace-distance"]
math: true
description: "We define and characterize a normalized Čech coboundary magnitude functional on density-matrix presheaves over finite posets. We prove exact vanishing, structural invariance, and linear depolarization scaling. We show this functional detects restriction inconsistency of state assignments, not network topology."
---

# A Normalized Edge Inconsistency Functional on Density-Matrix Presheaves over Finite Posets

## Abstract

We define a functional $\mathcal{I}$ on density-matrix presheaves over finite partially ordered sets, computed as the normalized Schatten 1-norm of the Čech coboundary over the Hasse covering. We prove three structural results: (1) $\mathcal{I} = 0$ if and only if all restriction maps preserve local states exactly; (2) $\mathcal{I}$ is invariant under unitary-equivariant isomorphisms of the underlying poset; (3) under depolarization mixing $\rho(\lambda) = (1-\lambda)\rho + \lambda I/d$, $\mathcal{I}$ scales exactly as $(1-\lambda)\mathcal{I}(0)$. We demonstrate by adversarial construction that $\mathcal{I}$ is **not** a topological invariant: acyclic posets can yield $\mathcal{I} > 0$ (witnessing marginal incompatibility with any global state), and cyclic posets can yield $\mathcal{I} = 0$ (if states are identical). The functional detects restriction inconsistency, serving as a witness for the **quantum marginal problem** on the poset.

---

## 1. Setup

### 1.1 The Poset and Its Hasse Cover

Let $(P, \preceq)$ be a finite partially ordered set. The **Hasse diagram** $\mathcal{H}(P)$ has edge set

$$E = \{(a, b) \in P \times P : a \prec b \text{ and } \nexists\, z \text{ with } a \prec z \prec b\}.$$

These are the *covering relations*. The set $E$ is the canonical cover determined by the partial order — no free parameters.

### 1.2 The Density-Matrix Presheaf

A **density-matrix presheaf** $\mathcal{Q}$ over $(P, \preceq)$ assigns:

- To each $x \in P$: a Hilbert space $\mathcal{H}_x \cong \mathbb{C}^{d(x)}$ and a density matrix $\rho_x \in \mathcal{D}(\mathcal{H}_x)$.
- To each relation $y \preceq x$: a restriction map $r_{x \to y}: \mathcal{D}(\mathcal{H}_x) \to \mathcal{D}(\mathcal{H}_y)$.

We write $\rho_{x \to y} := r_{x \to y}(\rho_x)$ for the restricted state.

**Remark.** In the implementations studied here, restriction maps are partial traces when $d(y) \mid d(x)$, and maximally-mixed projections otherwise. The theorems below hold for *any* CPTP restriction maps.

### 1.3 The Functional

**Definition 1 (Edge Inconsistency Functional).**

$$\mathcal{I}(\mathcal{Q}) = \frac{1}{|E| \cdot 2} \sum_{(a,b) \in E} \|\rho_{b \to a} - \rho_a\|_1$$

where $\|\cdot\|_1$ is the Schatten 1-norm (trace norm): $\|A\|_1 = \mathrm{Tr}(\sqrt{A^\dagger A})$.

**Terminological note.** This quantity is the normalized magnitude of the Čech 1-coboundary of the section $\{\rho_x\}$ over the Hasse cover. We do **not** call it $H^1$, because we compute neither the kernel of $\delta^1$ nor the quotient $Z^1/B^1$. It is a coboundary *magnitude*, not a cohomology *class*.

---

## 2. Main Results

### 2.1 Exact Vanishing Criterion

**Theorem 1 (Vanishing).** $\mathcal{I}(\mathcal{Q}) = 0$ if and only if, for every covering edge $(a, b) \in E$:

$$\rho_{b \to a} = \rho_a.$$

That is, $\mathcal{I}$ vanishes if and only if every local state is exactly preserved under restriction from its immediate successor.

*Proof.* Each summand $\|\rho_{b \to a} - \rho_a\|_1 \geq 0$, with equality iff $\rho_{b \to a} = \rho_a$. The sum vanishes iff every summand does. $\square$

**Corollary 1.** If all events are assigned the same maximally mixed state $\rho_x = I/d$ and all restriction maps are CPTP, then $\mathcal{I} = 0$.

*Proof.* Any CPTP map sends $I/d$ to $I/d'$ where $d' \leq d$. Thus $\rho_{b \to a} = I/d(a) = \rho_a$. $\square$

### 2.2 Structural Invariance

**Theorem 2 (Invariance).** Let $(P, \mathcal{Q})$ and $(P', \mathcal{Q}')$ be two presheaves. If there exists a poset isomorphism $\phi: P \to P'$ such that, for every $x \in P$, there exists a unitary $U_x: \mathcal{H}_x \to \mathcal{H}'_{\phi(x)}$ with:

$$U_x \rho_x U_x^\dagger = \rho'_{\phi(x)}, \qquad U_a \circ r_{x \to a} = r'_{\phi(x) \to \phi(a)} \circ U_x$$

then $\mathcal{I}(\mathcal{Q}) = \mathcal{I}(\mathcal{Q}')$.

*Proof.* The Hasse edges are preserved by $\phi$. For each edge $(a, b)$:

$$\|\rho'_{\phi(b) \to \phi(a)} - \rho'_{\phi(a)}\|_1 = \|U_a(\rho_{b \to a} - \rho_a)U_a^\dagger\|_1 = \|\rho_{b \to a} - \rho_a\|_1$$

where the last equality uses unitary invariance of the Schatten 1-norm. The normalizer $|E| \cdot 2$ is also preserved. $\square$

### 2.3 Linear Depolarization Scaling

**Theorem 3 (Depolarization).** Fix a poset $(P, \preceq)$ and restriction maps $\{r_{x \to y}\}$. For $\lambda \in [0, 1]$, define the depolarized assignment:

$$\rho_x(\lambda) = (1 - \lambda)\rho_x + \lambda \frac{I}{d(x)}$$

Assume every restriction map $r_{x \to y}$ is linear (which holds for partial traces and all CPTP maps). Then:

$$\mathcal{I}(\lambda) = (1 - \lambda) \cdot \mathcal{I}(0)$$

*Proof.* By linearity of $r_{x \to y}$:

$$r_{x \to y}(\rho_x(\lambda)) = (1 - \lambda) r_{x \to y}(\rho_x) + \lambda r_{x \to y}(I/d(x))$$

Since $r_{x \to y}(I/d(x)) = I/d(y)$ for any unital CPTP map, the difference becomes:

$$\rho_{x \to y}(\lambda) - \rho_y(\lambda) = (1 - \lambda)(\rho_{x \to y} - \rho_y)$$

By positive homogeneity of the Schatten 1-norm:

$$\|(1-\lambda)A\|_1 = (1-\lambda)\|A\|_1$$

Summing over all edges and dividing by the normalizer gives $\mathcal{I}(\lambda) = (1-\lambda)\mathcal{I}(0)$. $\square$

**Critical caveat.** Theorem 3 applies to the *mathematical* depolarization operation, not to any particular parametric state-assignment function. If a state-assignment procedure involves branching logic (thresholds, dimension-dependent conditionals), the resulting $\mathcal{I}$ may not scale linearly with that procedure's parameter.

---

## 3. What $\mathcal{I}$ Does Not Detect

The following facts are established by adversarial construction (see `tests/test_adversarial_redteam.py`).

### 3.1 $\mathcal{I}$ Is Not a Topological Invariant

**Fact 1 (Acyclic posets can yield $\mathcal{I} > 0$).** There exist finite directed acyclic graphs with density-matrix presheaves such that $\mathcal{I} > 0$.

*Construction.* Take any feedforward layered poset. Assign adversarial density matrices: alternating near-pure states in orthogonal directions. Then $\rho_{b \to a} \neq \rho_a$ on covering edges, giving $\mathcal{I} > 0$.

**Fact 2 (Cyclic posets can yield $\mathcal{I} = 0$).** There exist posets with nontrivial cycle structure such that $\mathcal{I} = 0$.

*Construction.* Take any recurrent causal set. Assign the same density matrix to every event. Then $\rho_{b \to a} = \rho_a$ trivially, giving $\mathcal{I} = 0$.

**Consequence.** $\mathcal{I}$ does not distinguish acyclic from cyclic posets. It is not a function of $\beta_1$, $\pi_1$, or any purely combinatorial invariant.

### 3.2 $\mathcal{I}$ Detects State-Restriction Mismatch

$\mathcal{I}$ is positive if and only if there exists a covering edge where the restricted state disagrees with the local state. This is a property of the **state assignment** relative to the **restriction maps**, not of the underlying poset.

---

## 4. Structure of $\mathcal{I}$

Despite not being topological, $\mathcal{I}$ has clean structural properties:

| Property | Status | Proof |
|----------|--------|-------|
| $\mathcal{I} \geq 0$ | ✅ | Trace norm is non-negative |
| $\mathcal{I} \leq 1$ | ✅ | $\|\rho - \sigma\|_1 \leq 2$ for density matrices; normalizer is $|E| \cdot 2$ |
| $\mathcal{I} = 0 \iff$ restriction-consistent | ✅ | Theorem 1 |
| Unitary-equivariant invariance | ✅ | Theorem 2 |
| Exact linear depolarization | ✅ | Theorem 3 (for mathematical depolarization) |
| Basis-independent | ✅ | Schatten 1-norm is unitarily invariant |
| Topological invariant | ❌ | Disproved (§3.1) |
| Detects cycle structure | ❌ | Disproved (§3.1) |

---

## 5. The Filtration Structure Theorem

The adversarial tests in §3.1 and the failure of the initial conjecture in §5.3 lead to a precise structural theorem. The topological obstruction of a cycle is not a nonzero value of $\mathcal{I}$, but the impossibility of defining a **filtration presheaf** in the first place.

### 5.1 Definition: Filtration Presheaf

A **filtration presheaf** over a poset $(P, \preceq)$ is a density-matrix presheaf satisfying three additional conditions:

1. **Strict Dimensional Growth:** If $a \prec b$, then $\dim(\mathcal{H}_a) < \dim(\mathcal{H}_b)$.
2. **Tensor Decomposition:** For every covering edge $a \prec b$, there exists a tensor factorization $\mathcal{H}_b \cong \mathcal{H}_a \otimes \mathcal{H}_{b \setminus a}$.
3. **Genuine Partial Trace:** The restriction map $r_{b \to a}$ is the partial trace over the complementary factor $\mathcal{H}_{b \setminus a}$.

This structure enforces that restriction maps are **genuine** (lossy) operations, preventing the degenerate identity maps that plagued the initial construction.

### 5.2 Theorem 4: Existence Obstruction

**Theorem 4 (Filtration Existence).** A finite connected poset $(P, \preceq)$ admits a strictly growing filtration presheaf if and only if it is acyclic (a Directed Acyclic Graph).

*Proof.*
($\Rightarrow$) Suppose a strict filtration presheaf exists. The dimension function $d: P \to \mathbb{N}$ satisfies $a \prec b \implies d(a) < d(b)$. If $P$ contains a cycle $x_1 \prec x_2 \prec \dots \prec x_k \prec x_1$, we would have $d(x_1) < d(x_2) < \dots < d(x_k) < d(x_1)$, a contradiction in $\mathbb{N}$.
($\Leftarrow$) If $P$ is a DAG, we can define a depth function $\text{depth}(x)$ (length of longest chain ending at $x$). Assign $\mathcal{H}_x = \bigotimes_{i=0}^{\text{depth}(x)} \mathbb{C}^k$ (for some base dimension $k \ge 2$). For any $a \prec b$, $\mathcal{H}_a$ is a tensor factor of $\mathcal{H}_b$ by construction. $\square$

**Corollary.** The topological obstruction on a cycle is structural: it prevents the consistent definition of a hierarchical state space.

### 5.3 Theorem 5: Global Consistency

**Theorem 5 (Global Consistency).** Let $\mathcal{Q}$ be a filtration presheaf over a DAG $P$. If all local states arise as partial traces of a single global density matrix $\rho_{\text{global}}$ on the maximal elements, then:

$$\mathcal{I}(\mathcal{Q}) = 0$$

*Proof.*
Let $\rho_{\text{global}}$ be a state on the tensor product of all leaf spaces. For any event $x$, let $\rho_x = \text{Tr}_{\overline{x}}(\rho_{\text{global}})$.
For any covering edge $a \prec b$, the restriction map is a partial trace: $r_{b \to a} = \text{Tr}_{b \setminus a}$.
By transitivity of partial trace:
$$r_{b \to a}(\rho_b) = \text{Tr}_{b \setminus a}(\text{Tr}_{\overline{b}}(\rho_{\text{global}})) = \text{Tr}_{\overline{a}}(\rho_{\text{global}}) = \rho_a$$
Thus $\|\rho_{b \to a} - \rho_a\|_1 = 0$ for all edges. $\square$

### 5.4 Interpretation

This resolves the original intuition:

1. **DAGs:** A consistent global state *can* exist (Theorem 4), and if it does, it implies $\mathcal{I}=0$ (Theorem 5). Nonzero $\mathcal{I}$ on a DAG strictly implies **failure of global consistency** (the "quantum marginal problem").
2. **Cycles:** A consistent hierarchical global state *cannot* even be defined in the filtration sense (Theorem 4). The cycle itself is an obstruction to the existence of the filtration structure.

The functional $\mathcal{I}$ is thus a detector of **local inconsistency of marginals** within a structure that *allows* consistency (a DAG). On a cycle, the question "is it consistent with a global hierarchy?" is ill-posed.

---

## 6. Worked Example

Three events $a, b, c$ with covering relations $a \prec b$, $b \prec c$, $c \prec a$ (a 3-cycle). All local dimensions $d = 2$.

**States:**

$$\rho_a = \begin{pmatrix} 0.9 & 0.1 \\ 0.1 & 0.1 \end{pmatrix}, \quad
\rho_b = \begin{pmatrix} 0.5 & 0.3 \\ 0.3 & 0.5 \end{pmatrix}, \quad
\rho_c = \begin{pmatrix} 0.7 & 0.0 \\ 0.0 & 0.3 \end{pmatrix}$$

Since all dimensions are equal, restrictions are identity maps: $\rho_{b \to a} = \rho_b$, etc.

| Edge | Difference | Singular values | $\|\cdot\|_1$ |
|:---:|:---:|:---:|:---:|
| $(a,b)$ | $\rho_b - \rho_a$ | $\{0.447, 0.447\}$ | $0.894$ |
| $(b,c)$ | $\rho_c - \rho_b$ | $\{0.361, 0.361\}$ | $0.721$ |
| $(c,a)$ | $\rho_a - \rho_c$ | $\{0.224, 0.224\}$ | $0.447$ |

$$\mathcal{I} = \frac{0.894 + 0.721 + 0.447}{3 \times 2.0} = \frac{2.063}{6.0} \approx 0.344$$

This is nonzero because the states are heterogeneous, not because the poset has a cycle. Assigning $\rho_a = \rho_b = \rho_c$ gives $\mathcal{I} = 0$ on the same cycle.

**Note on Filtration.** This example uses the **degenerate** presheaf (§3.2) where $d(a)=d(b)=d(c)=2$. A **filtration** presheaf (§5.1) cannot be defined on this cycle because it would require $d(a) < d(b) < d(c) < d(a)$ (Theorem 4). The impossibility of defining the structure is the true topological obstruction here.

---

## 7. Relation to Prior Work

This functional is related to:

- **Graph Laplacian energy:** $\mathcal{I}$ resembles a matrix-valued generalization of the total variation over graph edges, but uses trace distance instead of scalar difference.
- **Frustration functionals:** In spin systems, frustration measures how far local configurations deviate from global consistency. $\mathcal{I}$ is the presheaf-theoretic analogue.
- **Čech cohomology:** $\mathcal{I}$ is the *magnitude* of the Čech 1-coboundary. Computing actual $H^1 = Z^1/B^1$ (the quotient, not the norm) is a different problem that would require defining the full cochain complex and computing kernel/image.
- **Quantum marginal problem:** The question of when local density matrices can arise from a single global state is a well-studied problem in quantum information theory (Klyachko, 2004; Liu, 2006). The connection to sheaf-theoretic descent on posets appears to be unexplored.

---

## 8. Reproduce It

```bash
git clone https://github.com/anomalon/anomalon.git
cd anomalon
python -m pytest tests/test_adversarial_redteam.py -v -s          # §3 claims
python -m pytest tests/test_filtration_presheaf.py -v -s        # §5 theorems
```

---

## 9. Future Work

1. **Quantum Marginal Problem on DAGs.** Theorem 5 shows that $\mathcal{I}=0$ if a global state exists. The next step is to characterize *which* DAGs and local spectra admit a global state (compatibility of marginals). This connects the functional to the Klyachko-type compatibility constraints.
2. **Compute actual derived-functor $H^1$.** We should compute the actual cohomology groups $H^1(\mathcal{H}(P), \mathcal{F})$ for the filtration presheaf (where it exists) to see if they capture obstructions that the norm magnitude $\mathcal{I}$ misses.
3. **Refinement Limits.** Study the behavior of $\mathcal{I}$ under subdivision of the causal set. Does it converge to a continuous field-theoretic functional?
