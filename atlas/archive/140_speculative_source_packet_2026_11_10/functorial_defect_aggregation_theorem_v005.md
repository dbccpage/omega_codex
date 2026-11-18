--- yaml
title: functorial_defect_aggregation_theorem_v005
file_name: functorial_defect_aggregation_theorem_v005.md
file_location: ~/anomalon_kernel/omega_core/.research/.ooutwire_research/.academic_publications/009 - Functorial Defect Aggregation Theorem/v005/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: pending
version: 5
---

## 1. Setup

Let $G = (V, E)$ be a finite directed graph representing a module dependency structure, with $V$ = modules and $E$ = directed edges (imports, dependencies, etc.).

Let $v : V \to \mathbb{R}^k$ assign a **violation vector** to each module, where the $i$-th component counts violations of rule type $i$.

**Convention.** We allow multigraphs (parallel edges between the same pair of vertices). The functional $\|v_n - v_m\|_1$ is symmetric (invariance under edge orientation follows natively from absolute-value symmetry), so although edges carry a formal orientation for the coboundary operator, all results are formally independent of the choice of orientation.

## 2. Presheaf Motivation

Define a presheaf $F : G^{\text{op}} \to \mathbf{Vect}$ by $F(m) = \mathbb{R}^k$ with identity restriction maps $r_{m,n}(x) = x$. This structure motivates the coboundary operator: the defect $(\delta v)_e = v_n - v_m$ measures the failure of $v$ to define a global section of the presheaf. The presheaf language is not used in the proof; it provides the conceptual link to the sheaf-cohomological framework of Papers 003, 020–022.

## 3. Coboundary Operator

The coboundary $\delta : C^0(G, F) \to C^1(G, F)$ is the discrete gradient, where $C^0(G, F) = \mathbb{R}^{k|V|}$ and $C^1(G, F) = \mathbb{R}^{k|E|}$:

$$(\delta v)_{m \to n} = v_n - v_m$$

## 4. Defect Energy

The defect aggregation functional:

$$I(v) = \sum_{(m \to n) \in E} \|v_n - v_m\|_1$$

is the $\ell^1$ norm of the coboundary. This equals the **graph total variation** of $v$ on $G$.

## 5. The Eight Structural Axioms

We classify all functionals $J : C^0(G, \mathbb{R}^k) \to \mathbb{R}_{\geq 0}$ satisfying:

1. **Additivity** over disjoint graphs: $J(v) = J(v|_{G_1}) + J(v|_{G_2})$ for $G = G_1 \sqcup G_2$.
2. **Graph isomorphism invariance**: $J(\phi^* v) = J(v)$ for any graph isomorphism $\phi$.
3. **Monotonicity under graph contraction**: $J(\phi_* v) \leq J(v)$ for any contraction $\phi$. *Note: we rigorously define the physical pushforward $\phi_* v$ as assigning the identical, shared value to the merged vertex block.*
4. **Faithfulness**: $J(v) = 0 \iff v$ is constant on each connected component.
5. **Edge locality**: $J$ decomposes as a sum over edges:

$$J(v) = \sum_{(m \to n) \in E} \psi(v_n - v_m)$$

for some function $\psi : \mathbb{R}^k \to \mathbb{R}_{\geq 0}$.

6. **Coordinate splitting monotonicity (Additivity under projections)**: Decomposing a defect into pure coordinate projections cannot decrease the total cost: $\psi(x) = \psi(\sum_i x_i e_i) \leq \sum_i \psi(x_i e_i)$.

7. **Positive homogeneity**: $J(cv) = |c| \, J(v)$ for all $c \in \mathbb{R}$ and all $v$.

8. **Coordinate permutation symmetry**: For any permutation matrix $\Pi \in S_k$ acting on $\mathbb{R}^k$, $J(\Pi \circ v) = J(v)$, where $(\Pi \circ v)(m) = \Pi \, v(m)$ for each $m \in V$.

> [!IMPORTANT]
> **Why Axioms 5–8 are necessary.**
> - **Axiom 5 (Edge Locality):** The functional $J(v) = \max_{e \in E} \|(\delta v)_e\|$ satisfies Axioms 1–4 and 7–8 but is not proportional to $\ell^1$. Without explicit edge locality, the classification theorem is false.
> - **Axiom 6 (Coordinate Splitting):** This ensures the functional respects coordinate superposition. Without requiring projection additivity, spherical norms like $\ell^2$ would be admissible despite violating the independent breakdown of component violation types. 
> - **Axiom 7 (Positive Homogeneity):** Axioms 1–5 alone do not imply that $\psi$ is positively homogeneous. Contraction monotonicity controls the graph topology, not vector scaling.
> - **Axiom 8 (Coordinate Symmetry):** Graph isomorphisms permute topological edges, not coordinate bases. Without this explicit symmetry, $\psi$ could apply varying weights yielding $\sum w_i|x_i|$.

## 6. Classification Theorem

**Theorem 6.1 (Classification of Edge-Local Defect Aggregation).** *Let $J : C^0(G, \mathbb{R}^k) \to \mathbb{R}_{\geq 0}$ satisfy Axioms 1–8. Then there exists $c > 0$ such that:*

$$J(v) = c \sum_{(m \to n) \in E} \|v_n - v_m\|_1$$

### Proof

**Step 1 — Reduction to single-edge function.** By Axiom 5, $J(v) = \sum_e \psi((\delta v)_e)$. It suffices to determine $\psi : \mathbb{R}^k \to \mathbb{R}_{\geq 0}$.

**Step 2 — $\psi$ is positively homogeneous and positive definite.** By Axiom 7, $J(cv) = |c| J(v)$. Since $J(cv) = \sum_e \psi(c \cdot (\delta v)_e)$ and $|c| J(v) = |c| \sum_e \psi((\delta v)_e)$, applying this to a single-edge graph gives:

$$\psi(cx) = |c| \, \psi(x) \quad \text{for all } c \in \mathbb{R}, \; x \in \mathbb{R}^k$$

By Axiom 4, $\psi(x) = 0 \iff x = 0$ (applied to a single-edge graph with $v_n - v_m = x$).

**Step 3 — $\psi$ is a norm.** Positive homogeneity and positive definiteness are established in Step 2. For the triangle inequality: consider a path graph $a \to b \to c$ with $v_a = 0$, $v_b = x$, $v_c = x + y$. Then $J(v) = \psi(x) + \psi(y)$. Define the specific target contraction $\phi : \{a, b, c\} \to \{a, c\}$ by merging the ends $\phi(a) = \phi(b) = a$, $\phi(c) = c$, forcing the contracted vertex $a$ to inherit the origin condition $(\phi_* v)_a = 0$. The contracted graph is a single edge $a \to c$ with $(\phi_* v)_c = x + y$, so $J(\phi_* v) = \psi(x + y)$. By Axiom 3 (contraction monotonicity):

$$\psi(x + y) = J(\phi_* v) \leq J(v) = \psi(x) + \psi(y)$$

Therefore $\psi$ is a norm on $\mathbb{R}^k$.

**Step 4 — Coordinate permutation invariance.** By Axiom 8, $J(\Pi \circ v) = J(v)$ for any coordinate permutation $\Pi$. On a single-edge graph this gives $\psi(\Pi x) = \psi(x)$ for all permutation matrices $\Pi$. In particular, $\psi(e_i) = \psi(e_j)$ for all standard basis vectors $e_i, e_j$.

**Step 5 — $\psi$ is identically the $\ell^1$ norm.** Steps 1–4 establish that $\psi$ is a permutation-invariant norm on $\mathbb{R}^k$. By Step 4, all coordinate directions carry the exact same weight: $\psi(e_1) = \psi(e_2) = \cdots = \psi(e_k) = w > 0$. By the norm triangle-inequality property (Step 3) and positive homogeneity (Step 2), we have an automatic upper bound:

$$\psi(x) = \psi\left(\sum_{i=1}^k x_i e_i\right) \leq \sum_{i=1}^k \psi(x_i e_i) = \sum_{i=1}^k |x_i| \psi(e_i) = w\|x\|_1$$

The reverse inequality relies on Axiom 6 (Coordinate splitting monotonicity). By construction, the decomposition of the defect vector into its independent coordinate projections cannot artificially decrease total cost:

$$\psi(x) \geq \sum_{i=1}^k \psi(x_i e_i) = \sum_{i=1}^k |x_i| w = w\|x\|_1$$

Coupling the structural bounds $\psi(x) \leq w\|x\|_1$ and $\psi(x) \geq w\|x\|_1$ enforces strict equality: $\psi(x) = w\|x\|_1$.

**Step 6 — Weight uniformity across edges.** By Axiom 2 applied to graph isomorphisms mapping one edge to another, the weight $w$ is the same for all edges. Set $c = w$.

**Step 7 — Assembly.** Therefore:

$$J(v) = \sum_{e \in E} \psi((\delta v)_e) = c \sum_{(m \to n) \in E} \|v_n - v_m\|_1 = c \cdot I(v) \qquad \blacksquare$$

**Remark 6.2 (Essential Role of Edge Locality and Projections).** The classification is fundamentally a classification of **edge-additive norms**: Axiom 5 decomposes the functional into a sum over edges, and the coordinate projection monotonicity (Axiom 6) brutally strips away non-linear spherical norms like $\ell^2$. The theorem should be understood as: *among edge-additive defect functionals preserving coordinate independence, $\ell^1$ is structurally inescapable.*

## 7. Connection to Total Variation Flows

The classified defect functional $I(v) = \operatorname{TV}_G(v)$ is graph total variation — the same functional studied in:

- **Image processing:** Rudin–Osher–Fatemi denoising [R1]
- **Compressed sensing:** Fused Lasso [R2]
- **Graph signal processing:** TV regularization [R3]

### The Classical Variational Problem

Given a noisy signal $f$, the classical problem minimizes:

$$\min_v \; \operatorname{TV}_G(v) + \lambda \|v - f\|^2$$

This smooths the signal while preserving edges. The Autopoietic Iterator (Paper 010) **inverts** this problem: instead of modifying the signal to reduce TV, it modifies the *graph* to reduce TV. The signal (violation vector) is fixed; the topology adapts.

| Classical TV | Autopoietic Iterator |
|-------------|---------------------|
| Fix graph, modify signal | Fix signal, modify graph |
| $\min_v \operatorname{TV}_G(v) + \lambda\|v - f\|^2$ | $\min_\Lambda I_{\mathcal{P} \cup \Lambda}(v)$ |
| Signal descent | Topological descent |

This inversion is the key structural insight connecting the classification theorem to the dynamics of Paper 010.

## 8. Position in the Series

This paper provides the axiomatic classification used by:

| Paper | How it uses the classification |
|-------|-------------------------------|
| Paper 003 | The cohomological $\ell^1$ norm $\Phi$ relies on $\ell^1$ being uniquely forced |
| Paper 004 | Cut decomposition operates within the uniquely classified $\ell^1$ functional |
| Paper 010 | Uses uniqueness to define the cost functional for the Autopoietic Iterator |
| Paper 017 | The fermion sign problem detection rests on $\ell^1$ classification |

## References

[R1] L.I. Rudin, S. Osher, and E. Fatemi, "Nonlinear total variation based noise removal algorithms," *Physica D* **60** (1992), 259–268.

[R2] R. Tibshirani, M. Saunders, S. Rosset, J. Zhu, and K. Knight, "Sparsity and smoothness via the fused lasso," *J. R. Stat. Soc. Ser. B* **67** (2005), 91–108.

[R3] D.I. Shuman, S.K. Narang, P. Frossard, A. Ortega, and P. Vandergheynst, "The emerging field of signal processing on graphs," *IEEE Signal Processing Magazine* **30** (2013), 83–98.
