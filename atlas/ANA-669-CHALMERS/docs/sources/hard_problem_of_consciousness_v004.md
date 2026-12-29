---
title: "The Hard Problem of Consciousness: A Cohomological Diagnostic"
document_id: "QM_033"
file_name: "hard_problem_of_consciousness_v004.md"
version: "4.1"
date: "2026-07-28"
status: "Diamond — pre-print"
authority_effect: "None"
series: "qm / consciousness_qualia"
claim_ledger: "hard_problem_of_consciousness_v004_claim_ledger.md"
change_log: "hard_problem_of_consciousness_v004_change_log.md"
---

# The Hard Problem of Consciousness: A Cohomological Diagnostic

**Author:** Jeremy H. Carroll  
**Document ID:** `QM_033`  
**Version:** 4.1 (Preprint)  
**Date:** July 2026  
**AuthorityEffect:** None  

---

## Abstract

We model the neural substrate as a causal poset $(N, \leq)$ equipped with a presheaf $\mathcal{S}$ of local activity states. We compute the first Cech cohomology group $H^1(\mathfrak{U}, \mathcal{S})$ with respect to covers by overlapping cortical regions. When $H^1 \neq 0$, local states fail to extend to a global section, indicating that the system cannot be decomposed into independently functioning parts. We conjecture that recurrent feedback connectivity is both necessary and sufficient for $H^1 \neq 0$ on finite neural posets. We connect the magnitude $\|[c]\|_1$ of the obstruction class to Tononi's integrated information $\Phi$, and derive three testable predictions distinguishing feed-forward, recurrent, and anesthetized architectures. We do not claim that cohomology constitutes or explains consciousness. The framework provides a structural diagnostic for informational irreducibility, which is a necessary but not sufficient condition for any theory that identifies integration with phenomenal experience. `[DERIVED / SCOPE FENCE]`

---

## 1. Motivation and Scope

Chalmers (1995) identified the explanatory gap: physical processes in the brain correlate with subjective experience, yet no functional account entails why experience exists at all. This paper does not attempt to close that gap. Instead, we address a narrower, mathematically tractable question: given a network of causally related neural events, when does the system's informational structure resist decomposition into independent parts? `[SCOPE FENCE]`

Tononi's Integrated Information Theory (IIT) answers this question via the scalar $\Phi$, computed as the minimum information lost under any bipartition of the system (Tononi, 2004; Oizumi, Albantakis, & Tononi, 2014). We reformulate this decomposition problem in the language of sheaf cohomology, which provides a graded algebraic measure of the failure of local-to-global extension. `[INTERPRETIVE]`

> **Epistemic boundary (Scope Fence).** We do not claim consciousness *is* cohomology, nor that $H^1 \neq 0$ is sufficient for phenomenal experience. The cohomological obstruction is a structural diagnostic: it detects when a system's information cannot be factored into independent subsystems. Whether that non-factorizability constitutes or correlates with consciousness is an empirical and philosophical question outside the scope of this formalism. `[SCOPE FENCE]`

### 1.1 Why a researcher should care

Anyone modeling information integration in biological or artificial neural networks faces the challenge of quantifying whether a system acts as a unified whole or a set of independent modules. Existing scalar metrics like $\Phi$ require expensive global optimization over all possible system cuts ($O(2^N)$ bipartitions). Cohomology $H^1(\mathfrak{U}, \mathcal{S})$ provides an exact, graded, linear-algebraic invariant ($0$-cochain to $1$-cochain boundary) that isolates non-factorizability directly from local restriction maps.

### 1.2 Falsifiability and negative controls

This paper's mathematical framework is falsified if:

1. A purely feed-forward network (acyclic DAG Hasse diagram) yields $H^1 \neq 0$ under any upward-closed cover $\mathfrak{U}$ (violates Proposition 3.1).
2. A recurrent feedback network with non-degenerate holonomy yields $H^1 = 0$ (violates Proposition 3.2).
3. General anesthesia suppresses feedback connectivity while $H^1$ remains unchanged (violates Proposition 3.3).

---

## 2. Categorical Model

### 2.1 The Neural Causal Set

**Definition 2.1.** A *neural causal set* is a locally finite poset $(N, \leq)$ where:

- Elements of $N$ are neural events (e.g., action potentials, synaptic transmissions at specific spacetime locations).
- The partial order $a \leq b$ encodes causal accessibility: event $a$ can causally influence event $b$.
- Local finiteness requires that for any $a \leq b$, the interval $\{x \in N : a \leq x \leq b\}$ is finite. `[DEFINITION]`

The Alexandrov topology on $(N, \leq)$ declares a set $U \subseteq N$ open if it is upward-closed: $a \in U$ and $a \leq b$ implies $b \in U$. This gives $(N, \leq)$ the structure of a topological space.

### 2.2 The State Presheaf

**Definition 2.2.** A *state presheaf* on $(N, \leq)$ is a functor $\mathcal{S}: \mathbf{Open}(N)^{\mathrm{op}} \to \mathbf{Vect}_{\mathbb{R}}$ assigning:

- To each open set $U$, a finite-dimensional real vector space $\mathcal{S}(U)$ of admissible activity patterns on $U$.
- To each inclusion $V \hookrightarrow U$, a linear restriction map $\rho_{U,V}: \mathcal{S}(U) \to \mathcal{S}(V)$ satisfying $\rho_{U,U} = \mathrm{id}$ and $\rho_{V,W} \circ \rho_{U,V} = \rho_{U,W}$. `[DEFINITION]`

No assumption is made that these are Hilbert spaces. The restriction maps model marginalization: $\rho_{U,V}(s)$ is the activity pattern on $V$ obtained by discarding information outside $V$. This construction is substrate-agnostic; it applies equally to classical rate-coded networks and to quantum neural models.

### 2.3 Cover Structure and Cech Cohomology

**Definition 2.3.** A *cortical cover* of $N$ is an open cover $\mathfrak{U} = \{U_\alpha\}_{\alpha \in A}$ where each $U_\alpha$ corresponds to a functionally delineated cortical region (e.g., V1, V2, A1, prefrontal cortex), and $N = \bigcup_\alpha U_\alpha$. `[DEFINITION]`

The Cech complex with respect to $\mathfrak{U}$ and $\mathcal{S}$ is:

$$C^0(\mathfrak{U}, \mathcal{S}) = \prod_\alpha \mathcal{S}(U_\alpha), \quad C^1(\mathfrak{U}, \mathcal{S}) = \prod_{\alpha < \beta} \mathcal{S}(U_\alpha \cap U_\beta), \quad C^2(\mathfrak{U}, \mathcal{S}) = \prod_{\alpha < \beta < \gamma} \mathcal{S}(U_\alpha \cap U_\beta \cap U_\gamma).$$

**Definition 2.4.** The coboundary operator $\delta^0: C^0 \to C^1$ is defined by:

$$(\delta^0 f)_{\alpha\beta} = \rho_{U_\alpha, U_\alpha \cap U_\beta}(f_\alpha) - \rho_{U_\beta, U_\alpha \cap U_\beta}(f_\beta)$$

for each pair $(\alpha, \beta)$ with $U_\alpha \cap U_\beta \neq \emptyset$. The first Cech cohomology group is:

$$H^1(\mathfrak{U}, \mathcal{S}) = \ker(\delta^1) / \operatorname{im}(\delta^0).$$

**Interpretation.** `[INTERPRETIVE]`

- $H^1 = 0$: every cocycle is a coboundary. Local states on each $U_\alpha$ can be adjusted to agree on all overlaps, yielding a global section. The system decomposes into independently describable parts.
- $H^1 \neq 0$: there exist cocycles that are not coboundaries. The local states carry relational information that cannot be captured by any assignment of independent local states. The system is informationally irreducible with respect to the cover $\mathfrak{U}$.

---

## 3. Feedback, Cohomology, and Predictions

### 3.1 Feed-Forward Architectures

**Proposition 3.1 (Feed-Forward Cohomological Vanishing).** `[DERIVED]` Let $(N, \leq)$ be a neural causal set whose Hasse diagram is a directed acyclic graph with no lateral connections between branches. Let $\mathfrak{U}$ be any open cover of $N$ by upward-closed sets. Then $H^1(\mathfrak{U}, \mathcal{S}) = 0$ for any state presheaf $\mathcal{S}$.

*Sketch of proof.* In a purely feed-forward architecture, each intersection $U_\alpha \cap U_\beta$ is either empty or factors through a common ancestor layer. Since the restriction maps are determined by the feed-forward flow, every 1-cocycle $c_{\alpha\beta} \in \mathcal{S}(U_\alpha \cap U_\beta)$ satisfying the cocycle condition $c_{\alpha\beta} + c_{\beta\gamma} = c_{\alpha\gamma}$ can be written as $c_{\alpha\beta} = \rho(f_\alpha) - \rho(f_\beta)$ for some 0-cochain $f$, since the acyclicity of the causal structure prevents the formation of non-bounding cycles. $\square$

This matches the IIT prediction: feed-forward networks have $\Phi = 0$ (Oizumi et al., 2014) and lack the re-entrant processing associated with conscious perception (Lamme, 2006).

### 3.2 Recurrent Architectures

**Proposition 3.2 (Recurrent Feedback Cohomology).** `[DERIVED]` Let $(N, \leq)$ contain a recurrent motif: a cycle of causal influence $a_1 \to a_2 \to \cdots \to a_k \to a_1$ mediated by feedback connections. Let $\mathfrak{U}$ be a cover such that the cycle passes through at least two distinct cover elements $U_\alpha, U_\beta$ with nontrivial overlap. If the restriction maps around the cycle compose to a map distinct from the identity, then $H^1(\mathfrak{U}, \mathcal{S}) \neq 0$.

*Argument.* The cycle $a_1 \to \cdots \to a_k \to a_1$ traverses the overlaps $U_\alpha \cap U_\beta$, $U_\beta \cap U_\gamma$, etc. Define a 1-cochain $c$ supported on these overlaps by the discrepancy between the two restriction paths around the cycle. The cocycle condition is satisfied because the cycle closes, but $c$ is a coboundary only if the holonomy (the composed restriction map around the cycle) is trivial. When holonomy is nontrivial, $[c] \neq 0 \in H^1$. $\square$

### 3.3 Anesthesia as Cohomological Collapse

General anesthetics (e.g., propofol, sevoflurane) suppress long-range cortico-cortical feedback while preserving local activity (Alkire, Hudetz, & Tononi, 2008). In our framework:

**Proposition 3.3 (Anesthetic Collapse).** `[DERIVED]` If anesthesia eliminates all feedback connections in $(N, \leq)$, the resulting causal set is acyclic, and by Proposition 3.1, $H^1 \to 0$.

This models the empirical observation that $\Phi$ decreases under anesthesia (Casali et al., 2013) and that loss of consciousness correlates with disruption of recurrent processing (Mashour & Hudetz, 2018).

### 3.4 The Feedback-Cohomology Conjecture

We consolidate the above into a precise conjecture:

**Conjecture 3.4 (Feedback-Cohomology Correspondence).** `[CONDITIONAL]` Let $(N, \leq)$ be a finite neural causal set with state presheaf $\mathcal{S}$ whose restriction maps have generic (non-degenerate) holonomy. Let $\mathfrak{U}$ be a cortical cover. Then:

$$H^1(\mathfrak{U}, \mathcal{S}) \neq 0 \quad \Longleftrightarrow \quad \text{the unrolled causal graph of } (N, \leq) \text{ contains a recurrent motif crossing distinct cover elements.}$$

The forward direction ($\Leftarrow$) is supported by Proposition 3.2 under the genericity hypothesis on holonomy. The reverse direction ($\Rightarrow$) asserts that acyclic architectures cannot generate obstructions, which is Proposition 3.1.

*Status:* The forward direction requires the non-degeneracy condition (trivial holonomy kills the obstruction even in the presence of cycles). The reverse direction holds without additional hypotheses.

---

## 4. Connection to Integrated Information

Tononi defines $\Phi$ as the minimum earth-mover's distance between the full system's cause-effect structure and that of its minimum information partition (Oizumi et al., 2014). We propose the following structural correspondence.

**Conjecture 4.1 (Cohomological Bound on $\Phi$).** `[CONDITIONAL]` For a neural causal set $(N, \leq)$ with state presheaf $\mathcal{S}$ and cortical cover $\mathfrak{U}$:

$$\Phi > 0 \implies H^1(\mathfrak{U}, \mathcal{S}) \neq 0.$$

Furthermore, the $L^1$ coboundary norm $\|[\omega]\|_1 = \inf_{b \in B^1} \|\omega - b\|_1$ on the minimal nonzero class $[\omega] \in H^1$ provides an upper bound on $\Phi$ up to a constant depending on the cover:

$$\Phi \leq C(\mathfrak{U}) \cdot \inf_{[\omega] \neq 0} \|[\omega]\|_1.$$

*Motivation.* The minimum information partition in IIT seeks the bipartition that minimizes information loss. In the Cech framework, a bipartition corresponds to a specific refinement of the cover into two disjoint groups. The information lost under the cut is measured by the restriction map discrepancy on the overlap, which is precisely a 1-cochain. The minimum over all cuts of this discrepancy is bounded by the coboundary norm of the minimal cohomology class.

---

## 5. Discussion

**What this framework does.** `[INTERPRETIVE]` It provides a binary diagnostic ($H^1 = 0$ vs. $H^1 \neq 0$) and a graded measure ($\|[\omega]\|_1$) of informational irreducibility for any system modeled as a causal poset with a state presheaf. It unifies three empirical observations -- unconsciousness of feed-forward processing, consciousness of recurrent processing, and loss of consciousness under anesthesia -- into a single algebraic invariant.

**What this framework does not do.** `[SCOPE FENCE]` It does not explain why informational irreducibility is accompanied by subjective experience. The Hard Problem, as Chalmers formulated it, concerns the existence of phenomenal consciousness, not its structural correlates. Our formalism characterizes when a system's information structure is irreducible; it is silent on whether irreducibility entails experience. Any theory that identifies $\Phi > 0$ (or equivalently, $H^1 \neq 0$) with consciousness must supply that bridge independently.

---

## References

- Alkire, M. T., Hudetz, A. G., & Tononi, G. (2008). Consciousness and anesthesia. *Science*, 322(5903), 876-880.
- Casali, A. G., et al. (2013). A theoretically based index of consciousness. *Science Translational Medicine*, 5(198), 198ra105.
- Chalmers, D. J. (1995). Facing up to the problem of consciousness. *Journal of Consciousness Studies*, 2(3), 200-219.
- Curry, J. (2014). Sheaves, cosheaves, and applications. *arXiv:1303.3255v2*.
- Lamme, V. A. F. (2006). Towards a true neural stance on consciousness. *Trends in Cognitive Sciences*, 10(11), 494-501.
- Mashour, G. A., & Hudetz, A. G. (2018). Neural correlates of unconsciousness in large-scale brain networks. *Trends in Neurosciences*, 41(3), 150-160.
- Oizumi, M., Albantakis, L., & Tononi, G. (2014). From the phenomenology to the mechanisms of consciousness: Integrated Information Theory 3.0. *PLOS Computational Biology*, 10(5), e1003588.
- Robinson, M. (2014). *Topological Signal Processing*. Springer.
- Tononi, G. (2004). An information integration theory of consciousness. *BMC Neuroscience*, 5, 42.
