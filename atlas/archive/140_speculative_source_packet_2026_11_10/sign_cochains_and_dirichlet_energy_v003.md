--- yaml
title: sign_cochains_and_dirichlet_energy_v003
file_name: sign_cochains_and_dirichlet_energy_v003.md
file_location: ~/anomalon_kernel/docs/research/.ooutwire_research/.academic_publications/007 - Sign Cochains and Dirichlet Energy on Configuration Graphs - Geometric Certificates of the Fermion Sign Problem/v003/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: pending
version: 3
---

## 1. Introduction

The Fermion Sign Problem (FSP) is the primary computational barrier in quantum Monte Carlo methods for interacting fermionic systems. In DQMC, the partition function is expressed as a sum over auxiliary-field configurations, each weighted by $\det M$ — the determinant of a fermion matrix. Negative determinants produce sign cancellations that cause exponential growth of statistical variance.

The preceding papers in this series established that the $\ell^1$ total variation is the unique defect magnitude compatible with projection monotonicity (Papers 001–002), and that $\ell^1$ minimization is structurally equivalent to graph-cut optimization (Paper 004).

In this paper, we interpret the FSP through this geometric lens. The sign function $\sigma : \mathcal{C} \to \{\pm 1\}$ assigns to each Monte Carlo configuration its determinantal parity. We model $\sigma$ as a $\mathbb{Z}_2$-valued 0-cochain on the configuration graph and prove that the Dirichlet energy of $\sigma$ measures the weighted sign-boundary density.

**Remark 1.1 (Scope and Limitations).** The sign function in DQMC arises from $\text{sgn}(\det M)$, which depends on the auxiliary-field configuration and the imaginary-time path. Modeling it as a static vertex labeling on the configuration graph is a simplification: it captures the spatial structure of sign frustration but does not account for dynamical weight cancellations in the path integral. The results below provide geometric interpretations, not complexity-theoretic certificates.

## 2. The Configuration Graph

### 2.1 The Johnson Graph

For $n$ fermions occupying $N$ single-particle orbitals, the orbital configuration space is:

$$ \mathcal{C} = \binom{[N]}{n} = \{S \subseteq \{1, \ldots, N\} : |S| = n\} $$

The natural transition graph is the **Johnson graph** $J(N, n)$:

- **Vertices**: $|\mathcal{C}| = \binom{N}{n}$ configurations.
- **Edges**: Two configurations are adjacent if they differ by a single-particle excitation (one orbital removed, one added). Equivalently, $S \sim S'$ iff $|S \triangle S'| = 2$.
- **Regularity**: $J(N, n)$ is $n(N-n)$-regular.

**Example 2.1.** For $N = n + 1$ (one hole), $J(n+1, n) \cong K_{n+1}$ — the complete graph on $n+1$ vertices (each configuration is obtained by choosing which orbital is unoccupied).

**Example 2.2.** For $N = 4, n = 2$, the graph $J(4, 2)$ has $\binom{4}{2} = 6$ vertices and is 4-regular — the octahedron graph.

**Remark 2.3.** General DQMC augments the orbital configuration with auxiliary-field variables (Hubbard–Stratonovich) across imaginary time slices, enlarging the configuration graph significantly beyond $J(N, n)$. All geometric cochain results in this paper extend to these general configuration graphs; the Johnson graph serves as a canonical illustrative case for orbital geometry.

## 3. The Sign Function as a $\mathbb{Z}_2$ Cochain

On the configuration graph $G = (V, E)$ (which may be $J(N, n)$ or a more general DQMC transition graph), the sign function is a 0-cochain:

$$ \sigma : V \to \{+1, -1\} $$

**Definition 3.1 (Sign Coboundary).** The discrete exterior derivative of $\sigma$ is:

$$ (d_0 \sigma)(e_{uv}) = \sigma(v) - \sigma(u) \in \{0, \pm 2\} $$

The coboundary is nonzero exactly on edges crossing a **sign domain wall** — transitions between configurations of opposite determinantal parity.

**Proposition 3.2 (Coboundary Norm = Cut Size).** *Let $S = \sigma^{-1}(+1) \subseteq V$ be the positive-sign domain. Then:*

$$ \|d_0 \sigma\|_1 = \sum_{e \in E} |(d_0 \sigma)(e)| = 2|\partial S| $$

*where $\partial S = \{(u,v) \in E : u \in S, v \notin S\}$ is the edge boundary.*

*Proof.* Each edge $e = (u,v)$ contributes $|(d_0\sigma)(e)| = |\sigma(v) - \sigma(u)|$, which equals $2$ if $u \in S, v \notin S$ (or vice versa) and $0$ otherwise. $\blacksquare$

This is a direct application of the coarea identity of Paper 004 to the binary function $\sigma$.

## 4. Dirichlet Energy and Sign-Boundary Density

### 4.1 Setup

Let the configuration graph $G = (V, E)$ carry a reversible Markov chain with:

- **Stationary distribution** $\pi : V \to (0, 1]$ with $\sum_x \pi(x) = 1$.
- **Transition kernel** $P(x, y) \geq 0$ with $\sum_y P(x, y) = 1$.
- **Detailed balance**: $\pi(x) P(x, y) = \pi(y) P(y, x)$.

The Dirichlet form of a function $f : V \to \mathbb{R}$ is:

$$ \mathcal{E}(f, f) = \frac{1}{2} \sum_{x, y \in V} \pi(x) P(x, y) (f(x) - f(y))^2 $$

### 4.2 The Theorem

**Theorem 4.1 (Dirichlet Energy of Sign Cochains).** *For any $\sigma : V \to \{\pm 1\}$ and any reversible Markov chain $(\pi, P)$:*

$$ \mathcal{E}(\sigma, \sigma) = 2 \sum_{\substack{(x,y) \in E \\ \sigma(x) \neq \sigma(y)}} \pi(x) P(x, y) $$

*Under the uniform chain on a $d$-regular graph ($\pi(x) = 1/|V|$, $P(x,y) = 1/d$ for $(x,y) \in E$), this simplifies to (up to normalization conventions of the Dirichlet form):*

$$ \mathcal{E}(\sigma, \sigma) \propto \frac{2|\partial S|}{d \cdot |V|} = \frac{|\partial S|}{|E|} $$

*Proof.* For $\sigma \in \{\pm 1\}$:

$$ (\sigma(x) - \sigma(y))^2 = \begin{cases} 4 & \text{if } \sigma(x) \neq \sigma(y) \\ 0 & \text{if } \sigma(x) = \sigma(y) \end{cases} $$

Substituting into the Dirichlet form:

$$ \mathcal{E}(\sigma, \sigma) = \frac{1}{2} \sum_{x,y} \pi(x) P(x,y) \cdot 4 \cdot \mathbf{1}_{\sigma(x) \neq \sigma(y)} = 2 \sum_{\substack{x,y \\ \sigma(x) \neq \sigma(y)}} \pi(x) P(x,y) $$

For the uniform chain on a $d$-regular graph: $\pi(x) = 1/|V|$ and $P(x,y) = 1/d$ for adjacent $x, y$. Each sign-crossing edge $(x,y) \in \partial S$ contributes $\pi(x)P(x,y) + \pi(y)P(y,x) = 2/(d|V|)$ (by detailed balance). There are $|\partial S|$ such edges, giving:

$$ \mathcal{E}(\sigma, \sigma) = 2 \cdot |\partial S| \cdot \frac{1}{d|V|} = \frac{2|\partial S|}{d|V|} = \frac{|\partial S|}{|E|} $$

using $|E| = d|V|/2$. $\blacksquare$

### 4.3 Probabilistic Interpretation

**Corollary 4.2.** *The Dirichlet energy $\mathcal{E}(\sigma, \sigma)$ equals twice the probability that a random edge $(x, y)$ sampled from the chain crosses a sign boundary:*

$$ \mathcal{E}(\sigma, \sigma) = 2 \, \mathbb{P}_{\pi, P}(\text{edge crosses sign boundary}) $$

This gives a clean probabilistic meaning: Dirichlet energy measures **how often the Markov chain encounters a sign flip during its walk**.

## 5. Relationship to Monte Carlo Variance

The average sign in a Monte Carlo simulation is:

$$ \langle \sigma \rangle = \sum_x \pi(x) \sigma(x) $$

The sign problem is severe when $\langle \sigma \rangle \approx 0$ — positive and negative contributions nearly cancel.

**Observation 5.1.** High cut density (large $|\partial S| / |E|$) is **sufficient but not necessary** for a severe sign problem:

- **High cut density → small $|\langle \sigma \rangle|$**: If the sign domain wall is extensive (cutting a large fraction of edges), the positive and negative domains are finely interleaved, forcing cancellations.
- **Low cut density ↛ large $|\langle \sigma \rangle|$**: A balanced bipartition with a small cut (e.g. a bisection of an expander graph) can still produce $\langle \sigma \rangle \approx 0$ despite low cut density.

**Lemma 5.2 (Dirichlet Energy and Variance).** *High Dirichlet energy $\mathcal{E}(\sigma, \sigma)$ implies rapid sign decorrelation along the Markov chain. As the chain crosses sign boundaries frequently, the sequential sign samples $\sigma(X_t)$ decorrelate, driving the statistical estimator variance upward independently of structural graph mixing time.*

**Remark 5.3 (Sign Problem Complexity).** The sign problem is basis-dependent — some sign problems can be eliminated by transformations (Marvian–Hangleiter–Troyer [MHT1]). Cut density provides a geometric diagnostic for a *given* sign structure, not a complexity-theoretic certificate. Whether $\langle \sigma \rangle$ is small is a property of the specific Hamiltonian and its DQMC formulation, not a topological invariant of the configuration graph alone.

## 6. Connection to the $\ell^1$ Framework

The sign cochain connects directly to the $\ell^1$ defect theory of Papers 003–005:

| Paper 003–005 concept | Sign problem analogue |
|---|---|
| Defect field $\delta \in C^1(G)$ | Sign coboundary $d_0 \sigma$ |
| $\ell^1$ norm $\|\delta\|_1$ | $2|\partial S|$ (Proposition 3.2) |
| Gauge class $[\delta]$ | Analogous to a gauge freedom under admissible transformations |
| Cohomological norm $\Phi([\delta])$ | Suggests an analogue of a gauge-invariant minimal frustration measure |
| Cut decomposition (Paper 004) | Domain-wall decomposition of sign energy |

The table maps geometric structures onto QMC diagnostics. While physical basis changes in QMC are highly constrained and do not literally equate to adding arbitrary exact cochains $d_0 f$, the topological structure suggests an analogous minimal frustration search: assessing whether the sign-boundary cut size can be lowered through admissible algorithmic transformations.

## 7. Conclusion

The fermion sign function admits a natural interpretation as a $\mathbb{Z}_2$-valued 0-cochain on the configuration graph. Its $\ell^1$ coboundary norm equals twice the sign-boundary cut size (Proposition 3.2), and its Dirichlet energy equals the $\pi$-weighted sign-crossing probability (Theorem 4.1).

This geometric viewpoint complements the spectral-gap analysis of mixing times: Cheeger inequalities describe how fast the chain mixes, while the sign-boundary cut density describes how often the chain crosses a sign domain wall. The two phenomena are related but distinct — a chain can mix rapidly while still exhibiting severe sign cancellations, driven structurally by the high Dirichlet energy of the partition.

---

## References

[LTZ1] M. Troyer and U.-J. Wiese, "Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations," *Phys. Rev. Lett.* **94** (2005), 170201.

[MHT1] I. Marvian, H. Hangleiter, and M. Troyer, "On the computational complexity of curing non-stoquastic Hamiltonians," *Nat. Commun.* **10** (2019), 1571.

[C1] J. Cheeger, "A lower bound for the smallest eigenvalue of the Laplacian," in *Problems in Analysis*, Princeton, 1970, 195–199.

[P003] J.H. Carroll, "Hodge Structure and Gauge Equivalence of $\ell^1$ Defect Fields," this series, Paper 003.

[P004] J.H. Carroll, "Cut Decomposition and $\ell^1$ Duality on Finite Graphs," this series, Paper 004.
