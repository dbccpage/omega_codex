--- yaml
title: lambda_cartographer_adm_gauge_reference
file_name: lambda_cartographer_adm_gauge_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_cartographer_adm_gauge_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Cartographer: ADM Formalism & Gauge Theory Reference

**Lambda Kernels:** Lambda_adm, Lambda_gauge
**Role:** Verify canonical formulations of general relativity, constraint algebra, Wheeler-DeWitt quantization, principal fiber bundle constructions, gauge connections, holonomy, and characteristic classes.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** GR-QG-Functional Kernel Fusion (Lambdas 26-30)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## LAMBDA 27 --- MASTER ADM + CONSTRAINT KERNEL

---

## I. THE 3+1 (ADM) DECOMPOSITION

### 1.1 Foliation of Spacetime

**Fundamental Idea:** Decompose 4-dimensional spacetime $(M, g_{\mu\nu})$ into a family of 3-dimensional spacelike hypersurfaces $\{\Sigma_t\}$ parameterized by a time function $t: M \to \mathbb{R}$.

**Foliation Conditions:**
- Each $\Sigma_t = t^{-1}(t_0)$ is a spacelike 3-manifold
- The gradient $\nabla_\mu t$ is timelike everywhere: $g^{\mu\nu}\nabla_\mu t \nabla_\nu t < 0$
- The hypersurfaces are non-intersecting and cover spacetime

**Unit Normal Vector:** The future-directed unit normal to $\Sigma_t$:
$$
n_\mu = -N \nabla_\mu t, \quad n^\mu n_\mu = -1
$$

where $N$ is the lapse function (defined below).

**Induced 3-Metric:** The spatial metric on each hypersurface:
$$
h_{\mu\nu} = g_{\mu\nu} + n_\mu n_\nu
$$

This acts as a projection operator onto $\Sigma_t$:
$$
h^\mu_{\ \nu} = \delta^\mu_\nu + n^\mu n_\nu
$$

**Intrinsic Properties:**
- $h_{\mu\nu}$ is positive-definite on $\Sigma_t$
- $h_{\mu\nu} n^\nu = 0$ (orthogonal to normal)
- In adapted coordinates: $h_{ij}$ is the 3-metric on $\Sigma_t$

### 1.2 Lapse Function and Shift Vector

**Lapse Function $N$:** Measures proper time between adjacent hypersurfaces:
$$
d\tau = N \, dt
$$

Geometrically: the proper time elapsed along the normal direction between $\Sigma_t$ and $\Sigma_{t+dt}$.

**Definition via Normal:**
$$
N = (-g^{\mu\nu}\nabla_\mu t \nabla_\nu t)^{-1/2}
$$

**Shift Vector $N^i$:** Measures the tangential displacement between normal observers:
$$
x^i(t+dt) = x^i(t) - N^i(x,t) \, dt
$$

Geometrically: how coordinate lines shift tangentially relative to the normal congruence.

**Physical Interpretation:**
- $N$ controls "how fast" time flows (gauge freedom in time slicing)
- $N^i$ controls "which point on $\Sigma_{t+dt}$" corresponds to a given point on $\Sigma_t$ (gauge freedom in spatial coordinates)

**Time Evolution Vector:** The vector $t^\mu = (\partial/\partial t)^\mu$ decomposes as:
$$
t^\mu = N n^\mu + N^\mu
$$

where $N^\mu = (0, N^i)$ in adapted coordinates, with $N^\mu n_\mu = 0$.

### 1.3 The ADM Line Element

**General Form:** In coordinates $(t, x^i)$ adapted to the foliation:
$$
ds^2 = -N^2 dt^2 + h_{ij}(dx^i + N^i dt)(dx^j + N^j dt)
$$

**Expanded Form:**
$$
ds^2 = (-N^2 + h_{ij}N^i N^j) dt^2 + 2h_{ij}N^j dx^i dt + h_{ij} dx^i dx^j
$$

**4-Metric Components:**
$$
g_{00} = -N^2 + h_{ij}N^i N^j, \quad g_{0i} = h_{ij}N^j, \quad g_{ij} = h_{ij}
$$

**Inverse 4-Metric:**
$$
g^{00} = -\frac{1}{N^2}, \quad g^{0i} = \frac{N^i}{N^2}, \quad g^{ij} = h^{ij} - \frac{N^i N^j}{N^2}
$$

**Determinant Relation:**
$$
\sqrt{-g} = N\sqrt{h}
$$

where $h = \det(h_{ij})$.

### 1.4 Extrinsic Curvature

**Definition:** The extrinsic curvature (second fundamental form) measures how $\Sigma_t$ bends within spacetime:
$$
K_{\mu\nu} = -h^\alpha_{\ \mu} h^\beta_{\ \nu} \nabla_\alpha n_\beta = -\frac{1}{2}\mathcal{L}_n h_{\mu\nu}
$$

**Symmetry:** $K_{\mu\nu} = K_{\nu\mu}$ (symmetric tensor).

**Purely Spatial:** $K_{\mu\nu} n^\mu = 0$.

**ADM Form:** In adapted coordinates:
$$
K_{ij} = -\frac{1}{2N}\left(\partial_t h_{ij} - D_i N_j - D_j N_i\right)
$$

where $D_i$ is the covariant derivative compatible with $h_{ij}$, and $N_i = h_{ij}N^j$.

**Alternative Form:**
$$
K_{ij} = \frac{1}{2N}\left(-\dot{h}_{ij} + D_i N_j + D_j N_i\right)
$$

where $\dot{h}_{ij} = \partial_t h_{ij}$.

**Trace:** The mean curvature:
$$
K = h^{ij} K_{ij} = -\nabla_\mu n^\mu
$$

**Physical Meaning:**
- $K_{ij}$ describes the rate of change of the 3-geometry as seen by normal observers
- $K > 0$: hypersurface is expanding (outward-curving)
- $K < 0$: hypersurface is contracting (inward-curving)

### 1.5 Gauss-Codazzi Relations

The intrinsic curvature of $\Sigma_t$ (the 3-Riemann tensor ${}^{(3)}R_{ijkl}$) and the extrinsic curvature $K_{ij}$ together determine the 4-dimensional curvature.

**Gauss Equation:** Relates 4-Riemann projected onto $\Sigma$ to 3-Riemann and extrinsic curvature:
$$
{}^{(3)}R_{ijkl} = h^\mu_{\ i} h^\nu_{\ j} h^\rho_{\ k} h^\sigma_{\ l} R_{\mu\nu\rho\sigma} + K_{ik}K_{jl} - K_{il}K_{jk}
$$

**Contracted Gauss:**
$$
{}^{(3)}R + K^2 - K_{ij}K^{ij} = 2G_{\mu\nu}n^\mu n^\nu + R
$$

For vacuum ($G_{\mu\nu} = 0$):
$$
{}^{(3)}R + K^2 - K_{ij}K^{ij} = 0
$$

**Codazzi Equation (Codazzi-Mainardi):**
$$
D_j K_{ik} - D_i K_{jk} = h^\mu_{\ i} h^\nu_{\ j} h^\rho_{\ k} R_{\mu\nu\rho\sigma} n^\sigma
$$

**Contracted Codazzi:**
$$
D_j K^j_{\ i} - D_i K = h^\mu_{\ i} R_{\mu\nu} n^\nu
$$

For vacuum:
$$
D_j K^j_{\ i} - D_i K = 0
$$

**Ricci Equation:** The remaining component involving two normal projections:
$$
\mathcal{L}_n K_{ij} = -\frac{1}{N}D_i D_j N + {}^{(3)}R_{ij} + K K_{ij} - 2K_{ik}K^k_{\ j} - h^\mu_{\ i} h^\nu_{\ j} R_{\mu\nu}
$$

---

## II. CANONICAL MOMENTA AND HAMILTONIAN

### 2.1 The ADM Action

**Einstein-Hilbert Action in 3+1 Form:** Starting from:
$$
S = \frac{1}{16\pi G}\int_M R \sqrt{-g} \, d^4x
$$

Using the Gauss-Codazzi relations and discarding boundary terms:
$$
S = \frac{1}{16\pi G}\int dt \int_{\Sigma_t} d^3x \, N\sqrt{h}\left({}^{(3)}R + K_{ij}K^{ij} - K^2\right)
$$

**Lagrangian Density:**
$$
\mathcal{L} = N\sqrt{h}\left({}^{(3)}R + K_{ij}K^{ij} - K^2\right)
$$

**Time Derivatives:** Only $\dot{h}_{ij}$ appears (through $K_{ij}$). Neither $\dot{N}$ nor $\dot{N}^i$ appear.

### 2.2 Conjugate Momenta

**Momentum Conjugate to $h_{ij}$:**
$$
\pi^{ij} = \frac{\delta \mathcal{L}}{\delta \dot{h}_{ij}} = \frac{\sqrt{h}}{16\pi G}\left(K^{ij} - h^{ij}K\right)
$$

**Inverse Relation:**
$$
K_{ij} = \frac{16\pi G}{\sqrt{h}}\left(\pi_{ij} - \frac{1}{2}h_{ij}\pi\right)
$$

where $\pi = h_{ij}\pi^{ij}$.

**Momenta Conjugate to $N$ and $N^i$:**
$$
\pi_N = \frac{\delta \mathcal{L}}{\delta \dot{N}} = 0, \quad \pi^N_i = \frac{\delta \mathcal{L}}{\delta \dot{N}^i} = 0
$$

These are **primary constraints** in Dirac's language.

### 2.3 Phase Space and Poisson Brackets

**Phase Space:** The canonical data on a Cauchy surface $\Sigma$ consists of:
$$
(h_{ij}(x), \pi^{ij}(x)) \quad \text{for all } x \in \Sigma
$$

This is an infinite-dimensional phase space (field theory).

**Fundamental Poisson Brackets:**
$$
\{h_{ij}(x), \pi^{kl}(y)\} = \delta^{(k}_i \delta^{l)}_j \delta^3(x-y)
$$
$$
\{h_{ij}(x), h_{kl}(y)\} = 0, \quad \{\pi^{ij}(x), \pi^{kl}(y)\} = 0
$$

**Notation:** $\delta^{(k}_i \delta^{l)}_j = \frac{1}{2}(\delta^k_i \delta^l_j + \delta^l_i \delta^k_j)$ symmetrizes the indices.

### 2.4 The ADM Hamiltonian

**Legendre Transform:**
$$
H = \int_\Sigma d^3x \left(\pi^{ij}\dot{h}_{ij} - \mathcal{L}\right)
$$

**Result (ADM Hamiltonian):**
$$
H = \int_\Sigma d^3x \left(N\mathcal{H} + N^i\mathcal{H}_i\right) + H_{\text{boundary}}
$$

where the **Hamiltonian constraint density** is:
$$
\mathcal{H} = \frac{16\pi G}{\sqrt{h}}\left(\pi^{ij}\pi_{ij} - \frac{1}{2}\pi^2\right) - \frac{\sqrt{h}}{16\pi G}{}^{(3)}R
$$

and the **momentum constraint density** is:
$$
\mathcal{H}_i = -2D_j\pi^j_{\ i}
$$

**Boundary Terms:** For asymptotically flat spacetimes:
$$
H_{\text{boundary}} = \frac{1}{16\pi G}\oint_{\partial\Sigma} d^2S_i \left(h_{ij,j} - h_{jj,i}\right)
$$

This gives the **ADM mass** when evaluated on a solution.

### 2.5 Lapse and Shift as Lagrange Multipliers

**Key Observation:** The Hamiltonian is:
$$
H = \int_\Sigma d^3x \left(N\mathcal{H} + N^i\mathcal{H}_i\right)
$$

The lapse $N$ and shift $N^i$ appear as **Lagrange multipliers** enforcing:
$$
\mathcal{H} \approx 0, \quad \mathcal{H}_i \approx 0
$$

where "$\approx$" denotes weak equality (on the constraint surface).

**Consequence:** $N$ and $N^i$ are not dynamical variables but **gauge functions** that can be freely specified. They represent the coordinate freedom in choosing time slicing and spatial coordinates.

---

## III. CONSTRAINT EQUATIONS

### 3.1 Hamiltonian Constraint

**Statement:**
$$
\mathcal{H} = \frac{16\pi G}{\sqrt{h}}\left(\pi^{ij}\pi_{ij} - \frac{1}{2}\pi^2\right) - \frac{\sqrt{h}}{16\pi G}{}^{(3)}R = 0
$$

In geometric units ($G = 1$):
$$
\mathcal{H} = \frac{1}{\sqrt{h}}\left(\pi^{ij}\pi_{ij} - \frac{1}{2}\pi^2\right) - \sqrt{h}{}^{(3)}R = 0
$$

**Physical Meaning:** Invariance under reparametrization of time. This is the **generator of time translations** (more precisely, of deformations normal to $\Sigma$).

**Relation to Einstein Equations:**
$$
\mathcal{H} = 16\pi G \sqrt{h} \, G_{\mu\nu} n^\mu n^\nu = 0
$$

This is the $G_{00}$ component of the Einstein equations (the energy constraint).

**With Matter:**
$$
\mathcal{H} = \frac{1}{\sqrt{h}}\left(\pi^{ij}\pi_{ij} - \frac{1}{2}\pi^2\right) - \sqrt{h}{}^{(3)}R + 16\pi\sqrt{h}\rho = 0
$$

where $\rho = T_{\mu\nu}n^\mu n^\nu$ is the energy density.

### 3.2 Momentum Constraint

**Statement:**
$$
\mathcal{H}_i = -2D_j\pi^j_{\ i} = 0
$$

**Physical Meaning:** Invariance under spatial diffeomorphisms. This is the **generator of spatial coordinate transformations**.

**Relation to Einstein Equations:**
$$
\mathcal{H}_i = -16\pi G \sqrt{h} \, h_i^{\ \mu} G_{\mu\nu} n^\nu = 0
$$

These are the $G_{0i}$ components (momentum constraints).

**With Matter:**
$$
\mathcal{H}_i = -2D_j\pi^j_{\ i} + 16\pi\sqrt{h}j_i = 0
$$

where $j_i = -h_i^{\ \mu}T_{\mu\nu}n^\nu$ is the momentum density.

### 3.3 Constraint Algebra: The Dirac Algebra

The constraints form a closed algebra under Poisson brackets, but with **structure functions** (not constants).

**Define Smeared Constraints:**
$$
H[N] = \int_\Sigma d^3x \, N\mathcal{H}, \quad H[\vec{N}] = \int_\Sigma d^3x \, N^i\mathcal{H}_i
$$

**Momentum-Momentum:**
$$
\{H[\vec{M}], H[\vec{N}]\} = H[\mathcal{L}_{\vec{M}}\vec{N}]
$$

This is the Lie algebra of spatial diffeomorphisms.

**Momentum-Hamiltonian:**
$$
\{H[\vec{N}], H[M]\} = H[\mathcal{L}_{\vec{N}}M]
$$

The Hamiltonian constraint transforms as a scalar density under spatial diffeomorphisms.

**Hamiltonian-Hamiltonian:**
$$
\{H[M], H[N]\} = H[\vec{q}]
$$

where $q^i = h^{ij}(M\partial_j N - N\partial_j M)$.

**Structure Functions, Not Constants:** The coefficient $q^i$ depends on the dynamical variable $h^{ij}$. This is the **hypersurface deformation algebra**, not a Lie algebra.

**Physical Interpretation:** The algebra encodes how infinitesimal deformations of $\Sigma$ compose. Two successive normal deformations do not commute but produce a spatial diffeomorphism whose generator depends on the metric.

### 3.4 First-Class Constraints and Gauge Transformations

**Dirac's Classification:**
- **First-class constraints:** Constraints whose Poisson brackets with all other constraints vanish (weakly).
- **Second-class constraints:** Constraints with non-vanishing Poisson brackets.

**GR Constraints are First-Class:** The Hamiltonian and momentum constraints are first-class. They generate gauge transformations:
- $\mathcal{H}_i$: Generates spatial diffeomorphisms
- $\mathcal{H}$: Generates "time evolution" / normal deformations

**Gauge Orbits:** Physical states are equivalence classes under gauge transformations. Two phase space points $(h_{ij}, \pi^{ij})$ related by a gauge transformation represent the same physical spacetime.

**Counting Degrees of Freedom:**
- 6 components of $h_{ij}$ + 6 components of $\pi^{ij}$ = 12 phase space variables
- 4 first-class constraints (1 Hamiltonian + 3 momentum)
- Each first-class constraint removes 2 degrees of freedom (the constraint itself + its gauge partner)
- Physical degrees of freedom: $(12 - 2 \times 4)/2 = 2$ per space point

This matches the two polarizations of gravitational waves.

---

## IV. WHEELER-DEWITT EQUATION

### 4.1 Canonical Quantization of Gravity

**Dirac Quantization Procedure:**
1. Promote canonical variables to operators: $h_{ij} \to \hat{h}_{ij}$, $\pi^{ij} \to \hat{\pi}^{ij}$
2. Impose canonical commutation relations:
$$
[\hat{h}_{ij}(x), \hat{\pi}^{kl}(y)] = i\hbar \delta^{(k}_i \delta^{l)}_j \delta^3(x-y)
$$
3. Represent constraints as operators annihilating physical states:
$$
\hat{\mathcal{H}}\Psi = 0, \quad \hat{\mathcal{H}}_i\Psi = 0
$$

**Metric Representation:**
$$
\hat{h}_{ij} \Psi[h] = h_{ij}\Psi[h], \quad \hat{\pi}^{ij} \Psi[h] = -i\hbar\frac{\delta}{\delta h_{ij}}\Psi[h]
$$

### 4.2 The Wheeler-DeWitt Equation

**Statement:** Physical wave functionals $\Psi[h_{ij}]$ satisfy:
$$
\hat{\mathcal{H}}\Psi[h_{ij}] = 0
$$

**Explicit Form:**
$$
\left[-\hbar^2 G_{ijkl}\frac{\delta^2}{\delta h_{ij}\delta h_{kl}} - \sqrt{h}{}^{(3)}R\right]\Psi[h_{ij}] = 0
$$

where $G_{ijkl}$ is the **DeWitt supermetric**:
$$
G_{ijkl} = \frac{1}{2\sqrt{h}}(h_{ik}h_{jl} + h_{il}h_{jk} - h_{ij}h_{kl})
$$

**Interpretation:** This is the "Schrodinger equation" of quantum gravity, but without an external time parameter.

**Momentum Constraint:**
$$
\hat{\mathcal{H}}_i\Psi = -2D_j\left(\frac{\delta\Psi}{\delta h_{ij}}\right) = 0
$$

This requires $\Psi$ to be invariant under spatial diffeomorphisms: $\Psi[h_{ij}]$ depends only on the diffeomorphism equivalence class of $h_{ij}$.

### 4.3 DeWitt Superspace

**Definition:** Superspace $\mathcal{S}$ is the space of all Riemannian 3-metrics on a fixed 3-manifold $\Sigma$:
$$
\mathcal{S} = \text{Riem}(\Sigma)
$$

**Quotient Superspace:** The physical configuration space is:
$$
\mathcal{S}/\text{Diff}(\Sigma) = \text{Superspace}/\text{spatial diffeomorphisms}
$$

This is the space of 3-geometries (diffeomorphism equivalence classes of 3-metrics).

**DeWitt Supermetric:** The natural metric on superspace:
$$
ds^2_{\mathcal{S}} = \int_\Sigma d^3x \, G_{ijkl}(x) \, \delta h_{ij}(x) \, \delta h_{kl}(x)
$$

**Signature:** The DeWitt metric has **indefinite signature** (one negative direction per space point, corresponding to conformal modes). This has profound implications for the WDW equation.

**Infinite-Dimensional Issues:**
- Superspace is infinite-dimensional
- Diffeomorphism group is infinite-dimensional
- Functional derivatives require regularization
- Path integral over metrics is ill-defined

### 4.4 The Problem of Time

**The Frozen Formalism:** The Wheeler-DeWitt equation $\hat{\mathcal{H}}\Psi = 0$ has no explicit time dependence. There is no "$i\hbar\partial_t\Psi$" term.

**Why No External Time?**
- In GR, time is part of the dynamical geometry
- There is no background time structure
- The Hamiltonian constraint generates time reparametrizations, so "time evolution" is pure gauge

**Multiple Approaches:**

**1. Internal Time (Deparametrization):**
Extract a time variable from the geometry itself. For example, use the volume of the universe as time in cosmological models.

**2. Timeless Interpretation:**
Physical predictions come from relative probabilities. "What is the probability of finding configuration $A$ given configuration $B$?"

**3. Semiclassical Time:**
Time emerges semiclassically from the WKB approximation of $\Psi$.

**4. Third Quantization:**
Treat $\Psi[h]$ as a field on superspace, with its own dynamical evolution.

### 4.5 Minisuperspace Models

**Restriction to Finite Dimensions:** Assume the metric has a special form with finitely many degrees of freedom.

**FRW Minisuperspace:** Homogeneous, isotropic metrics:
$$
ds^2 = -N^2(t)dt^2 + a(t)^2 d\Omega_k^2
$$

Single degree of freedom: the scale factor $a(t)$.

**Minisuperspace WDW:**
$$
\left[-\frac{\partial^2}{\partial a^2} + V(a)\right]\psi(a) = 0
$$

where $V(a)$ depends on matter content and cosmological constant.

**Bianchi Models:** Homogeneous but anisotropic:
- Bianchi I, II, ..., IX
- Finite-dimensional minisuperspaces
- Tractable WDW equations (ODEs or low-dimensional PDEs)

**Mixmaster Universe (Bianchi IX):**
- Chaotic classical dynamics
- Quantum tunneling between classical regimes
- Potential test bed for quantum cosmology

### 4.6 WKB Approximation and Semiclassical Limit

**WKB Ansatz:**
$$
\Psi[h] = A[h]\exp\left(\frac{i}{\hbar}S[h]\right)
$$

**Leading Order ($\hbar \to 0$):**
$$
G_{ijkl}\frac{\delta S}{\delta h_{ij}}\frac{\delta S}{\delta h_{kl}} + \sqrt{h}{}^{(3)}R = 0
$$

This is the **Hamilton-Jacobi equation** for general relativity.

**Classical Limit:** The Hamilton-Jacobi function $S[h]$ generates classical spacetimes. The momentum is:
$$
\pi^{ij} = \frac{\delta S}{\delta h_{ij}}
$$

Classical GR is recovered as the eikonal limit of the WDW equation.

**Emergent Time:** In the WKB regime, one can define a time parameter along the classical trajectory in superspace. This is how "time" emerges semiclassically.

---

## LAMBDA 28 --- MASTER GAUGE + FIBER BUNDLE KERNEL

---

## V. PRINCIPAL FIBER BUNDLES

### 5.1 Definition and Structure

**Principal Bundle:** A principal fiber bundle $P(M, G)$ consists of:
- A smooth manifold $P$ (the total space)
- A smooth manifold $M$ (the base space)
- A Lie group $G$ (the structure group)
- A smooth projection $\pi: P \to M$
- A free right $G$-action on $P$: $R_g: P \to P$, $p \mapsto p \cdot g$

**Axioms:**
1. $\pi(p \cdot g) = \pi(p)$ for all $p \in P$, $g \in G$
2. The action is free and transitive on fibers: $\pi^{-1}(x) \cong G$ for all $x \in M$
3. $P$ is locally trivial: $\forall x \in M$, $\exists$ neighborhood $U$ with $\pi^{-1}(U) \cong U \times G$

**Fiber:** $\pi^{-1}(x) = G_x \cong G$

**Local Trivialization:** A diffeomorphism:
$$
\phi_\alpha: \pi^{-1}(U_\alpha) \to U_\alpha \times G
$$
such that $\phi_\alpha(p \cdot g) = (\pi(p), s_\alpha(p) \cdot g)$ for some $G$-valued function $s_\alpha$.

### 5.2 Transition Functions

**Definition:** On overlaps $U_\alpha \cap U_\beta$, the transition functions:
$$
g_{\alpha\beta}: U_\alpha \cap U_\beta \to G
$$
relate the local trivializations:
$$
\phi_\beta \circ \phi_\alpha^{-1}(x, g) = (x, g_{\alpha\beta}(x) \cdot g)
$$

**Cocycle Condition:** On triple overlaps $U_\alpha \cap U_\beta \cap U_\gamma$:
$$
g_{\alpha\gamma}(x) = g_{\alpha\beta}(x) \cdot g_{\beta\gamma}(x)
$$

**Reconstruction:** A principal bundle is uniquely determined (up to isomorphism) by its transition functions satisfying the cocycle condition.

### 5.3 Associated Vector Bundles

**Construction:** Given a principal bundle $P(M,G)$ and a representation $\rho: G \to GL(V)$, the associated bundle is:
$$
E = P \times_\rho V = (P \times V) / \sim
$$

where $(p, v) \sim (p \cdot g, \rho(g^{-1})v)$.

**Projection:** $\pi_E: E \to M$ with $\pi_E([p,v]) = \pi(p)$.

**Fiber:** Each fiber $E_x = V$ is a vector space.

**Sections:** A section $s: M \to E$ corresponds to an equivariant map $\tilde{s}: P \to V$:
$$
\tilde{s}(p \cdot g) = \rho(g^{-1})\tilde{s}(p)
$$

### 5.4 Key Examples

**Frame Bundle $FM$:**
- Base: $M$ (an $n$-manifold)
- Fiber: Frames (ordered bases) of $T_xM$
- Structure group: $GL(n, \mathbb{R})$
- Associated bundle: $TM = FM \times_\rho \mathbb{R}^n$ (tangent bundle)

**Orthonormal Frame Bundle $OM$:**
- Structure group: $O(n)$ (Riemannian) or $O(n-1,1)$ (Lorentzian)
- Requires a metric on $M$

**Spinor Bundle:**
- Structure group: $\text{Spin}(n)$ (double cover of $SO(n)$)
- Requires spin structure (topological obstruction: $w_2(M) = 0$)

**Electromagnetic Bundle:**
- Structure group: $U(1)$
- Transition functions: $g_{\alpha\beta} = e^{i\theta_{\alpha\beta}}$
- Associated line bundle: complex line bundle for charged fields

**Electroweak Bundle:**
- Structure group: $SU(2) \times U(1)$

**QCD Bundle:**
- Structure group: $SU(3)$
- Associated bundle: color triplet/octet representations

---

## VI. CONNECTIONS AND COVARIANT DERIVATIVES

### 6.1 Ehresmann Connection

**Vertical Subspace:** At $p \in P$, the vertical space is tangent to the fiber:
$$
V_pP = \ker(d\pi_p) = \{X \in T_pP : d\pi(X) = 0\}
$$

**Horizontal Subspace:** A connection is a smooth choice of horizontal complement:
$$
T_pP = H_pP \oplus V_pP
$$

**Properties:**
1. $H_p$ varies smoothly with $p$
2. $R_g$-equivariance: $H_{p \cdot g} = (dR_g)(H_p)$

**Horizontal Lift:** Given $v \in T_xM$ and $p \in \pi^{-1}(x)$, there exists a unique $\tilde{v} \in H_pP$ with $d\pi(\tilde{v}) = v$.

### 6.2 Connection 1-Form

**Definition:** A connection 1-form is $\omega \in \Omega^1(P, \mathfrak{g})$ where $\mathfrak{g}$ is the Lie algebra of $G$.

**Properties:**
1. $\omega(\xi_A) = A$ for all $A \in \mathfrak{g}$, where $\xi_A$ is the fundamental vector field generated by $A$
2. $R_g^*\omega = \text{Ad}_{g^{-1}}\omega$

**Relation to Horizontal Spaces:**
$$
H_pP = \ker(\omega_p)
$$

**Fundamental Vector Field:** For $A \in \mathfrak{g}$:
$$
\xi_A(p) = \frac{d}{dt}\bigg|_{t=0} p \cdot \exp(tA)
$$

### 6.3 Local Gauge Potential

**Local Section:** A local section $s_\alpha: U_\alpha \to P$ with $\pi \circ s_\alpha = \text{id}$.

**Gauge Potential:** The pullback of the connection form:
$$
A_\alpha = s_\alpha^*\omega \in \Omega^1(U_\alpha, \mathfrak{g})
$$

**Transformation Rule:** On overlaps, if $s_\beta = s_\alpha \cdot g_{\alpha\beta}$:
$$
A_\beta = g_{\alpha\beta}^{-1}A_\alpha g_{\alpha\beta} + g_{\alpha\beta}^{-1}dg_{\alpha\beta}
$$

This is the **gauge transformation law** for the connection.

### 6.4 Covariant Derivative on Associated Bundles

**Definition:** For a section $\psi$ of an associated bundle $E = P \times_\rho V$:
$$
D_\mu\psi = \partial_\mu\psi + A_\mu \cdot \psi
$$

where "$A_\mu \cdot \psi$" means $\rho_*(A_\mu)\psi$, with $\rho_*: \mathfrak{g} \to \text{End}(V)$ the induced Lie algebra representation.

**Properties:**
1. Leibniz rule: $D_\mu(f\psi) = (\partial_\mu f)\psi + f D_\mu\psi$
2. Linearity: $D_\mu(\psi + \phi) = D_\mu\psi + D_\mu\phi$
3. Gauge covariance: Under $\psi \to g^{-1}\psi$, we have $D_\mu\psi \to g^{-1}D_\mu\psi$

**Component Form:**
$$
(D_\mu\psi)^a = \partial_\mu\psi^a + (A_\mu)^a_{\ b}\psi^b
$$

---

## VII. CURVATURE (FIELD STRENGTH)

### 7.1 Curvature 2-Form

**Definition on $P$:**
$$
\Omega = d\omega + \frac{1}{2}[\omega, \omega]
$$

where $[\omega, \omega](X, Y) = [\omega(X), \omega(Y)]$ uses the Lie bracket on $\mathfrak{g}$.

**Properties:**
1. $\Omega$ is horizontal: $\iota_{\xi_A}\Omega = 0$
2. Equivariant: $R_g^*\Omega = \text{Ad}_{g^{-1}}\Omega$

### 7.2 Local Field Strength

**Definition:** The local curvature (field strength):
$$
F_\alpha = dA_\alpha + A_\alpha \wedge A_\alpha = s_\alpha^*\Omega
$$

**In Components:**
$$
F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]
$$

**Abelian Case ($G = U(1)$):**
$$
F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu
$$

The commutator vanishes since $\mathfrak{u}(1)$ is abelian.

**Gauge Transformation:**
$$
F_\beta = g_{\alpha\beta}^{-1}F_\alpha g_{\alpha\beta}
$$

The curvature transforms **covariantly** (homogeneously), unlike the connection.

### 7.3 Bianchi Identity

**Statement:**
$$
DF = dF + [A, F] = 0
$$

In components:
$$
D_\mu F_{\nu\rho} + D_\nu F_{\rho\mu} + D_\rho F_{\mu\nu} = 0
$$

**Abelian Case:**
$$
\partial_\mu F_{\nu\rho} + \partial_\nu F_{\rho\mu} + \partial_\rho F_{\mu\nu} = 0
$$

This is the homogeneous Maxwell equation: $\partial_{[\mu}F_{\nu\rho]} = 0$.

**Geometric Meaning:** The curvature of a connection satisfies an integrability condition automatically.

### 7.4 Yang-Mills Theory

**Yang-Mills Action:**
$$
S_{YM} = -\frac{1}{4g^2}\int_M \text{Tr}(F_{\mu\nu}F^{\mu\nu})\sqrt{-g}\,d^4x
$$

**Equations of Motion (Yang-Mills Equations):**
$$
D^\mu F_{\mu\nu} = J_\nu
$$

where $J_\nu$ is the matter current.

**Vacuum Yang-Mills:**
$$
D^\mu F_{\mu\nu} = 0
$$

Together with the Bianchi identity, these are the non-abelian Maxwell equations.

**Electromagnetism ($G = U(1)$):**
$$
\partial^\mu F_{\mu\nu} = J_\nu \quad \text{(inhomogeneous)}
$$
$$
\partial_{[\mu}F_{\nu\rho]} = 0 \quad \text{(homogeneous / Bianchi)}
$$

---

## VIII. GAUGE TRANSFORMATIONS

### 8.1 Active Gauge Transformations

**Definition:** A gauge transformation is a bundle automorphism $\phi: P \to P$ covering the identity on $M$:
$$
\pi \circ \phi = \pi
$$

**Local Form:** Represented by $g: U \to G$, acting on local sections by:
$$
s \mapsto s \cdot g
$$

### 8.2 Transformation of Connection and Curvature

**Connection:**
$$
A \mapsto g^{-1}Ag + g^{-1}dg
$$

**Infinitesimal Form:** For $g = 1 + \epsilon\Lambda + O(\epsilon^2)$:
$$
\delta A = D\Lambda = d\Lambda + [A, \Lambda]
$$

**Curvature:**
$$
F \mapsto g^{-1}Fg
$$

Curvature transforms in the **adjoint representation**.

**Infinitesimal:**
$$
\delta F = [F, \Lambda]
$$

### 8.3 Gauge Orbits

**Definition:** The gauge orbit of a connection $A$ is:
$$
\mathcal{O}_A = \{A^g : g \in \mathcal{G}\}
$$

where $\mathcal{G}$ is the group of gauge transformations.

**Physical Equivalence:** All connections in the same gauge orbit represent the same physical field configuration.

**Gauge Fixing:** Choose a representative from each orbit:
- Lorenz gauge: $\partial^\mu A_\mu = 0$
- Coulomb gauge: $\nabla \cdot \mathbf{A} = 0$
- Axial gauge: $A_3 = 0$
- Temporal gauge: $A_0 = 0$

**Gribov Copies:** In non-abelian theories, gauge conditions may not uniquely fix the gauge. Multiple solutions (Gribov copies) can exist in the same gauge orbit.

### 8.4 Moduli Space of Flat Connections

**Flat Connection:** $F = 0$, equivalently:
$$
dA + A \wedge A = 0
$$

**Holonomy Representation:** A flat connection defines a homomorphism:
$$
\rho: \pi_1(M) \to G
$$

**Moduli Space:**
$$
\mathcal{M}_{\text{flat}} = \text{Hom}(\pi_1(M), G) / G
$$

where $G$ acts by conjugation.

**Dimension:** For a surface of genus $g$ with $G$ compact:
$$
\dim \mathcal{M}_{\text{flat}} = (2g - 2)\dim G \quad \text{(for } g \geq 2\text{)}
$$

---

## IX. HOLONOMY

### 9.1 Parallel Transport

**Definition:** Given a connection $\omega$ and a curve $\gamma: [0,1] \to M$, parallel transport is a $G$-equivariant map:
$$
P_\gamma: \pi^{-1}(\gamma(0)) \to \pi^{-1}(\gamma(1))
$$

**Construction:** Lift $\gamma$ to a horizontal curve $\tilde{\gamma}$ in $P$:
$$
\omega(\dot{\tilde{\gamma}}) = 0, \quad \pi \circ \tilde{\gamma} = \gamma
$$

**Parallel Transport Equation:** For a section $\psi$ along $\gamma$:
$$
\frac{D\psi}{dt} = \frac{d\psi}{dt} + A(\dot{\gamma})\psi = 0
$$

**Solution:**
$$
\psi(t) = \mathcal{P}\exp\left(-\int_0^t A(\dot{\gamma}(s))\,ds\right)\psi(0)
$$

where $\mathcal{P}$ denotes path ordering.

### 9.2 Holonomy Group

**Definition:** The holonomy of a connection around a loop $\gamma$ based at $x$:
$$
\text{Hol}_\gamma(A) \in G
$$

given by parallel transport around the loop.

**Holonomy Group:** At a point $x \in M$:
$$
\text{Hol}_x(A) = \{\text{Hol}_\gamma(A) : \gamma \text{ is a loop based at } x\}
$$

**Properties:**
- $\text{Hol}_x(A)$ is a subgroup of $G$
- For connected $M$: $\text{Hol}_x(A)$ is independent of base point (up to conjugacy)
- Restricted holonomy: loops contractible to a point

### 9.3 Wilson Loop

**Definition:** For a representation $\rho: G \to GL(V)$:
$$
W_\rho(\gamma) = \text{Tr}_\rho(\text{Hol}_\gamma(A))
$$

**Properties:**
- Gauge invariant: $W_\rho(\gamma)$ is unchanged under gauge transformations
- Reparametrization invariant
- Observable in gauge theory

**Path Integral:** In quantum gauge theory:
$$
\langle W_\rho(\gamma) \rangle = \int \mathcal{D}A \, W_\rho(\gamma) \, e^{-S[A]}
$$

Wilson loops are order parameters for confinement.

**Area Law vs. Perimeter Law:**
- Confining phase: $\langle W(\gamma) \rangle \sim e^{-\sigma \cdot \text{Area}(\gamma)}$
- Deconfined phase: $\langle W(\gamma) \rangle \sim e^{-\mu \cdot \text{Perimeter}(\gamma)}$

### 9.4 Ambrose-Singer Theorem

**Statement:** The Lie algebra of the holonomy group equals the span of curvatures:
$$
\text{Lie}(\text{Hol}_x(A)) = \text{span}\{\Omega_p(X, Y) : p \in P_x, X, Y \in H_pP\}
$$

where $P_x$ is the horizontal path space from the fiber over $x$.

**Consequences:**
- Flat connection ($\Omega = 0$) $\Leftrightarrow$ trivial restricted holonomy
- Curvature generates infinitesimal holonomy

### 9.5 Holonomy Classification of Riemannian Manifolds

**Berger's List:** For simply-connected, irreducible, non-symmetric Riemannian manifolds, the holonomy group is one of:

| Holonomy | Dimension | Geometry |
|----------|-----------|----------|
| $SO(n)$ | $n$ | Generic Riemannian |
| $U(n)$ | $2n$ | Kahler |
| $SU(n)$ | $2n$ | Calabi-Yau (Ricci-flat Kahler) |
| $Sp(n)$ | $4n$ | Hyperkahler |
| $Sp(n) \cdot Sp(1)$ | $4n$ | Quaternion-Kahler |
| $G_2$ | 7 | Exceptional |
| $\text{Spin}(7)$ | 8 | Exceptional |

**Physical Applications:**
- $SU(3)$ holonomy: Calabi-Yau 3-folds for string compactification
- $G_2$ holonomy: M-theory compactification

---

## X. CHARACTERISTIC CLASSES AND TOPOLOGICAL INVARIANTS

### 10.1 Chern Classes

**Definition:** For a complex vector bundle $E \to M$ with curvature $F$:
$$
c(E) = \det\left(I + \frac{iF}{2\pi}\right) = 1 + c_1(E) + c_2(E) + \cdots
$$

**First Chern Class:**
$$
c_1(E) = \frac{i}{2\pi}\text{Tr}(F) \in H^2(M; \mathbb{Z})
$$

**Second Chern Class:**
$$
c_2(E) = \frac{1}{8\pi^2}\left[\text{Tr}(F \wedge F) - \text{Tr}(F)^2\right] \in H^4(M; \mathbb{Z})
$$

**Chern Number (4D):**
$$
\int_M c_2(E) = \frac{1}{8\pi^2}\int_M \text{Tr}(F \wedge F)
$$

This is the instanton number.

### 10.2 Pontryagin Classes

**Definition:** For a real vector bundle $E$ with curvature $R$:
$$
p_k(E) = \left(-\frac{1}{2\pi}\right)^{2k}\sigma_{2k}(R) \in H^{4k}(M; \mathbb{Z})
$$

where $\sigma_{2k}$ is the $2k$-th elementary symmetric polynomial in eigenvalues.

**First Pontryagin Class:**
$$
p_1(E) = -\frac{1}{8\pi^2}\text{Tr}(R \wedge R)
$$

**Relation to Chern:** For the complexification $E_\mathbb{C} = E \otimes \mathbb{C}$:
$$
c_{2k}(E_\mathbb{C}) = (-1)^k p_k(E)
$$

### 10.3 Euler Class

**Definition:** For an oriented real vector bundle $E$ of rank $n$:
$$
e(E) \in H^n(M; \mathbb{Z})
$$

**Gauss-Bonnet-Chern:**
$$
\chi(M) = \int_M e(TM)
$$

**4D Gauss-Bonnet:**
$$
\chi(M) = \frac{1}{32\pi^2}\int_M \epsilon^{\mu\nu\rho\sigma}R_{\mu\nu\alpha\beta}R_{\rho\sigma}^{\ \ \alpha\beta}\sqrt{g}\,d^4x
$$

### 10.4 Chern-Simons Theory

**Chern-Simons 3-Form:**
$$
\text{CS}(A) = A \wedge dA + \frac{2}{3}A \wedge A \wedge A
$$

**Property:**
$$
d(\text{CS}(A)) = \text{Tr}(F \wedge F)
$$

**Chern-Simons Action (3D):**
$$
S_{CS} = \frac{k}{4\pi}\int_M \text{Tr}\left(A \wedge dA + \frac{2}{3}A \wedge A \wedge A\right)
$$

**Properties:**
- Topological: independent of metric
- Gauge transformation changes action by $2\pi k \times \text{integer}$ (for compact $G$)
- Level $k$ must be integer for well-defined path integral

**Applications:**
- 3D quantum gravity
- Knot invariants (Jones polynomial)
- Topological quantum computing (anyons)

### 10.5 Instantons

**Definition:** Self-dual or anti-self-dual connections in 4D Euclidean space:
$$
F = \pm *F
$$

**Topological Charge:**
$$
Q = \frac{1}{8\pi^2}\int \text{Tr}(F \wedge F) = k \in \mathbb{Z}
$$

(the second Chern number)

**Bogomolny Bound:**
$$
S_{YM} \geq \frac{8\pi^2|k|}{g^2}
$$

Saturated by (anti-)self-dual solutions.

**BPST Instanton:** Single instanton solution on $\mathbb{R}^4$:
$$
A_\mu = \frac{\bar{\sigma}_{\mu\nu}(x-x_0)_\nu}{(x-x_0)^2 + \rho^2}
$$

with $k = 1$, centered at $x_0$ with size $\rho$.

**Moduli Space:** For $SU(2)$ with charge $k$:
$$
\dim \mathcal{M}_k = 8k - 3
$$

(ADHM construction)

### 10.6 Anomalies

**Chiral Anomaly:** For fermions coupled to gauge fields:
$$
\partial_\mu j^\mu_5 = \frac{1}{16\pi^2}\text{Tr}(F \wedge F)
$$

**Index Theorem Connection:**
$$
\text{ind}(\not{D}) = n_+ - n_- = \frac{1}{16\pi^2}\int \text{Tr}(F \wedge F)
$$

**Gauge Anomaly:** If the fermion content does not satisfy anomaly cancellation conditions, gauge invariance is broken at the quantum level. Consistency requires:
$$
\text{Tr}(T^a\{T^b, T^c\}) = 0
$$

for the generators in the fermion representation.

---

## XI. SYNTHESIS: GAUGE THEORY MEETS CANONICAL GR

### 11.1 Ashtekar Variables

**Key Insight:** Reformulate GR as an $SU(2)$ gauge theory.

**Ashtekar Connection:**
$$
A^i_a = \Gamma^i_a + \gamma K^i_a
$$

where:
- $\Gamma^i_a$ is the spin connection
- $K^i_a = K_{ab}e^{bi}$ is the extrinsic curvature
- $\gamma$ is the Barbero-Immirzi parameter

**Conjugate Variable (Densitized Triad):**
$$
E^a_i = \sqrt{h}e^a_i
$$

**Poisson Brackets:**
$$
\{A^i_a(x), E^b_j(y)\} = \gamma\delta^i_j\delta^b_a\delta^3(x-y)
$$

**Constraints Simplified:**
- Gauss constraint: $G_i = D_a E^a_i = 0$ (generates $SU(2)$ gauge transformations)
- Vector constraint: $V_a = E^b_i F^i_{ab} = 0$
- Scalar constraint: (polynomial in Ashtekar variables)

### 11.2 Loop Quantum Gravity

**Fundamental Variables:** Replace connections and triads with:
- **Holonomies:** $h_e[A] = \mathcal{P}\exp\left(\int_e A\right)$ along edges $e$
- **Fluxes:** $E_S^i = \int_S E^a_i n_a \, d^2s$ through surfaces $S$

**Spin Networks:**
- Graphs $\Gamma$ embedded in $\Sigma$
- Edges labeled by $SU(2)$ representations $j_e$
- Vertices labeled by intertwiners

**Kinematical Hilbert Space:**
$$
\mathcal{H}_{kin} = L^2(\bar{\mathcal{A}}/\mathcal{G}, d\mu_{AL})
$$

where $\bar{\mathcal{A}}$ is a distributional extension of connections and $\mu_{AL}$ is the Ashtekar-Lewandowski measure.

**Area Operator:**
$$
\hat{A}_S = 8\pi\gamma\ell_P^2\sum_{p \in S \cap \Gamma}\sqrt{j_p(j_p+1)}
$$

**Discrete Spectrum:**
$$
A_S = 8\pi\gamma\ell_P^2\sum_p\sqrt{j_p(j_p+1)}
$$

where $j_p$ are half-integers.

**Volume Operator:** Also has discrete spectrum.

### 11.3 BF Theory

**Action:**
$$
S_{BF} = \int \text{Tr}(B \wedge F)
$$

where $B$ is a Lie-algebra-valued $(n-2)$-form.

**Equations of Motion:**
$$
F = 0, \quad dB + [A, B] = 0
$$

**Relation to GR:** In 4D with $G = SO(3,1)$ or $SU(2)$:
$$
S_{Plebanski} = \int B^{IJ} \wedge F_{IJ} + \phi_{IJKL}B^{IJ} \wedge B^{KL}
$$

With appropriate constraints on $\phi$, this reduces to GR.

**Topological Nature:** Pure BF theory has no local degrees of freedom. Adding the Plebanski constraint breaks topological invariance and introduces gravitons.

---

## XII. QUICK REFERENCE CARD

### ADM Computation Flow

```
SPACETIME METRIC: g_{mu,nu}

STEP 1: CHOOSE FOLIATION
    Identify time function t, hypersurfaces Sigma_t

STEP 2: EXTRACT LAPSE AND SHIFT
    N = sqrt(-g^{00})^{-1}
    N^i = g^{0i}/g^{00}

STEP 3: COMPUTE INDUCED METRIC
    h_{ij} = g_{ij}

STEP 4: COMPUTE EXTRINSIC CURVATURE
    K_{ij} = -(1/2N)(partial_t h_{ij} - D_i N_j - D_j N_i)

STEP 5: VERIFY CONSTRAINTS
    Hamiltonian: (1/sqrt(h))(pi^{ij}pi_{ij} - (1/2)pi^2) - sqrt(h)^(3)R = 0
    Momentum: -2 D_j pi^j_i = 0

STEP 6: CANONICAL MOMENTA
    pi^{ij} = sqrt(h)(K^{ij} - h^{ij}K)
```

### Gauge Theory Computation Flow

```
PRINCIPAL BUNDLE: P(M, G) with connection omega

STEP 1: LOCAL GAUGE POTENTIAL
    A = s^* omega for local section s

STEP 2: FIELD STRENGTH
    F = dA + A wedge A
    F_{mu,nu} = partial_mu A_nu - partial_nu A_mu + [A_mu, A_nu]

STEP 3: BIANCHI IDENTITY (automatic)
    D F = d F + [A, F] = 0

STEP 4: YANG-MILLS EQUATIONS
    D^mu F_{mu,nu} = J_nu

STEP 5: HOLONOMY AROUND LOOP gamma
    Hol_gamma = P exp(-integral_gamma A)

STEP 6: WILSON LOOP
    W(gamma) = Tr(Hol_gamma)
```

### Key Formulas

```
ADM LINE ELEMENT:
    ds^2 = -N^2 dt^2 + h_{ij}(dx^i + N^i dt)(dx^j + N^j dt)

EXTRINSIC CURVATURE:
    K_{ij} = -(1/2N)(partial_t h_{ij} - D_i N_j - D_j N_i)

HAMILTONIAN CONSTRAINT:
    H = (1/sqrt(h))(pi^{ij}pi_{ij} - (1/2)pi^2) - sqrt(h)^(3)R = 0

MOMENTUM CONSTRAINT:
    H_i = -2 D_j pi^j_i = 0

WHEELER-DEWITT:
    [-hbar^2 G_{ijkl} delta^2/(delta h_{ij} delta h_{kl}) - sqrt(h)^(3)R] Psi = 0

GAUGE TRANSFORMATION:
    A -> g^{-1} A g + g^{-1} dg
    F -> g^{-1} F g

CHERN-SIMONS 3-FORM:
    CS(A) = A wedge dA + (2/3) A wedge A wedge A

INSTANTON NUMBER:
    k = (1/8pi^2) integral Tr(F wedge F)

AREA SPECTRUM (LQG):
    A = 8 pi gamma l_P^2 sum sqrt(j(j+1))
```

---

*Document generated by The Cartographer (Lambda_adm, Lambda_gauge).*
*Part of the GR-QG-Functional Kernel Fusion (Lambdas 26-30), Panepistimion Council.*
