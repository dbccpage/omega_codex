--- yaml
title: lambda_inspector_functional_analysis_reference
file_name: lambda_inspector_functional_analysis_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_inspector_functional_analysis_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Inspector: Master Functional Analysis Kernel Reference

**Lambda Kernel:** Lambda 30 (Master Functional Analysis Kernel)
**Role:** Operators + Spaces + Distributions -- the analytic infrastructure for rigorous quantum mechanics, PDE theory, and quantum gravity.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** GR-QG-Functional Kernel Fusion (Lambdas 26-30)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## I. NORMED SPACES AND BANACH SPACES

### 1.1 Normed Vector Spaces

A **normed vector space** is a pair $(X, \|\cdot\|)$ where $X$ is a vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and $\|\cdot\|: X \to [0,\infty)$ satisfies:

1. **Positive definiteness:** $\|x\| = 0 \Leftrightarrow x = 0$
2. **Homogeneity:** $\|\alpha x\| = |\alpha| \|x\|$ for all $\alpha \in \mathbb{K}$
3. **Triangle inequality:** $\|x + y\| \leq \|x\| + \|y\|$

The norm induces a metric $d(x,y) = \|x - y\|$, making $(X, d)$ a metric space.

### 1.2 Fundamental Examples

| Space | Definition | Norm |
|-------|------------|------|
| $\ell^p$ ($1 \leq p < \infty$) | $\{(x_n) : \sum |x_n|^p < \infty\}$ | $\|x\|_p = (\sum |x_n|^p)^{1/p}$ |
| $\ell^\infty$ | $\{(x_n) : \sup_n |x_n| < \infty\}$ | $\|x\|_\infty = \sup_n |x_n|$ |
| $c_0$ | $\{(x_n) \in \ell^\infty : x_n \to 0\}$ | $\|x\|_\infty$ |
| $L^p(\Omega, \mu)$ | $\{f : \int |f|^p d\mu < \infty\}$ | $\|f\|_p = (\int |f|^p d\mu)^{1/p}$ |
| $C(K)$ | Continuous functions on compact $K$ | $\|f\|_\infty = \max_{x \in K} |f(x)|$ |
| $C^k([a,b])$ | $k$-times continuously differentiable | $\|f\| = \sum_{j=0}^k \|f^{(j)}\|_\infty$ |

**Holder's inequality:** For $1/p + 1/q = 1$:
$$\|fg\|_1 \leq \|f\|_p \|g\|_q$$

**Minkowski's inequality:** $\|f + g\|_p \leq \|f\|_p + \|g\|_p$.

### 1.3 Banach Spaces

A **Banach space** is a complete normed vector space: every Cauchy sequence converges.

**Theorem (Completeness of $\ell^p$):** For $1 \leq p \leq \infty$, $\ell^p$ is complete.

*Proof sketch:* Let $(x^{(n)})$ be Cauchy in $\ell^p$. For each fixed $k$, $(x_k^{(n)})_n$ is Cauchy in $\mathbb{K}$, hence converges to some $x_k$. Define $x = (x_k)$. Show $x \in \ell^p$ and $\|x^{(n)} - x\|_p \to 0$ using Fatou's lemma on partial sums.

**Theorem (Completeness of $L^p$):** For $1 \leq p \leq \infty$, $L^p(\Omega, \mu)$ is complete (Riesz-Fischer theorem).

*Proof sketch:* Given a Cauchy sequence, extract a subsequence converging almost uniformly, then use dominated convergence.

**Theorem (Completeness of $C(K)$):** $C(K)$ is complete under the sup-norm.

*Proof:* Uniform limit of continuous functions is continuous.

### 1.4 Bounded Linear Maps and Operator Norm

A linear map $T: X \to Y$ between normed spaces is **bounded** if:
$$\|T\| := \sup_{\|x\| \leq 1} \|Tx\| < \infty$$

Equivalent characterizations:
- $\|Tx\| \leq C\|x\|$ for some $C$ and all $x$
- $T$ is Lipschitz continuous
- $T$ is continuous at $0$
- $T$ is continuous everywhere

**Notation:** $\mathcal{B}(X, Y) = \{T: X \to Y \text{ linear and bounded}\}$.

**Theorem:** If $Y$ is a Banach space, then $\mathcal{B}(X, Y)$ is a Banach space under the operator norm.

*Proof:* If $(T_n)$ is Cauchy in $\mathcal{B}(X,Y)$, for each $x$, $(T_n x)$ is Cauchy in $Y$. Define $Tx = \lim T_n x$. $T$ is linear by limit properties. Uniform convergence on the unit ball gives $\|T_n - T\| \to 0$ and $\|T\| < \infty$.

**Special case:** The dual space $X^* = \mathcal{B}(X, \mathbb{K})$ is always a Banach space.

### 1.5 Hahn-Banach Theorem

**Theorem (Hahn-Banach, Analytic Form):** Let $X$ be a real vector space, $p: X \to \mathbb{R}$ a sublinear functional ($p(\alpha x) = \alpha p(x)$ for $\alpha > 0$, $p(x+y) \leq p(x) + p(y)$). If $M \subseteq X$ is a subspace and $f: M \to \mathbb{R}$ is linear with $f(x) \leq p(x)$ on $M$, then there exists a linear extension $F: X \to \mathbb{R}$ with $F|_M = f$ and $F(x) \leq p(x)$ on $X$.

**Theorem (Hahn-Banach, Normed Space Form):** If $M \subseteq X$ is a subspace of a normed space and $f \in M^*$, then there exists $F \in X^*$ with $F|_M = f$ and $\|F\| = \|f\|$.

**Corollary (Extension from a point):** For any $x_0 \in X$ with $x_0 \neq 0$, there exists $f \in X^*$ with $f(x_0) = \|x_0\|$ and $\|f\| = 1$.

**Consequence:** The dual space $X^*$ is rich enough to separate points.

**Theorem (Geometric Hahn-Banach, Separation):** Let $A, B \subseteq X$ be disjoint convex sets. If $A$ is open, there exists $f \in X^*$ and $\alpha \in \mathbb{R}$ with:
$$\text{Re } f(a) < \alpha \leq \text{Re } f(b) \quad \forall a \in A, b \in B$$

### 1.6 Open Mapping Theorem

**Theorem (Open Mapping, Banach-Schauder):** If $X, Y$ are Banach spaces and $T: X \to Y$ is a bounded linear surjection, then $T$ is an open map (images of open sets are open).

*Proof idea:* Baire category theorem shows $T(B_X(0,1))$ contains a ball. Scaling and linearity propagate this to all open sets.

**Theorem (Bounded Inverse):** If $T: X \to Y$ is a bounded linear bijection between Banach spaces, then $T^{-1}$ is bounded.

*Proof:* $T^{-1}$ is continuous because $T$ is open.

**Corollary (Equivalent Norms):** If $\|\cdot\|_1$ and $\|\cdot\|_2$ are two complete norms on $X$ with $\|x\|_1 \leq C\|x\|_2$, then the norms are equivalent.

### 1.7 Closed Graph Theorem

**Definition:** The **graph** of $T: X \to Y$ is $\Gamma(T) = \{(x, Tx) : x \in X\} \subseteq X \times Y$. $T$ is **closed** if $\Gamma(T)$ is closed in the product topology.

Equivalently: if $x_n \to x$ and $Tx_n \to y$, then $y = Tx$.

**Theorem (Closed Graph):** If $X, Y$ are Banach spaces and $T: X \to Y$ is linear with closed graph, then $T$ is bounded.

*Application:* To show $T$ is bounded, show it has closed graph (often easier than direct estimates).

### 1.8 Uniform Boundedness Principle

**Theorem (Banach-Steinhaus):** Let $X$ be a Banach space, $Y$ a normed space, and $\{T_\alpha\}_{\alpha \in A} \subseteq \mathcal{B}(X, Y)$. If the family is pointwise bounded:
$$\sup_\alpha \|T_\alpha x\| < \infty \quad \forall x \in X$$
then it is uniformly bounded:
$$\sup_\alpha \|T_\alpha\| < \infty$$

*Proof:* Baire category. The sets $E_n = \{x : \sup_\alpha \|T_\alpha x\| \leq n\}$ are closed and cover $X$. Some $E_n$ has nonempty interior, giving uniform control.

**Application:** If $f_n \in X^*$ and $\lim_n f_n(x)$ exists for all $x$, then $f(x) = \lim f_n(x)$ defines a bounded functional with $\|f\| \leq \liminf \|f_n\|$.

### 1.9 Reflexivity

The **canonical embedding** $J: X \to X^{**}$ is defined by:
$$(Jx)(\phi) = \phi(x) \quad \text{for } \phi \in X^*$$

$J$ is always an isometric embedding: $\|Jx\| = \|x\|$ (Hahn-Banach).

**Definition:** $X$ is **reflexive** if $J$ is surjective, i.e., $X \cong X^{**}$ canonically.

**Theorem:**
- $\ell^p$ is reflexive for $1 < p < \infty$. Its dual is $\ell^q$ where $1/p + 1/q = 1$.
- $L^p(\mu)$ is reflexive for $1 < p < \infty$.
- $\ell^1$, $\ell^\infty$, $c_0$, $L^1$, $L^\infty$, $C(K)$ are NOT reflexive.

**Dual space table:**
| Space | Dual |
|-------|------|
| $\ell^p$ ($1 < p < \infty$) | $\ell^q$ |
| $\ell^1$ | $\ell^\infty$ |
| $c_0$ | $\ell^1$ |
| $L^p(\mu)$ ($1 < p < \infty$) | $L^q(\mu)$ |
| $L^1(\mu)$ ($\sigma$-finite) | $L^\infty(\mu)$ |

---

## II. HILBERT SPACES

### 2.1 Inner Product Spaces

An **inner product** on a complex vector space $H$ is a map $\langle \cdot, \cdot \rangle: H \times H \to \mathbb{C}$ satisfying:

1. **Conjugate symmetry:** $\langle y, x \rangle = \overline{\langle x, y \rangle}$
2. **Linearity in second argument:** $\langle x, \alpha y + \beta z \rangle = \alpha \langle x, y \rangle + \beta \langle x, z \rangle$
3. **Positive definiteness:** $\langle x, x \rangle \geq 0$ with equality iff $x = 0$

(Convention: linear in second argument, conjugate-linear in first. Physics convention is opposite.)

**Induced norm:** $\|x\| = \sqrt{\langle x, x \rangle}$.

**Cauchy-Schwarz inequality:** $|\langle x, y \rangle| \leq \|x\| \|y\|$, with equality iff $x, y$ are linearly dependent.

**Parallelogram law:**
$$\|x + y\|^2 + \|x - y\|^2 = 2\|x\|^2 + 2\|y\|^2$$

**Theorem (Characterization):** A norm on a vector space comes from an inner product if and only if it satisfies the parallelogram law. The inner product is recovered via polarization:
$$\langle x, y \rangle = \frac{1}{4}\left(\|x+y\|^2 - \|x-y\|^2 + i\|x+iy\|^2 - i\|x-iy\|^2\right)$$

**Definition:** A **Hilbert space** is a complete inner product space.

### 2.2 Fundamental Examples

| Space | Inner Product | Physical Interpretation |
|-------|---------------|------------------------|
| $\mathbb{C}^n$ | $\langle x, y \rangle = \sum_k \bar{x}_k y_k$ | Finite-dimensional QM |
| $\ell^2$ | $\langle x, y \rangle = \sum_n \bar{x}_n y_n$ | Countable basis QM |
| $L^2(\Omega, \mu)$ | $\langle f, g \rangle = \int \bar{f} g \, d\mu$ | Wavefunctions |
| Fock space $\mathcal{F}$ | Direct sum structure | Quantum field theory |

**Quantum mechanics:** The state space is $L^2(\mathbb{R}^3)$ for a single particle. $|\psi(x)|^2$ is the probability density.

### 2.3 Riesz Representation Theorem

**Theorem (Riesz-Frechet):** Let $H$ be a Hilbert space. For every $\phi \in H^*$, there exists a unique $y \in H$ such that:
$$\phi(x) = \langle y, x \rangle \quad \forall x \in H$$
Moreover, $\|y\| = \|\phi\|$.

*Proof:* If $\phi \neq 0$, let $M = \ker \phi$. Take $z \in M^\perp$ with $\|z\| = 1$. Set $y = \overline{\phi(z)} z$. Then $\phi(x) = \langle y, x \rangle$ by direct verification.

**Consequence:** $H^* \cong H$ isometrically (antilinearly). Hilbert spaces are self-dual.

**Bra-ket notation (Dirac):** $|\psi\rangle \in H$, $\langle\phi| \in H^*$, $\langle\phi|\psi\rangle = \langle\phi, \psi\rangle$.

### 2.4 Orthogonal Decomposition

**Theorem (Projection Theorem):** Let $M \subseteq H$ be a closed subspace. For every $x \in H$, there exists a unique decomposition:
$$x = m + m^\perp$$
where $m \in M$ and $m^\perp \in M^\perp = \{y : \langle y, z \rangle = 0 \; \forall z \in M\}$.

The map $P_M: x \mapsto m$ is the **orthogonal projection** onto $M$.

**Properties of $P_M$:**
- $P_M^2 = P_M$ (idempotent)
- $P_M^* = P_M$ (self-adjoint)
- $\|P_M\| = 1$ (if $M \neq \{0\}$)
- $P_{M^\perp} = I - P_M$

**Corollary:** $H = M \oplus M^\perp$ for any closed subspace $M$.

### 2.5 Orthonormal Bases

An **orthonormal system** $\{e_\alpha\}_{\alpha \in A}$ satisfies $\langle e_\alpha, e_\beta \rangle = \delta_{\alpha\beta}$.

An **orthonormal basis** (ONB, Hilbert basis) is a maximal orthonormal system.

**Theorem (Parseval's Identity):** If $\{e_n\}$ is an ONB, then for all $x \in H$:
$$\|x\|^2 = \sum_n |\langle e_n, x \rangle|^2$$

**Theorem (Bessel's Inequality):** For any orthonormal system $\{e_n\}$:
$$\sum_n |\langle e_n, x \rangle|^2 \leq \|x\|^2$$

**Theorem (Expansion):** If $\{e_n\}$ is an ONB:
$$x = \sum_n \langle e_n, x \rangle e_n$$
(convergence in the Hilbert space norm).

**Hilbert dimension:** The cardinality of any ONB. All ONBs have the same cardinality. A Hilbert space is separable iff its dimension is countable.

**Example (Fourier basis):** In $L^2([0, 2\pi])$, $\{e_n(x) = \frac{1}{\sqrt{2\pi}} e^{inx}\}_{n \in \mathbb{Z}}$ is an ONB.

---

## III. BOUNDED OPERATORS ON HILBERT SPACES

### 3.1 Adjoint Operator

**Definition:** For $A \in \mathcal{B}(H)$, the **adjoint** $A^*$ is the unique operator satisfying:
$$\langle A^*x, y \rangle = \langle x, Ay \rangle \quad \forall x, y \in H$$

Existence follows from Riesz representation: $y \mapsto \langle x, Ay \rangle$ is a bounded functional.

**Properties:**
- $(A^*)^* = A$
- $(AB)^* = B^* A^*$
- $(\alpha A + \beta B)^* = \bar{\alpha} A^* + \bar{\beta} B^*$
- $\|A^*\| = \|A\|$
- $\|A^* A\| = \|A\|^2$

**Matrix representation:** If $A_{ij} = \langle e_i, Ae_j \rangle$, then $(A^*)_{ij} = \overline{A_{ji}}$.

### 3.2 Special Classes of Operators

| Class | Definition | Properties |
|-------|------------|------------|
| Self-adjoint | $A = A^*$ | Spectrum real, orthogonal eigenvectors |
| Normal | $AA^* = A^*A$ | Unitarily diagonalizable (spectral theorem) |
| Unitary | $UU^* = U^*U = I$ | Preserves inner product, $\|Ux\| = \|x\|$ |
| Positive | $\langle x, Ax \rangle \geq 0$ $\forall x$ | Equivalent to $A = B^*B$ for some $B$ |
| Projection | $P^2 = P = P^*$ | Orthogonal projection onto $\text{ran } P$ |
| Isometry | $\|Ux\| = \|x\|$ $\forall x$ | $U^*U = I$ (but $UU^* \neq I$ possible) |

**Quantum mechanics:**
- Observables are self-adjoint operators
- Time evolution is unitary: $U(t) = e^{-iHt/\hbar}$
- States are positive operators with trace 1 (density matrices)

### 3.3 Compact Operators

**Definition:** $K: H \to H$ is **compact** if the image of the unit ball has compact closure, i.e., $\overline{K(B_H(0,1))}$ is compact.

Equivalent: every bounded sequence $(x_n)$ has a subsequence with $(Kx_{n_k})$ convergent.

**Properties:**
- Finite-rank operators are compact
- Compact operators form a closed two-sided ideal in $\mathcal{B}(H)$
- $K$ compact $\Rightarrow$ $K^*$ compact
- Compact operators are the norm limit of finite-rank operators (in separable $H$)

### 3.4 Hilbert-Schmidt and Trace Class

**Hilbert-Schmidt operators:** $A$ is Hilbert-Schmidt if for some (hence any) ONB $\{e_n\}$:
$$\|A\|_{HS}^2 := \sum_n \|Ae_n\|^2 < \infty$$

Properties:
- $\|A\|_{HS}^2 = \sum_{m,n} |A_{mn}|^2 = \text{tr}(A^*A)$
- Hilbert-Schmidt $\Rightarrow$ compact
- The Hilbert-Schmidt operators form a Hilbert space with $\langle A, B \rangle_{HS} = \text{tr}(A^*B)$

**Trace class operators:** $A$ is trace class if:
$$\|A\|_1 := \text{tr}|A| = \text{tr}\sqrt{A^*A} < \infty$$

Properties:
- Trace class $\subset$ Hilbert-Schmidt $\subset$ compact
- For trace class: $\text{tr}(A) = \sum_n \langle e_n, Ae_n \rangle$ is absolutely convergent and basis-independent
- $\text{tr}(AB) = \text{tr}(BA)$ for trace class $A$ and bounded $B$

### 3.5 Spectral Theorem for Compact Self-Adjoint Operators

**Theorem (Spectral Theorem, Compact Self-Adjoint):** Let $K$ be a compact self-adjoint operator on a separable Hilbert space $H$. Then:

1. The spectrum $\sigma(K)$ consists of eigenvalues accumulating only at $0$ (if infinite)
2. All eigenvalues are real
3. Eigenvectors for distinct eigenvalues are orthogonal
4. There exists an ONB $\{e_n\}$ of eigenvectors with $Ke_n = \lambda_n e_n$
5. $K = \sum_n \lambda_n \langle e_n, \cdot \rangle e_n$ (convergence in operator norm)

**Min-max principle (Courant-Fischer):** Order eigenvalues $|\lambda_1| \geq |\lambda_2| \geq \cdots$. Then:
$$|\lambda_k| = \min_{\dim V = k-1} \max_{x \perp V, \|x\|=1} |\langle x, Kx \rangle|$$

### 3.6 Spectral Theorem for Bounded Self-Adjoint Operators

**Theorem (Spectral Theorem, Bounded Self-Adjoint):** Let $A$ be a bounded self-adjoint operator on $H$. There exists a unique projection-valued measure $E$ on $\mathbb{R}$ such that:
$$A = \int_{\sigma(A)} \lambda \, dE(\lambda)$$

**Projection-valued measure (PVM):** A map $E: \mathcal{B}(\mathbb{R}) \to \mathcal{B}(H)$ where:
- Each $E(\Delta)$ is an orthogonal projection
- $E(\emptyset) = 0$, $E(\mathbb{R}) = I$
- $E(\Delta_1 \cap \Delta_2) = E(\Delta_1)E(\Delta_2)$
- $E(\bigcup_n \Delta_n) = \sum_n E(\Delta_n)$ (strong convergence) for disjoint $\Delta_n$

**Interpretation:**
- $E(\Delta)$ projects onto the eigenspace for eigenvalues in $\Delta$
- $\|E(\Delta)x\|^2 = \langle x, E(\Delta)x \rangle$ is the probability that measurement yields a value in $\Delta$

### 3.7 Functional Calculus

**Definition:** For bounded self-adjoint $A$ with spectral measure $E$ and measurable $f: \sigma(A) \to \mathbb{C}$:
$$f(A) = \int_{\sigma(A)} f(\lambda) \, dE(\lambda)$$

**Properties:**
- $(f + g)(A) = f(A) + g(A)$
- $(fg)(A) = f(A)g(A)$
- $\overline{f}(A) = f(A)^*$
- If $f$ is bounded, $\|f(A)\| = \sup_{\lambda \in \sigma(A)} |f(\lambda)|$
- $f(\lambda) = \lambda$ gives $f(A) = A$
- $f(\lambda) = e^{i\lambda t}$ gives $f(A) = e^{iAt}$ (unitary group)

---

## IV. UNBOUNDED OPERATORS

### 4.1 Domain Issues

**Motivation:** Key operators in QM (position, momentum, Hamiltonian) cannot be bounded. The position operator $(\hat{x}\psi)(x) = x\psi(x)$ has no upper bound on $\|\hat{x}\psi\|/\|\psi\|$.

**Definition:** An **unbounded operator** is a linear map $A: \mathcal{D}(A) \to H$ where the **domain** $\mathcal{D}(A) \subsetneq H$ is a linear subspace.

$A$ is **densely defined** if $\overline{\mathcal{D}(A)} = H$. This is required for defining the adjoint.

### 4.2 Closed and Closable Operators

**Definition:** The **graph** of $A$ is $\Gamma(A) = \{(x, Ax) : x \in \mathcal{D}(A)\} \subseteq H \times H$.

$A$ is **closed** if $\Gamma(A)$ is closed in $H \times H$.

Equivalently: if $x_n \in \mathcal{D}(A)$, $x_n \to x$, and $Ax_n \to y$, then $x \in \mathcal{D}(A)$ and $Ax = y$.

$A$ is **closable** if $\overline{\Gamma(A)}$ is the graph of an operator (the **closure** $\bar{A}$).

**Criterion:** $A$ is closable iff $(0, y) \in \overline{\Gamma(A)} \Rightarrow y = 0$.

### 4.3 Adjoint of Unbounded Operators

**Definition:** For densely defined $A$, define:
$$\mathcal{D}(A^*) = \{y \in H : x \mapsto \langle y, Ax \rangle \text{ is bounded on } \mathcal{D}(A)\}$$

For $y \in \mathcal{D}(A^*)$, Riesz representation gives unique $A^*y$ with $\langle A^*y, x \rangle = \langle y, Ax \rangle$.

**Key facts:**
- $A^*$ is always closed
- $A$ closable $\Leftrightarrow$ $A^*$ densely defined
- $\bar{A} = A^{**}$ when $A$ is closable

### 4.4 Symmetric vs. Self-Adjoint

**Definition:**
- $A$ is **symmetric** if $\langle Ax, y \rangle = \langle x, Ay \rangle$ for all $x, y \in \mathcal{D}(A)$
- Equivalently: $A \subseteq A^*$ (meaning $\mathcal{D}(A) \subseteq \mathcal{D}(A^*)$ and $A^*|_{\mathcal{D}(A)} = A$)
- $A$ is **self-adjoint** if $A = A^*$ (including $\mathcal{D}(A) = \mathcal{D}(A^*)$)

**Critical distinction:** Symmetric $\neq$ self-adjoint for unbounded operators!

**Example:** On $L^2([0,1])$, let $A = -i\frac{d}{dx}$ with various domains:
- $\mathcal{D}_0 = \{\psi \in H^1[0,1] : \psi(0) = \psi(1) = 0\}$: $A$ symmetric, not self-adjoint
- $\mathcal{D}_\theta = \{\psi \in H^1[0,1] : \psi(1) = e^{i\theta}\psi(0)\}$: $A$ self-adjoint

Different boundary conditions give different self-adjoint extensions!

### 4.5 Deficiency Indices and Self-Adjoint Extensions (von Neumann Theory)

**Definition:** For symmetric $A$, the **deficiency subspaces** are:
$$\mathcal{N}_\pm = \ker(A^* \mp i) = \{y \in \mathcal{D}(A^*) : A^*y = \pm iy\}$$

The **deficiency indices** are $n_\pm = \dim \mathcal{N}_\pm$.

**Theorem (von Neumann):**
1. $A$ is essentially self-adjoint (has unique self-adjoint extension) $\Leftrightarrow$ $n_+ = n_- = 0$
2. $A$ has self-adjoint extensions $\Leftrightarrow$ $n_+ = n_-$
3. If $n_+ = n_- = n < \infty$, self-adjoint extensions are parameterized by unitary maps $U: \mathcal{N}_+ \to \mathcal{N}_-$

**Physical interpretation:** Deficiency indices encode boundary condition ambiguity. Different self-adjoint extensions correspond to different physics (e.g., particle confined to half-line with different boundary behavior at origin).

### 4.6 Essential Self-Adjointness

**Definition:** $A$ is **essentially self-adjoint** if its closure $\bar{A}$ is self-adjoint, i.e., $n_+ = n_- = 0$.

**Criterion (Nelson):** If $A$ is symmetric and there exists a dense set of analytic vectors for $A$, then $A$ is essentially self-adjoint.

**Criterion (Kato):** If $A$ is symmetric and bounded below ($\langle x, Ax \rangle \geq c\|x\|^2$), and $\text{ran}(A - \lambda I)$ is dense for some $\lambda < c$, then $A$ is essentially self-adjoint.

### 4.7 Spectral Theorem for Unbounded Self-Adjoint Operators

**Theorem (Spectral Theorem, Unbounded):** Let $A$ be self-adjoint (possibly unbounded). There exists a unique projection-valued measure $E$ on $\mathbb{R}$ such that:
$$A = \int_{-\infty}^{\infty} \lambda \, dE(\lambda)$$

with domain:
$$\mathcal{D}(A) = \left\{x \in H : \int_{-\infty}^{\infty} \lambda^2 \, d\langle x, E(\lambda)x \rangle < \infty\right\}$$

**Functional calculus:** For measurable $f: \mathbb{R} \to \mathbb{C}$:
$$f(A) = \int f(\lambda) \, dE(\lambda)$$
$$\mathcal{D}(f(A)) = \left\{x : \int |f(\lambda)|^2 \, d\langle x, E(\lambda)x \rangle < \infty\right\}$$

### 4.8 Stone's Theorem

**Theorem (Stone):** There is a one-to-one correspondence between:
- Strongly continuous one-parameter unitary groups $\{U(t)\}_{t \in \mathbb{R}}$
- Self-adjoint operators $A$

given by $U(t) = e^{itA}$ and $A = \left.\frac{1}{i}\frac{d}{dt}U(t)\right|_{t=0}$ (strong derivative).

The domain $\mathcal{D}(A) = \{x : \lim_{t \to 0} \frac{U(t)x - x}{t} \text{ exists}\}$.

**Quantum mechanics:** The Hamiltonian $H$ generates time evolution: $|\psi(t)\rangle = e^{-iHt/\hbar}|\psi(0)\rangle$.

### 4.9 Fundamental Operators in Quantum Mechanics

**Position operator:** $(\hat{x}\psi)(x) = x\psi(x)$ on $L^2(\mathbb{R})$
- Domain: $\mathcal{D}(\hat{x}) = \{\psi \in L^2 : x\psi(x) \in L^2\}$
- Self-adjoint with purely continuous spectrum $\sigma(\hat{x}) = \mathbb{R}$

**Momentum operator:** $(\hat{p}\psi)(x) = -i\hbar\frac{d\psi}{dx}$ on $L^2(\mathbb{R})$
- Domain: $\mathcal{D}(\hat{p}) = H^1(\mathbb{R})$ (Sobolev space)
- Self-adjoint with purely continuous spectrum $\sigma(\hat{p}) = \mathbb{R}$
- Generates translations: $e^{ia\hat{p}/\hbar}\psi(x) = \psi(x+a)$

**Canonical commutation relation:** $[\hat{x}, \hat{p}] = i\hbar I$ on appropriate domain.

**Free particle Hamiltonian:** $H_0 = \frac{\hat{p}^2}{2m} = -\frac{\hbar^2}{2m}\frac{d^2}{dx^2}$
- Domain: $\mathcal{D}(H_0) = H^2(\mathbb{R})$
- Self-adjoint with $\sigma(H_0) = [0, \infty)$

---

## V. SPECTRAL THEORY

### 5.1 Resolvent and Spectrum

**Definition:** For operator $A$ on Banach space $X$:
- **Resolvent set:** $\rho(A) = \{\lambda \in \mathbb{C} : (A - \lambda I)^{-1} \in \mathcal{B}(X)\}$
- **Spectrum:** $\sigma(A) = \mathbb{C} \setminus \rho(A)$
- **Resolvent:** $R(\lambda, A) = (A - \lambda I)^{-1}$ for $\lambda \in \rho(A)$

**Properties:**
- $\rho(A)$ is open, $\sigma(A)$ is closed
- For bounded $A$: $\sigma(A) \subseteq \{\lambda : |\lambda| \leq \|A\|\}$ (compact)
- **Spectral radius:** $r(A) = \sup\{|\lambda| : \lambda \in \sigma(A)\} = \lim_{n \to \infty} \|A^n\|^{1/n}$

**Resolvent identity:**
$$R(\lambda, A) - R(\mu, A) = (\mu - \lambda)R(\lambda, A)R(\mu, A)$$

### 5.2 Classification of Spectrum

**Point spectrum:** $\sigma_p(A) = \{\lambda : \ker(A - \lambda I) \neq \{0\}\}$ (eigenvalues)

**Continuous spectrum:** $\sigma_c(A) = \{\lambda \notin \sigma_p(A) : \overline{\text{ran}(A - \lambda I)} = H, \text{ran}(A - \lambda I) \neq H\}$

**Residual spectrum:** $\sigma_r(A) = \{\lambda \notin \sigma_p(A) : \overline{\text{ran}(A - \lambda I)} \neq H\}$

**Decomposition:** $\sigma(A) = \sigma_p(A) \sqcup \sigma_c(A) \sqcup \sigma_r(A)$ (disjoint union).

### 5.3 Spectrum of Self-Adjoint Operators

**Theorem:** For self-adjoint $A$:
1. $\sigma(A) \subseteq \mathbb{R}$
2. $\sigma_r(A) = \emptyset$
3. Eigenvectors for distinct eigenvalues are orthogonal
4. Approximate point spectrum: $\lambda \in \sigma(A)$ iff $\exists (x_n)$ with $\|x_n\| = 1$ and $\|(A - \lambda)x_n\| \to 0$

**Physical meaning:** Observable measurements yield only real values.

### 5.4 Essential Spectrum

**Definition:** The **essential spectrum** $\sigma_{ess}(A)$ is the set of $\lambda$ such that $A - \lambda I$ is not Fredholm (roughly: infinite-dimensional kernel or cokernel, or non-closed range).

Equivalently: $\lambda \notin \sigma_{ess}(A)$ iff $\lambda$ is an isolated eigenvalue of finite multiplicity.

**Weyl's Theorem:** $\sigma_{ess}(A)$ is invariant under compact perturbations:
$$\sigma_{ess}(A + K) = \sigma_{ess}(A) \quad \text{for } K \text{ compact}$$

**Physical interpretation:** Essential spectrum represents continuous energy bands; compact perturbations can only add/remove isolated eigenvalues.

### 5.5 Spectral Measures and Spectral Integral

For self-adjoint $A$ with PVM $E$:
$$\langle x, Ax \rangle = \int_{\mathbb{R}} \lambda \, d\mu_x(\lambda)$$
where $\mu_x(\Delta) = \langle x, E(\Delta)x \rangle$ is a positive measure.

**Spectral integral:** For measurable $f$:
$$\langle x, f(A)y \rangle = \int_{\mathbb{R}} f(\lambda) \, d\langle x, E(\lambda)y \rangle$$

**RAGE Theorem (Quantum Dynamics):** For self-adjoint $H$, if $\psi$ is in the continuous spectral subspace, then for any compact $K$:
$$\lim_{T \to \infty} \frac{1}{T} \int_0^T \|K e^{-iHt}\psi\|^2 \, dt = 0$$
(States spread out over time under continuous spectrum).

### 5.6 Min-Max Characterization (Courant-Fischer)

**Theorem (Courant-Fischer):** Let $A$ be self-adjoint bounded below with discrete spectrum $\lambda_1 \leq \lambda_2 \leq \cdots$ (counting multiplicity). Then:

$$\lambda_k = \min_{\substack{V \subseteq \mathcal{D}(A) \\ \dim V = k}} \max_{\substack{x \in V \\ x \neq 0}} \frac{\langle x, Ax \rangle}{\langle x, x \rangle}$$

$$\lambda_k = \max_{\substack{W \subseteq H \\ \dim W = k-1}} \min_{\substack{x \in \mathcal{D}(A), x \perp W \\ x \neq 0}} \frac{\langle x, Ax \rangle}{\langle x, x \rangle}$$

**Applications:**
- Variational estimates of ground state energy
- Comparison theorems: if $A \leq B$, then $\lambda_k(A) \leq \lambda_k(B)$
- Domain monotonicity: enlarging domain lowers eigenvalues

### 5.7 Perturbation Theory

**Theorem (Kato-Rellich):** Let $A$ be self-adjoint and $B$ symmetric with $\mathcal{D}(A) \subseteq \mathcal{D}(B)$ satisfying:
$$\|Bx\| \leq a\|Ax\| + b\|x\| \quad \text{for some } a < 1, b \geq 0$$
Then $A + B$ is self-adjoint on $\mathcal{D}(A)$.

**Analytic perturbation theory:** If $A(\epsilon) = A_0 + \epsilon A_1 + \epsilon^2 A_2 + \cdots$ with appropriate domain conditions, eigenvalues and eigenvectors are analytic in $\epsilon$ near isolated eigenvalues of $A_0$.

**Weyl's asymptotic formula:** For the Laplacian on domain $\Omega \subseteq \mathbb{R}^n$ with Dirichlet boundary conditions:
$$N(\lambda) = \#\{\lambda_k \leq \lambda\} \sim \frac{\omega_n |\Omega|}{(2\pi)^n} \lambda^{n/2}$$
as $\lambda \to \infty$, where $\omega_n$ is the volume of the unit ball.

---

## VI. DISTRIBUTION THEORY

### 6.1 Test Function Spaces

**Space $\mathcal{D}(\Omega) = C_c^\infty(\Omega)$:** Smooth functions with compact support in open $\Omega \subseteq \mathbb{R}^n$.

**LF-topology:** $\phi_n \to \phi$ in $\mathcal{D}(\Omega)$ iff:
1. All $\phi_n$ have support in a fixed compact $K \subset \Omega$
2. $\partial^\alpha \phi_n \to \partial^\alpha \phi$ uniformly for all multi-indices $\alpha$

**Schwartz space $\mathcal{S}(\mathbb{R}^n)$:** Smooth functions with rapid decay:
$$\mathcal{S} = \{\phi \in C^\infty(\mathbb{R}^n) : \sup_x |x^\alpha \partial^\beta \phi(x)| < \infty \; \forall \alpha, \beta\}$$

Seminorms: $\|\phi\|_{\alpha,\beta} = \sup_x |x^\alpha \partial^\beta \phi(x)|$.

**Inclusions:** $\mathcal{D}(\mathbb{R}^n) \subset \mathcal{S}(\mathbb{R}^n) \subset L^p(\mathbb{R}^n)$ (all dense).

### 6.2 Distributions

**Definition:** A **distribution** on $\Omega$ is a continuous linear functional $T: \mathcal{D}(\Omega) \to \mathbb{C}$.

The space of distributions is $\mathcal{D}'(\Omega) = (\mathcal{D}(\Omega))^*$.

**Tempered distributions:** $\mathcal{S}'(\mathbb{R}^n) = (\mathcal{S}(\mathbb{R}^n))^*$. Includes distributions of at most polynomial growth.

**Notation:** $\langle T, \phi \rangle$ or $T(\phi)$ for the pairing.

**Examples:**
- Regular distributions: $f \in L^1_{loc}$ defines $T_f(\phi) = \int f\phi$
- Dirac delta: $\delta_a(\phi) = \phi(a)$
- Principal value: $\text{p.v.}\frac{1}{x}(\phi) = \lim_{\epsilon \to 0} \int_{|x|>\epsilon} \frac{\phi(x)}{x} dx$
- Derivatives of delta: $\delta^{(k)}(\phi) = (-1)^k \phi^{(k)}(0)$

### 6.3 Operations on Distributions

**Differentiation:**
$$\langle \partial^\alpha T, \phi \rangle = (-1)^{|\alpha|} \langle T, \partial^\alpha \phi \rangle$$

No smoothness required! Every distribution is infinitely differentiable.

**Example:** $\frac{d}{dx}H(x) = \delta(x)$ where $H$ is the Heaviside step function.

**Multiplication by smooth functions:** For $a \in C^\infty$:
$$\langle aT, \phi \rangle = \langle T, a\phi \rangle$$

**Convolution:** For $T \in \mathcal{E}'$ (compact support) and $S \in \mathcal{D}'$:
$$\langle T * S, \phi \rangle = \langle T_x \otimes S_y, \phi(x+y) \rangle$$

Key property: $\partial^\alpha(T * S) = (\partial^\alpha T) * S = T * (\partial^\alpha S)$.

**Delta convolution:** $T * \delta = T$ (identity for convolution).

### 6.4 Fundamental Solutions

**Definition:** A **fundamental solution** (Green's function) for differential operator $L$ is a distribution $E$ satisfying:
$$LE = \delta$$

**Solution of $Lu = f$:** If $E$ is a fundamental solution and $f \in \mathcal{E}'$:
$$u = E * f \quad \Rightarrow \quad Lu = (LE) * f = \delta * f = f$$

**Examples:**

| Operator $L$ | Fundamental Solution $E$ |
|--------------|--------------------------|
| $\frac{d}{dx}$ | $H(x)$ (Heaviside) |
| $\frac{d^2}{dx^2}$ | $\frac{1}{2}|x|$ |
| $\Delta$ in $\mathbb{R}^3$ | $-\frac{1}{4\pi|x|}$ |
| $\Delta$ in $\mathbb{R}^2$ | $\frac{1}{2\pi}\log|x|$ |
| $\Box = \partial_t^2 - \Delta$ | $\frac{\delta(t-|x|)}{4\pi|x|}$ (retarded) |
| $\partial_t - \Delta$ (heat) | $\frac{H(t)}{(4\pi t)^{n/2}}e^{-|x|^2/4t}$ |

### 6.5 Fourier Transform

**On $\mathcal{S}(\mathbb{R}^n)$:**
$$\hat{\phi}(\xi) = \mathcal{F}\phi(\xi) = \int_{\mathbb{R}^n} e^{-2\pi i x \cdot \xi} \phi(x) \, dx$$

**Inverse:**
$$\phi(x) = \int_{\mathbb{R}^n} e^{2\pi i x \cdot \xi} \hat{\phi}(\xi) \, d\xi$$

**Properties:**
| Operation | Fourier Transform |
|-----------|-------------------|
| $\partial^\alpha \phi$ | $(2\pi i \xi)^\alpha \hat{\phi}$ |
| $x^\alpha \phi$ | $\left(\frac{1}{2\pi i}\right)^{|\alpha|} \partial^\alpha \hat{\phi}$ |
| $\phi * \psi$ | $\hat{\phi} \cdot \hat{\psi}$ |
| $\phi \cdot \psi$ | $\hat{\phi} * \hat{\psi}$ |
| Translation by $a$ | $e^{-2\pi i a \cdot \xi} \hat{\phi}$ |
| Dilation $\phi(\lambda x)$ | $|\lambda|^{-n} \hat{\phi}(\xi/\lambda)$ |

**Plancherel theorem:** $\|\hat{\phi}\|_{L^2} = \|\phi\|_{L^2}$. The Fourier transform extends to a unitary operator on $L^2(\mathbb{R}^n)$.

**On tempered distributions:** $\langle \hat{T}, \phi \rangle = \langle T, \hat{\phi} \rangle$ defines $\mathcal{F}: \mathcal{S}' \to \mathcal{S}'$.

**Examples:**
- $\hat{\delta} = 1$ (constant function)
- $\hat{1} = \delta$
- $\widehat{e^{-\pi|x|^2}} = e^{-\pi|\xi|^2}$ (Gaussian is eigenfunction)

### 6.6 Elliptic Regularity

**Definition:** Differential operator $L = \sum_{|\alpha| \leq m} a_\alpha(x) \partial^\alpha$ is **elliptic** if its principal symbol $\sigma_m(L)(x,\xi) = \sum_{|\alpha|=m} a_\alpha(x) \xi^\alpha$ satisfies $\sigma_m(L)(x,\xi) \neq 0$ for $\xi \neq 0$.

**Theorem (Elliptic Regularity):** If $L$ is elliptic with smooth coefficients and $Lu = f$ in $\mathcal{D}'(\Omega)$:
- If $f \in C^\infty(\Omega)$, then $u \in C^\infty(\Omega)$
- If $f \in H^s_{loc}(\Omega)$, then $u \in H^{s+m}_{loc}(\Omega)$

**Weyl's Lemma:** If $\Delta u = 0$ distributionally, then $u$ is smooth (harmonic).

### 6.7 Distributions in General Relativity

**Jump conditions:** Across a hypersurface $\Sigma$ where metric has discontinuous derivatives, curvature contains delta-function contributions.

**Israel junction conditions:** For spacetime glued along $\Sigma$:
$$[K_{ij}] - h_{ij}[K] = 8\pi G S_{ij}$$
where $[K_{ij}]$ is the jump in extrinsic curvature and $S_{ij}$ is the surface stress-energy.

**Lichnerowicz conditions:** For metrics with distributional curvature:
$$G_{\mu\nu} = 8\pi G (T_{\mu\nu}^{bulk} + S_{\mu\nu}\delta_\Sigma)$$

**Shock waves in GR:** Distributional solutions to Einstein equations representing gravitational waves.

---

## VII. SOBOLEV SPACES

### 7.1 Weak Derivatives

**Definition:** $g \in L^1_{loc}(\Omega)$ is the **weak derivative** $\partial^\alpha f$ if:
$$\int_\Omega g \phi \, dx = (-1)^{|\alpha|} \int_\Omega f \partial^\alpha \phi \, dx \quad \forall \phi \in C_c^\infty(\Omega)$$

Weak derivatives agree with classical derivatives when both exist.

### 7.2 Sobolev Space Definitions

**$L^p$-based Sobolev spaces:**
$$W^{k,p}(\Omega) = \{f \in L^p(\Omega) : \partial^\alpha f \in L^p(\Omega) \text{ for } |\alpha| \leq k\}$$

**Norm:**
$$\|f\|_{W^{k,p}} = \left(\sum_{|\alpha| \leq k} \|\partial^\alpha f\|_p^p\right)^{1/p}$$

**Hilbert-Sobolev spaces:** $H^k(\Omega) = W^{k,2}(\Omega)$ with inner product:
$$\langle f, g \rangle_{H^k} = \sum_{|\alpha| \leq k} \langle \partial^\alpha f, \partial^\alpha g \rangle_{L^2}$$

**Fractional Sobolev spaces (via Fourier):** For $s \in \mathbb{R}$:
$$H^s(\mathbb{R}^n) = \{f \in \mathcal{S}'(\mathbb{R}^n) : (1 + |\xi|^2)^{s/2}\hat{f}(\xi) \in L^2\}$$

**Norm:** $\|f\|_{H^s} = \|(1 + |\xi|^2)^{s/2}\hat{f}\|_{L^2}$

### 7.3 Sobolev Embedding Theorems

Let $\Omega \subseteq \mathbb{R}^n$ be a bounded domain with Lipschitz boundary.

**Theorem (Sobolev Embedding):**

1. **Subcritical case** ($kp < n$): $W^{k,p}(\Omega) \hookrightarrow L^q(\Omega)$ for $q \leq \frac{np}{n-kp}$

2. **Critical case** ($kp = n$): $W^{k,p}(\Omega) \hookrightarrow L^q(\Omega)$ for all $q < \infty$

3. **Supercritical case** ($kp > n$): $W^{k,p}(\Omega) \hookrightarrow C^{m,\alpha}(\bar{\Omega})$ where $m = k - \lfloor n/p \rfloor - 1$ and $\alpha = \lfloor n/p \rfloor + 1 - n/p$ (if non-integer)

**Key cases for $H^k = W^{k,2}$:**
- $n = 3$: $H^2 \hookrightarrow C^0$ (need two derivatives for continuity)
- $n = 2$: $H^1 \hookrightarrow L^q$ for all $q < \infty$
- $n = 1$: $H^1 \hookrightarrow C^0$ (one derivative suffices)

### 7.4 Trace Theorems

**Problem:** Restrict $f \in W^{k,p}(\Omega)$ to boundary $\partial\Omega$.

**Theorem (Trace):** For bounded $\Omega$ with smooth boundary, there exists a continuous linear **trace operator**:
$$\gamma: W^{1,p}(\Omega) \to L^p(\partial\Omega)$$
extending $f \mapsto f|_{\partial\Omega}$ from smooth functions.

**Sharper result:** $\gamma: H^1(\Omega) \to H^{1/2}(\partial\Omega)$ is bounded and surjective.

**$H^1_0(\Omega)$:** The closure of $C_c^\infty(\Omega)$ in $H^1(\Omega)$. Equivalently, $\{f \in H^1(\Omega) : \gamma f = 0\}$.

### 7.5 Rellich-Kondrachov Compactness

**Theorem (Rellich-Kondrachov):** For bounded $\Omega$ with Lipschitz boundary:
- If $kp < n$: $W^{k,p}(\Omega) \hookrightarrow\hookrightarrow L^q(\Omega)$ for $q < \frac{np}{n-kp}$ (compact embedding)
- If $kp > n$: $W^{k,p}(\Omega) \hookrightarrow\hookrightarrow C^m(\bar{\Omega})$ for appropriate $m$

(Double arrow $\hookrightarrow\hookrightarrow$ denotes compact embedding.)

**Consequence:** Bounded sequences in $H^1(\Omega)$ have $L^2$-convergent subsequences.

### 7.6 Poincare Inequality

**Theorem (Poincare):** For bounded $\Omega$ and $f \in H^1_0(\Omega)$:
$$\|f\|_{L^2} \leq C_\Omega \|\nabla f\|_{L^2}$$

**Consequence:** On $H^1_0(\Omega)$, $\|\nabla f\|_{L^2}$ is an equivalent norm to $\|f\|_{H^1}$.

**Poincare-Wirtinger:** For $f \in H^1(\Omega)$ with $\int_\Omega f = 0$:
$$\|f\|_{L^2} \leq C_\Omega \|\nabla f\|_{L^2}$$

### 7.7 Weak Formulations and Lax-Milgram

**Weak formulation of BVP:** $-\Delta u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$.

Multiply by test function $v \in H^1_0(\Omega)$ and integrate by parts:
$$\int_\Omega \nabla u \cdot \nabla v \, dx = \int_\Omega fv \, dx$$

Define bilinear form $a(u,v) = \int \nabla u \cdot \nabla v$ and linear form $F(v) = \int fv$.

**Theorem (Lax-Milgram):** Let $H$ be a Hilbert space, $a: H \times H \to \mathbb{R}$ bilinear with:
- **Continuity:** $|a(u,v)| \leq M\|u\|\|v\|$
- **Coercivity:** $a(u,u) \geq \alpha\|u\|^2$ for some $\alpha > 0$

Then for any continuous linear $F: H \to \mathbb{R}$, there exists unique $u \in H$ with:
$$a(u,v) = F(v) \quad \forall v \in H$$

**Application:** Existence and uniqueness for elliptic BVPs in weak form.

### 7.8 Applications to Einstein Equations

**Choquet-Bruhat Theorem (Local Existence):** The Einstein vacuum equations $R_{\mu\nu} = 0$ in harmonic gauge form a quasilinear hyperbolic system. Given initial data $(g_{ij}, K_{ij})$ on a spacelike hypersurface satisfying the constraint equations, with $(g - \eta) \in H^s$, $K \in H^{s-1}$ for $s > n/2 + 1$, there exists a unique local solution.

**Why Sobolev regularity?**
- Sobolev embedding: $H^s \hookrightarrow C^0$ for $s > n/2$ ensures metric is continuous
- Energy estimates in $H^s$ control solution
- Constraint equations are elliptic: solved via Lax-Milgram
- Evolution equations are hyperbolic: solved via energy methods

**Constraint equations:**
$$R + K^2 - K_{ij}K^{ij} = 16\pi\rho \quad (\text{Hamiltonian})$$
$$D_j(K^{ij} - g^{ij}K) = 8\pi J^i \quad (\text{Momentum})$$

These form an elliptic system (for conformal method) requiring Sobolev theory.

---

## VIII. SYNTHESIS: FUNCTIONAL ANALYSIS IN GR AND QG

### 8.1 Hilbert Space Structure in Quantum Gravity

**Kinematical Hilbert space (Loop QG):**
$$\mathcal{H}_{kin} = L^2(\bar{\mathcal{A}}, d\mu_{AL})$$
where $\bar{\mathcal{A}}$ is the space of generalized connections and $\mu_{AL}$ is the Ashtekar-Lewandowski measure.

**Spin network basis:** Orthonormal basis of $\mathcal{H}_{kin}$ labeled by graphs with spin representations.

**Physical Hilbert space problem:** Impose constraints (diffeomorphism, Hamiltonian) on $\mathcal{H}_{kin}$ to obtain $\mathcal{H}_{phys}$. This involves distributional solutions to constraint equations.

### 8.2 Wheeler-DeWitt Equation

The Wheeler-DeWitt equation in minisuperspace:
$$\hat{H}\Psi = 0$$
where $\hat{H}$ is the Hamiltonian constraint operator.

**Operator ordering ambiguity:** For $\hat{H} = -\frac{\partial^2}{\partial q^2} + V(q)$, factor-ordering $p^2$ gives:
- $\hat{p}^2$
- $\frac{1}{2}(\hat{p}\hat{q}^{-1}\hat{p})$
- $\hat{q}^{-1/2}\hat{p}\hat{q}^{-1}\hat{p}\hat{q}^{-1/2}$

Different orderings give different physics. Self-adjointness requirements constrain choices.

**Functional analytic issues:**
- Domain of $\hat{H}$: Sobolev-type conditions on $\Psi$
- Self-adjointness vs. symmetry: proper boundary conditions needed
- Spectral analysis: discrete vs. continuous spectrum determines dynamics

### 8.3 Sobolev Regularity in GR

**Well-posedness requirements:**
- Initial data: $(g - \eta) \in H^s(\Sigma)$, $K \in H^{s-1}(\Sigma)$
- For classical solutions: $s > n/2 + 1$ (ensures $C^1$ embedding)
- For weak solutions: lower regularity possible but uniqueness issues arise

**Penrose inequality and regularity:** Singularity theorems use Sobolev-type energy conditions. Cosmic censorship relates to solution regularity.

### 8.4 Spectral Geometry

**Question (Kac, 1966):** "Can one hear the shape of a drum?"

**Precise formulation:** Do isospectral Riemannian manifolds (same Laplacian eigenvalue spectrum) have the same geometry?

**Answer:** No, in general. But spectrum determines:
- Dimension
- Volume
- Total scalar curvature
- Many geometric invariants via heat kernel expansion

**Heat kernel asymptotics:**
$$\text{tr}(e^{-t\Delta}) \sim (4\pi t)^{-n/2} \sum_{k=0}^\infty a_k t^k$$
where $a_0 = \text{Vol}(M)$, $a_1 = \frac{1}{6}\int R \, dV$, etc.

**Spectral zeta function:** $\zeta_\Delta(s) = \sum_k \lambda_k^{-s}$ encodes spectral data.

### 8.5 Distributions and Singularities in GR

**Curvature singularities:** Where curvature invariants diverge. Distributional description fails.

**Conical singularities:** Deficit angle creates delta-function curvature:
$$R = 4\pi(1 - \beta)\delta^{(2)}(\text{apex})$$
for cone with angle $2\pi\beta$.

**Cosmic strings:** Line sources with distributional stress-energy:
$$T_{\mu\nu} = \mu \delta^{(2)}(\text{string worldsheet}) u_\mu u_\nu$$

### 8.6 Constraint Equations: Elliptic Theory

**Conformal method:** Write $g = \phi^4 \tilde{g}$, decompose $K$. Constraint equations become:
$$\Delta_{\tilde{g}} \phi - \frac{1}{8}R_{\tilde{g}} \phi + \frac{1}{8}|K|^2 \phi^{-7} - \frac{1}{12}\tau^2 \phi^5 = 0$$

This is a semilinear elliptic equation. Existence via:
1. Sub/supersolution method
2. Variational methods (Lax-Milgram framework)
3. Implicit function theorem in Sobolev spaces

**York's analysis:** Systematic use of Sobolev spaces for constraint equations, leading to existence theorems for asymptotically flat data.

### 8.7 Rigged Hilbert Spaces (Gel'fand Triples)

**Problem:** Position eigenstates $|x\rangle$ with $\hat{x}|x\rangle = x|x\rangle$ don't exist in $L^2$.

**Solution:** Gel'fand triple $\Phi \subset H \subset \Phi'$ where:
- $\Phi$ is a nuclear space (e.g., $\mathcal{S}(\mathbb{R})$)
- $H$ is a Hilbert space (e.g., $L^2(\mathbb{R})$)
- $\Phi'$ is the dual (e.g., $\mathcal{S}'(\mathbb{R})$)

**Generalized eigenstates:** For self-adjoint $A$, there exist $\xi_\lambda \in \Phi'$ with:
$$\langle \xi_\lambda, A\phi \rangle = \lambda \langle \xi_\lambda, \phi \rangle \quad \forall \phi \in \Phi$$

**Spectral decomposition:**
$$\phi = \int \langle \xi_\lambda, \phi \rangle \xi_\lambda \, d\mu(\lambda)$$

**In QG:** Rigged Hilbert spaces handle:
- Diffeomorphism-invariant states (not normalizable)
- Continuous spectrum of geometric operators
- Generalized coherent states

---

## IX. QUICK REFERENCE CARD

```
SPACE HIERARCHY:
  Finite-dim < ell^2 < L^2 < Hilbert < Banach < Normed < TVS

BANACH SPACE THEOREMS (require completeness):
  [] Hahn-Banach: Extend bounded functionals
  [] Open Mapping: Surjective bounded linear maps are open
  [] Closed Graph: Closed graph => bounded
  [] Uniform Boundedness: Pointwise bounded => uniformly bounded

HILBERT SPACE EXTRAS:
  [] Riesz: H* = H
  [] Projection: H = M + M^perp for closed M
  [] Spectral: A = integral lambda dE(lambda)

UNBOUNDED OPERATOR CHECKLIST:
  [] Domain D(A) specified?
  [] Densely defined?
  [] Closed or closable?
  [] Symmetric: A subset A*?
  [] Self-adjoint: A = A*? (domains match!)
  [] Deficiency indices (n+, n-)?

SPECTRAL CLASSIFICATION:
  Point spectrum: eigenvalues
  Continuous spectrum: approximate eigenvalues, dense range
  Residual spectrum: range not dense (empty for self-adjoint)
  Essential spectrum: limit points + infinite multiplicity

DISTRIBUTION OPERATIONS:
  Differentiation: <dT, phi> = -<T, d phi>
  Convolution: d(T*S) = (dT)*S = T*(dS)
  Fourier: <FT, phi> = <T, F phi>

SOBOLEV EMBEDDING (n = 3):
  H^1 embeds in L^6 (critical)
  H^2 embeds in C^0 (supercritical)
  H^s, s > 3/2 embeds in C^0

KEY FORMULAS:
  Parseval: ||x||^2 = sum |<e_n, x>|^2
  Spectral: A = integral lambda dE(lambda)
  Stone: U(t) = exp(itA)
  Plancherel: ||f_hat||_2 = ||f||_2
  Poincare: ||f||_2 <= C||grad f||_2 (for f in H^1_0)
```

---

## X. CONNECTIONS TO OTHER LAMBDA KERNELS

| Lambda | Connection |
|--------|------------|
| Lambda 26 (Diff Geometry) | Operators on manifolds, Hodge theory, Laplacian |
| Lambda 27 (ADM/Gauge) | Constraint equations as elliptic PDE, gauge fixing |
| Lambda 28 (GR Core) | Einstein equations well-posedness, Sobolev initial data |
| Lambda 29 (QG Fundamentals) | Hilbert space of quantum geometry, rigged Hilbert spaces |
| Lambda 11-15 (Measure/Probability) | L^p spaces, measure theory foundations |
| Lambda 21-25 (PDE/Optimization) | Sobolev spaces for PDE, weak solutions, regularity |

---

*Document generated by The Inspector (Lambda 30: Master Functional Analysis Kernel).*
*Part of the GR-QG-Functional Kernel Fusion (Lambdas 26-30), Panepistimion Council.*
