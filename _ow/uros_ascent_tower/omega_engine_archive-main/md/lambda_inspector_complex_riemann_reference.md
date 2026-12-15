--- yaml
title: lambda_inspector_complex_riemann_reference
file_name: lambda_inspector_complex_riemann_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_inspector_complex_riemann_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Inspector: Complex Analysis & Riemann Surfaces Reference

**Lambda Kernels:** Lambda_complex (96-97), Lambda_riemann (98-100)
**Role:** Verify analytic function theory, residue computations, contour integration, Riemann surface constructions, monodromy, uniformization, moduli spaces, line bundles, divisors, and the Riemann-Roch theorem.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** The Hundredfold Engine -- Advanced Math/Physics Extension (Lambdas 76-100)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## LAMBDA 96 -- MASTER ANALYTIC FUNCTION KERNEL

### I. HOLOMORPHIC FUNCTIONS

#### 1.1 Definition and Fundamental Properties

A function $f: U \to \mathbb{C}$ defined on an open set $U \subseteq \mathbb{C}$ is **holomorphic** (or **complex differentiable**) at $z_0 \in U$ if the limit

$$f'(z_0) = \lim_{z \to z_0} \frac{f(z) - f(z_0)}{z - z_0}$$

exists. If $f$ is holomorphic at every point of $U$, we say $f$ is holomorphic on $U$.

**Critical observation:** The limit must exist regardless of the direction from which $z$ approaches $z_0$. This is a far stronger condition than real differentiability.

#### 1.2 Cauchy-Riemann Equations

Write $f = u + iv$ where $u, v: U \to \mathbb{R}$ and $z = x + iy$. The function $f$ is holomorphic at $z_0$ if and only if $u$ and $v$ are (real) differentiable at $(x_0, y_0)$ and satisfy the **Cauchy-Riemann equations**:

$$\frac{\partial u}{\partial x} = \frac{\partial v}{\partial y}, \quad \frac{\partial u}{\partial y} = -\frac{\partial v}{\partial x}$$

**Proof sketch (necessity):** Approach $z_0$ along the real axis: $f'(z_0) = \frac{\partial u}{\partial x} + i\frac{\partial v}{\partial x}$. Approach along the imaginary axis: $f'(z_0) = \frac{\partial v}{\partial y} - i\frac{\partial u}{\partial y}$. Equating real and imaginary parts gives C-R.

**Wirtinger operators:** Define $\frac{\partial}{\partial z} = \frac{1}{2}\left(\frac{\partial}{\partial x} - i\frac{\partial}{\partial y}\right)$ and $\frac{\partial}{\partial \bar{z}} = \frac{1}{2}\left(\frac{\partial}{\partial x} + i\frac{\partial}{\partial y}\right)$. Then $f$ is holomorphic iff $\frac{\partial f}{\partial \bar{z}} = 0$.

#### 1.3 The Great Equivalence

For $f: U \to \mathbb{C}$ on a connected open set $U$, the following are equivalent:

| Property | Definition |
|----------|------------|
| Holomorphic | Complex derivative exists everywhere |
| Analytic | Locally expandable as convergent power series |
| Satisfies C-R | $u_x = v_y$, $u_y = -v_x$ with $u, v$ continuously differentiable |
| Conformal | Angle-preserving where $f' \neq 0$ |

**Theorem:** Holomorphic $\Leftrightarrow$ analytic. This is remarkable: one derivative implies infinitely many.

#### 1.4 Entire and Meromorphic Functions

**Entire function:** Holomorphic on all of $\mathbb{C}$.

Examples:
- Polynomials $p(z) = a_n z^n + \cdots + a_0$
- Exponential $e^z = \sum_{n=0}^\infty \frac{z^n}{n!}$
- Trigonometric functions $\sin z$, $\cos z$
- Weierstrass $\sigma$-function

**Meromorphic function:** Holomorphic except for isolated poles (no essential singularities).

Examples:
- Rational functions $p(z)/q(z)$
- $\tan z = \sin z / \cos z$ (poles at $z = (n + 1/2)\pi$)
- Weierstrass $\wp$-function (doubly periodic)
- Gamma function $\Gamma(z)$ (poles at non-positive integers)

---

### II. CAUCHY INTEGRAL FORMULA

#### 2.1 Cauchy's Theorem

**Theorem (Cauchy-Goursat):** Let $f$ be holomorphic on an open set containing a simply connected region $D$ and its boundary $\gamma$. Then:

$$\oint_\gamma f(z) \, dz = 0$$

**Proof ideas:**
1. **Green's theorem approach:** $\oint f \, dz = \oint (u + iv)(dx + i \, dy) = \iint_D \left(-\frac{\partial v}{\partial x} - \frac{\partial u}{\partial y}\right) dx \, dy + i \iint_D \left(\frac{\partial u}{\partial x} - \frac{\partial v}{\partial y}\right) dx \, dy = 0$ by C-R.
2. **Goursat's proof:** Uses triangular subdivision, no continuity of $f'$ assumed.

#### 2.2 Homotopy Invariance

If $\gamma_0$ and $\gamma_1$ are homotopic paths in a domain $D$ where $f$ is holomorphic, then:

$$\oint_{\gamma_0} f(z) \, dz = \oint_{\gamma_1} f(z) \, dz$$

**Consequence:** Integrals depend only on the homotopy class of the contour.

#### 2.3 Cauchy Integral Formula

**Theorem:** Let $f$ be holomorphic inside and on a simple closed contour $\gamma$. For any $z_0$ inside $\gamma$:

$$f(z_0) = \frac{1}{2\pi i} \oint_\gamma \frac{f(z)}{z - z_0} \, dz$$

**Proof sketch:** By homotopy invariance, shrink $\gamma$ to a small circle $C_\epsilon$ around $z_0$. On $C_\epsilon$, $f(z) \approx f(z_0)$, so:

$$\oint_{C_\epsilon} \frac{f(z)}{z - z_0} \, dz \approx f(z_0) \oint_{C_\epsilon} \frac{dz}{z - z_0} = f(z_0) \cdot 2\pi i$$

The error vanishes as $\epsilon \to 0$.

#### 2.4 Derivatives via Contour Integration

**Theorem:** For $f$ holomorphic inside and on $\gamma$, and $z_0$ inside $\gamma$:

$$f^{(n)}(z_0) = \frac{n!}{2\pi i} \oint_\gamma \frac{f(z)}{(z - z_0)^{n+1}} \, dz$$

**Proof:** Differentiate Cauchy's formula under the integral sign (justified by uniform convergence).

**Stunning consequence:** A single derivative implies all derivatives exist. Holomorphic functions are automatically $C^\infty$.

#### 2.5 Cauchy Estimates

**Theorem:** If $f$ is holomorphic on $\{|z - z_0| \leq R\}$ and $|f(z)| \leq M$ on the circle $|z - z_0| = R$, then:

$$|f^{(n)}(z_0)| \leq \frac{n! M}{R^n}$$

**Proof:** Apply the derivative formula with $\gamma$ the circle of radius $R$:

$$|f^{(n)}(z_0)| = \left|\frac{n!}{2\pi i} \oint_{|z-z_0|=R} \frac{f(z)}{(z-z_0)^{n+1}} \, dz\right| \leq \frac{n!}{2\pi} \cdot \frac{M}{R^{n+1}} \cdot 2\pi R = \frac{n! M}{R^n}$$

---

### III. POWER SERIES AND ANALYTICITY

#### 3.1 Taylor Series

**Theorem:** If $f$ is holomorphic on an open disk $D = \{|z - z_0| < R\}$, then $f$ has a convergent power series representation:

$$f(z) = \sum_{n=0}^\infty a_n (z - z_0)^n$$

where $a_n = \frac{f^{(n)}(z_0)}{n!} = \frac{1}{2\pi i} \oint_\gamma \frac{f(\zeta)}{(\zeta - z_0)^{n+1}} \, d\zeta$

**Radius of convergence:** $R = \frac{1}{\limsup_{n \to \infty} |a_n|^{1/n}}$

Alternatively: $R$ is the distance from $z_0$ to the nearest singularity of $f$.

#### 3.2 Uniqueness and the Identity Theorem

**Theorem (Identity Theorem):** Let $f$ and $g$ be holomorphic on a connected open set $U$. If $f(z_n) = g(z_n)$ for a sequence $(z_n)$ with a limit point in $U$, then $f \equiv g$ on $U$.

**Proof:** Consider $h = f - g$. At the limit point $z_0$, all derivatives $h^{(k)}(z_0) = 0$ (since zeros accumulate). By analyticity, $h \equiv 0$ on a neighborhood of $z_0$. The set of such points is open and closed, hence all of $U$.

**Corollary:** A holomorphic function is determined by its values on any set with a limit point.

#### 3.3 Analytic Continuation

**Definition:** If $f_1$ is holomorphic on $U_1$ and $f_2$ is holomorphic on $U_2$ with $U_1 \cap U_2 \neq \emptyset$ and $f_1 = f_2$ on $U_1 \cap U_2$, then $(U_2, f_2)$ is an **analytic continuation** of $(U_1, f_1)$.

**Analytic continuation along a path:** Given $f$ on a disk around $z_0$ and a path $\gamma: [0,1] \to \mathbb{C}$, cover $\gamma$ with overlapping disks and extend $f$ step by step.

**Monodromy Theorem:** If $U$ is simply connected and $f$ can be analytically continued along any path in $U$, then $f$ extends to a single-valued holomorphic function on $U$.

**Example:** $\log z$ cannot be continued to a single-valued function on $\mathbb{C}^* = \mathbb{C} \setminus \{0\}$. Circling the origin once increases the value by $2\pi i$.

#### 3.4 Zeros of Holomorphic Functions

**Definition:** If $f(z_0) = 0$ and $f \not\equiv 0$ near $z_0$, there exists a unique integer $m \geq 1$ (the **order** or **multiplicity** of the zero) such that:

$$f(z) = (z - z_0)^m g(z)$$

where $g$ is holomorphic and $g(z_0) \neq 0$.

**Properties of zeros:**
- Zeros of a non-constant holomorphic function are isolated
- On a connected domain, zeros cannot accumulate (Identity Theorem)
- $\text{ord}_{z_0}(fg) = \text{ord}_{z_0}(f) + \text{ord}_{z_0}(g)$

---

### IV. MAXIMUM MODULUS PRINCIPLE

#### 4.1 Statement and Proof

**Theorem (Maximum Modulus Principle):** If $f$ is holomorphic and non-constant on a connected open set $U$, then $|f|$ has no local maximum in $U$.

**Proof sketch:** Suppose $|f|$ has a local maximum at $z_0 \in U$. By the mean value property:

$$f(z_0) = \frac{1}{2\pi} \int_0^{2\pi} f(z_0 + re^{i\theta}) \, d\theta$$

Taking absolute values and using $|f(z_0 + re^{i\theta})| \leq |f(z_0)|$:

$$|f(z_0)| \leq \frac{1}{2\pi} \int_0^{2\pi} |f(z_0 + re^{i\theta})| \, d\theta \leq |f(z_0)|$$

Equality forces $|f| = |f(z_0)|$ on the circle. Repeat for all circles; $|f|$ is constant on a disk, hence $f$ is constant (Cauchy-Riemann).

#### 4.2 Consequences

**Boundary Maximum Principle:** If $f$ is holomorphic on a bounded open set $U$ and continuous on $\overline{U}$, then:

$$\max_{z \in \overline{U}} |f(z)| = \max_{z \in \partial U} |f(z)|$$

**Minimum Modulus Principle:** If $f$ is holomorphic and non-constant on $U$ and $f(z) \neq 0$ on $U$, then $|f|$ has no local minimum in $U$.

#### 4.3 Schwarz Lemma

**Theorem (Schwarz):** Let $f: \mathbb{D} \to \mathbb{D}$ be holomorphic with $f(0) = 0$, where $\mathbb{D} = \{|z| < 1\}$. Then:

1. $|f(z)| \leq |z|$ for all $z \in \mathbb{D}$
2. $|f'(0)| \leq 1$
3. If equality holds in (1) for some $z \neq 0$ or in (2), then $f(z) = e^{i\theta}z$ for some real $\theta$

**Proof:** Consider $g(z) = f(z)/z$ (removable singularity at 0). For $|z| = r < 1$: $|g(z)| \leq 1/r$. Let $r \to 1$; by maximum modulus, $|g(z)| \leq 1$ on $\mathbb{D}$.

**Schwarz-Pick Lemma:** For $f: \mathbb{D} \to \mathbb{D}$ holomorphic:

$$\left|\frac{f(z) - f(w)}{1 - \overline{f(w)}f(z)}\right| \leq \left|\frac{z - w}{1 - \bar{w}z}\right|$$

with equality iff $f$ is a Mobius transformation of $\mathbb{D}$.

#### 4.4 Open Mapping Theorem

**Theorem:** If $f$ is holomorphic and non-constant on a connected open set $U$, then $f(U)$ is open.

**Proof idea:** Near any point $z_0$ where $f(z_0) = w_0$, the function $g(z) = f(z) - w$ for $w$ near $w_0$ has a zero near $z_0$ by Rouche's theorem.

---

### V. LIOUVILLE AND THE FUNDAMENTAL THEOREM OF ALGEBRA

#### 5.1 Liouville's Theorem

**Theorem (Liouville):** Every bounded entire function is constant.

**Proof:** Let $|f(z)| \leq M$ for all $z \in \mathbb{C}$. By Cauchy's estimate:

$$|f'(z_0)| \leq \frac{M}{R}$$

for any $R > 0$. Let $R \to \infty$; then $f'(z_0) = 0$ for all $z_0$. Hence $f$ is constant.

#### 5.2 Generalizations

**Extended Liouville:** If $f$ is entire and $|f(z)| \leq A|z|^n$ for large $|z|$, then $f$ is a polynomial of degree at most $n$.

**Little Picard Theorem:** A non-constant entire function takes every complex value with at most one exception.

Example: $e^z$ omits $0$ but takes every other value.

**Great Picard Theorem:** In any neighborhood of an essential singularity, a holomorphic function takes every complex value infinitely often with at most one exception.

#### 5.3 Fundamental Theorem of Algebra

**Theorem (FTA):** Every non-constant polynomial $p(z) \in \mathbb{C}[z]$ has at least one root in $\mathbb{C}$.

**Proof via Liouville:** Suppose $p(z) \neq 0$ for all $z$. Then $f(z) = 1/p(z)$ is entire. For large $|z|$: $|p(z)| \sim |a_n||z|^n \to \infty$, so $|f(z)| \to 0$. Thus $f$ is bounded, hence constant by Liouville. But $f \to 0$, so $f \equiv 0$, contradiction.

**Full FTA:** A polynomial of degree $n$ has exactly $n$ roots (counting multiplicity).

---

### VI. CONFORMAL MAPPINGS

#### 6.1 The Riemann Mapping Theorem

**Theorem (Riemann):** Let $U \subsetneq \mathbb{C}$ be a simply connected open set with more than one point. Then there exists a biholomorphic map $f: U \to \mathbb{D}$.

Moreover, for any $z_0 \in U$, there exists a unique such $f$ with $f(z_0) = 0$ and $f'(z_0) > 0$.

**Proof outline (modern approach):**
1. Consider the family $\mathcal{F}$ of injective holomorphic maps $f: U \to \mathbb{D}$ with $f(z_0) = 0$
2. Show $\mathcal{F}$ is nonempty (use that $\mathbb{C} \setminus U$ is nonempty)
3. Maximize $|f'(z_0)|$ over $\mathcal{F}$ using normal families (Montel's theorem)
4. The maximizer is surjective (otherwise, compose with a suitable map to increase derivative)

**Non-existence for non-simply-connected:** The annulus $\{1 < |z| < 2\}$ is not biholomorphic to $\mathbb{D}$ (different topology).

#### 6.2 Automorphisms of Standard Domains

**Automorphisms of $\mathbb{D}$:** Every biholomorphic $f: \mathbb{D} \to \mathbb{D}$ has the form:

$$f(z) = e^{i\theta} \frac{z - a}{1 - \bar{a}z}$$

for $|a| < 1$ and $\theta \in \mathbb{R}$. These form a group isomorphic to $PSU(1,1)$.

**Automorphisms of $\mathbb{C}$:** $f(z) = az + b$ with $a \neq 0$ (affine maps).

**Automorphisms of $\hat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$:** Mobius transformations:

$$f(z) = \frac{az + b}{cz + d}, \quad ad - bc \neq 0$$

These form the group $PSL(2, \mathbb{C})$.

**Automorphisms of $\mathbb{H} = \{z : \text{Im}(z) > 0\}$:**

$$f(z) = \frac{az + b}{cz + d}, \quad a, b, c, d \in \mathbb{R}, \quad ad - bc > 0$$

These form $PSL(2, \mathbb{R})$.

#### 6.3 Schwarz-Christoffel Formula

**Theorem:** A conformal map from the upper half-plane $\mathbb{H}$ to the interior of a polygon with vertices $w_1, \ldots, w_n$ and exterior angles $\alpha_1 \pi, \ldots, \alpha_n \pi$ (where $\sum \alpha_k = 2$) is given by:

$$f(z) = C \int^z \prod_{k=1}^n (\zeta - a_k)^{\alpha_k - 1} \, d\zeta + C'$$

where $a_1 < a_2 < \cdots < a_n$ are the preimages of the vertices on $\mathbb{R}$ and $C, C' \in \mathbb{C}$.

**Application:** Maps to rectangles, triangles, and other polygonal domains arise in applications to potential theory, fluid flow, and electrostatics.

#### 6.4 Important Conformal Maps

| Domain | Target | Map |
|--------|--------|-----|
| $\mathbb{H}$ | $\mathbb{D}$ | $\frac{z - i}{z + i}$ |
| $\mathbb{D}$ | $\mathbb{H}$ | $i\frac{1 - z}{1 + z}$ |
| Strip $0 < \text{Im}(z) < \pi$ | $\mathbb{H}$ | $e^z$ |
| Right half-plane | $\mathbb{H}$ | $z^2$ |
| Sector $0 < \arg(z) < \alpha$ | $\mathbb{H}$ | $z^{\pi/\alpha}$ |
| $\mathbb{C} \setminus (-\infty, 0]$ | $\mathbb{C}$ | Principal $\log$ |
| $\mathbb{D} \setminus \{0\}$ | $\{0 < \text{Im}(z) < 2\pi\}$ | $\log z$ |
| Exterior of $[-1, 1]$ | Exterior of $\mathbb{D}$ | $z + \sqrt{z^2 - 1}$ (Joukowski) |

---

## LAMBDA 97 -- MASTER RESIDUE & CONTOUR KERNEL

### VII. LAURENT SERIES AND SINGULARITY CLASSIFICATION

#### 7.1 Laurent Series

**Theorem:** Let $f$ be holomorphic on an annulus $A = \{z : r < |z - z_0| < R\}$. Then $f$ has a unique expansion:

$$f(z) = \sum_{n=-\infty}^\infty a_n (z - z_0)^n$$

convergent in $A$, with coefficients:

$$a_n = \frac{1}{2\pi i} \oint_\gamma \frac{f(\zeta)}{(\zeta - z_0)^{n+1}} \, d\zeta$$

where $\gamma$ is any positively oriented circle $|\zeta - z_0| = \rho$ with $r < \rho < R$.

**Principal part:** The sum $\sum_{n=-\infty}^{-1} a_n (z - z_0)^n$ (negative powers).

**Analytic part:** The sum $\sum_{n=0}^\infty a_n (z - z_0)^n$ (non-negative powers).

#### 7.2 Classification of Isolated Singularities

**Definition:** An **isolated singularity** of $f$ at $z_0$ is a point where $f$ is holomorphic on a punctured neighborhood $0 < |z - z_0| < R$ but not at $z_0$ itself.

| Type | Condition | Laurent Series | Behavior |
|------|-----------|----------------|----------|
| **Removable** | $\lim_{z \to z_0} f(z)$ exists (finite) | $a_n = 0$ for all $n < 0$ | $f$ bounded near $z_0$ |
| **Pole of order $m$** | $\lim_{z \to z_0} |f(z)| = \infty$ | $a_{-m} \neq 0$, $a_n = 0$ for $n < -m$ | $|f(z)| \sim |z - z_0|^{-m}$ |
| **Essential** | Neither of above | Infinitely many $a_n \neq 0$ for $n < 0$ | Wildly oscillating |

**Riemann's Theorem on Removable Singularities:** If $f$ is bounded near an isolated singularity $z_0$, then $z_0$ is removable.

**Characterization of poles:** $z_0$ is a pole of order $m$ iff $(z - z_0)^m f(z)$ extends to a nonzero holomorphic function at $z_0$.

#### 7.3 Behavior Near Essential Singularities

**Casorati-Weierstrass Theorem:** If $z_0$ is an essential singularity of $f$, then for any punctured neighborhood $U$ of $z_0$, the image $f(U)$ is dense in $\mathbb{C}$.

**Picard's Great Theorem:** In any punctured neighborhood of an essential singularity, $f$ takes every complex value infinitely often with at most one exception.

**Example:** $e^{1/z}$ at $z = 0$. Laurent series: $\sum_{n=0}^\infty \frac{1}{n! z^n}$. Takes every nonzero value infinitely often in any neighborhood of 0.

---

### VIII. RESIDUE THEOREM

#### 8.1 Definition of Residue

**Definition:** The **residue** of $f$ at an isolated singularity $z_0$ is:

$$\text{Res}_{z_0}(f) = a_{-1} = \frac{1}{2\pi i} \oint_{C_{z_0}} f(z) \, dz$$

where $C_{z_0}$ is a small positively oriented circle around $z_0$.

#### 8.2 The Residue Theorem

**Theorem (Cauchy Residue Theorem):** Let $\gamma$ be a positively oriented simple closed contour, and let $f$ be holomorphic on and inside $\gamma$ except for isolated singularities $z_1, \ldots, z_n$ inside $\gamma$. Then:

$$\oint_\gamma f(z) \, dz = 2\pi i \sum_{k=1}^n \text{Res}_{z_k}(f)$$

**Proof:** Deform $\gamma$ to small circles around each singularity (homotopy invariance). Each small circle contributes $2\pi i \cdot \text{Res}_{z_k}(f)$.

#### 8.3 Computation Formulas for Residues

**Simple pole ($m = 1$):**

$$\text{Res}_{z_0}(f) = \lim_{z \to z_0} (z - z_0) f(z)$$

**Pole of order $m$:**

$$\text{Res}_{z_0}(f) = \frac{1}{(m-1)!} \lim_{z \to z_0} \frac{d^{m-1}}{dz^{m-1}} \left[(z - z_0)^m f(z)\right]$$

**Quotient rule:** If $f(z) = g(z)/h(z)$ where $g(z_0) \neq 0$, $h(z_0) = 0$, $h'(z_0) \neq 0$ (simple zero of $h$):

$$\text{Res}_{z_0}(f) = \frac{g(z_0)}{h'(z_0)}$$

**For $h$ with zero of order $m$:** More complex formulas involving higher derivatives.

**Logarithmic derivative:** If $f = g'/g$, then $\text{Res}_{z_0}(g'/g) = \text{ord}_{z_0}(g)$ (the order of zero/pole of $g$).

#### 8.4 Argument Principle

**Theorem:** Let $f$ be meromorphic inside and on a simple closed contour $\gamma$, with no zeros or poles on $\gamma$. Then:

$$\frac{1}{2\pi i} \oint_\gamma \frac{f'(z)}{f(z)} \, dz = N_Z - N_P$$

where $N_Z$ = number of zeros (with multiplicity) and $N_P$ = number of poles (with multiplicity) inside $\gamma$.

**Interpretation:** The left side equals the winding number of $f \circ \gamma$ around the origin.

**Proof:** $f'/f$ has simple poles at zeros and poles of $f$. At a zero of order $m$: $\text{Res} = m$. At a pole of order $m$: $\text{Res} = -m$.

#### 8.5 Rouche's Theorem

**Theorem (Rouche):** Let $f$ and $g$ be holomorphic inside and on a simple closed contour $\gamma$. If $|g(z)| < |f(z)|$ on $\gamma$, then $f$ and $f + g$ have the same number of zeros inside $\gamma$ (counting multiplicity).

**Proof:** The function $h_t = f + tg$ for $t \in [0, 1]$ has no zeros on $\gamma$ (since $|tg| \leq |g| < |f|$). By the argument principle, the number of zeros is continuous in $t$, hence constant.

**Application:** Proving the Fundamental Theorem of Algebra: For $p(z) = z^n + a_{n-1}z^{n-1} + \cdots + a_0$, take $f(z) = z^n$ and $g(z) = a_{n-1}z^{n-1} + \cdots + a_0$ on a large circle $|z| = R$. For $R$ large, $|g| < |f|$, so $p$ has $n$ zeros.

---

### IX. CONTOUR INTEGRATION TECHNIQUES

#### 9.1 Real Integrals via Semicircular Contours

**Type 1: Rational functions with simple decay**

For $\int_{-\infty}^\infty \frac{P(x)}{Q(x)} \, dx$ where:
- $\deg Q \geq \deg P + 2$
- $Q(x) \neq 0$ on $\mathbb{R}$

**Method:** Close the contour in the upper (or lower) half-plane with a semicircle $C_R$ of radius $R \to \infty$.

$$\int_{-\infty}^\infty \frac{P(x)}{Q(x)} \, dx = 2\pi i \sum_{\text{Im}(z_k) > 0} \text{Res}_{z_k}\left(\frac{P}{Q}\right)$$

**Example:** $\int_{-\infty}^\infty \frac{dx}{1 + x^2} = 2\pi i \cdot \text{Res}_{i}\left(\frac{1}{1+z^2}\right) = 2\pi i \cdot \frac{1}{2i} = \pi$

#### 9.2 Trigonometric Integrals

For $\int_0^{2\pi} R(\cos\theta, \sin\theta) \, d\theta$ where $R$ is a rational function:

**Method:** Substitute $z = e^{i\theta}$, so:
- $\cos\theta = \frac{z + z^{-1}}{2}$
- $\sin\theta = \frac{z - z^{-1}}{2i}$
- $d\theta = \frac{dz}{iz}$

The integral becomes $\oint_{|z|=1} R\left(\frac{z + z^{-1}}{2}, \frac{z - z^{-1}}{2i}\right) \frac{dz}{iz}$.

**Example:** $\int_0^{2\pi} \frac{d\theta}{2 + \cos\theta} = \oint_{|z|=1} \frac{dz/iz}{2 + (z + z^{-1})/2} = \oint \frac{2 \, dz}{i(z^2 + 4z + 1)} = \frac{2\pi}{\sqrt{3}}$

#### 9.3 Branch Cut Integrals

For integrals involving $x^\alpha$ with $\alpha \notin \mathbb{Z}$, use a **keyhole contour** avoiding the branch cut.

**Example:** $\int_0^\infty \frac{x^{\alpha - 1}}{1 + x} \, dx$ for $0 < \alpha < 1$

**Method:** Use a keyhole contour around the positive real axis. The branch cut is along $[0, \infty)$.

$$\int_0^\infty \frac{x^{\alpha-1}}{1+x} \, dx + \int_\infty^0 \frac{(e^{2\pi i}x)^{\alpha-1}}{1+x} \, dx = 2\pi i \cdot \text{Res}_{-1}$$

$$(1 - e^{2\pi i(\alpha-1)}) \int_0^\infty \frac{x^{\alpha-1}}{1+x} \, dx = 2\pi i \cdot e^{i\pi(\alpha-1)}$$

$$\int_0^\infty \frac{x^{\alpha-1}}{1+x} \, dx = \frac{\pi}{\sin(\pi\alpha)}$$

#### 9.4 Indented Contours

For integrals with poles on the real axis, indent the contour with a small semicircle.

**Principal value:** $\text{P.V.} \int_{-\infty}^\infty f(x) \, dx = \lim_{\epsilon \to 0} \left(\int_{-\infty}^{a-\epsilon} + \int_{a+\epsilon}^\infty\right) f(x) \, dx$

**Contribution from indentation:** A semicircle of radius $\epsilon$ around a simple pole $a$ contributes $\pm i\pi \cdot \text{Res}_a(f)$ (sign depends on orientation).

#### 9.5 Jordan's Lemma

**Theorem (Jordan):** Let $f$ be continuous on $|z| \geq R_0$ with $|f(z)| \to 0$ uniformly as $|z| \to \infty$. For $a > 0$ and $C_R$ the semicircle in the upper half-plane:

$$\lim_{R \to \infty} \int_{C_R} f(z) e^{iaz} \, dz = 0$$

**Key estimate:** On $C_R$, write $z = Re^{i\theta}$ for $\theta \in [0, \pi]$. Then $\text{Im}(az) = aR\sin\theta \geq \frac{2aR\theta}{\pi}$ (Jordan's inequality), giving exponential decay.

**Application:** For $\int_{-\infty}^\infty \frac{e^{iax}}{Q(x)} \, dx$ with $a > 0$ and $\deg Q \geq 1$, close in the upper half-plane.

---

### X. ASYMPTOTIC EVALUATION

#### 10.1 Saddle-Point (Steepest Descent) Method

For integrals of the form $I(N) = \int_\gamma e^{N g(z)} h(z) \, dz$ as $N \to \infty$:

**Method:**
1. Find saddle points: $g'(z_0) = 0$
2. Deform $\gamma$ to pass through $z_0$ along the path of **steepest descent** (where $\text{Im}(g)$ is constant)
3. Near $z_0$: $g(z) \approx g(z_0) + \frac{1}{2}g''(z_0)(z - z_0)^2$
4. The integral localizes around $z_0$:

$$I(N) \sim e^{Ng(z_0)} h(z_0) \sqrt{\frac{2\pi}{N|g''(z_0)|}} \quad \text{as } N \to \infty$$

**Sign/phase:** Must account for the direction of the steepest descent path.

#### 10.2 Stationary Phase

For oscillatory integrals $\int_a^b e^{iNg(x)} h(x) \, dx$ as $N \to \infty$:

If $g'(x_0) = 0$ (stationary point) and $g''(x_0) \neq 0$:

$$\int_a^b e^{iNg(x)} h(x) \, dx \sim h(x_0) e^{iNg(x_0)} \sqrt{\frac{2\pi}{N|g''(x_0)|}} e^{i\pi \text{sgn}(g''(x_0))/4}$$

**Non-stationary regions:** Contribute only $O(N^{-k})$ for any $k$ (by repeated integration by parts).

#### 10.3 Watson's Lemma

**Theorem:** For $\int_0^\infty e^{-\lambda t} f(t) \, dt$ as $\lambda \to \infty$, if $f(t) \sim \sum_{n=0}^\infty a_n t^{\alpha_n}$ as $t \to 0^+$ with $-1 < \alpha_0 < \alpha_1 < \cdots$, then:

$$\int_0^\infty e^{-\lambda t} f(t) \, dt \sim \sum_{n=0}^\infty a_n \frac{\Gamma(\alpha_n + 1)}{\lambda^{\alpha_n + 1}}$$

**Application (Stirling's approximation):** From $\Gamma(n+1) = \int_0^\infty t^n e^{-t} \, dt$, saddle-point analysis gives:

$$n! \sim \sqrt{2\pi n} \left(\frac{n}{e}\right)^n$$

---

## LAMBDA 98 -- MASTER RIEMANN SURFACE KERNEL

### XI. RIEMANN SURFACES AS BRANCHED COVERS

#### 11.1 Definition of Riemann Surface

A **Riemann surface** is a connected, one-dimensional complex manifold. Explicitly:

1. $X$ is a connected Hausdorff topological space with countable basis
2. $X$ has an atlas $\{(U_\alpha, \phi_\alpha)\}$ where each $\phi_\alpha: U_\alpha \to V_\alpha \subseteq \mathbb{C}$ is a homeomorphism
3. Transition maps $\phi_\beta \circ \phi_\alpha^{-1}: \phi_\alpha(U_\alpha \cap U_\beta) \to \phi_\beta(U_\alpha \cap U_\beta)$ are holomorphic

**Key examples:**

| Surface | Description | Topology |
|---------|-------------|----------|
| $\mathbb{C}$ | Complex plane | Non-compact, genus 0 |
| $\hat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$ | Riemann sphere | Compact, genus 0 |
| $\mathbb{C}/\Lambda$ | Complex torus (elliptic curve) | Compact, genus 1 |
| $\{(z, w) : w^2 = p(z)\}$ | Hyperelliptic curve | Depends on $\deg p$ |

#### 11.2 Multi-Valued Functions and Branched Covers

**Problem:** Functions like $\sqrt{z}$ and $\log z$ are "multi-valued" on $\mathbb{C}^*$.

**Solution:** Define them as single-valued on a Riemann surface that covers $\mathbb{C}^*$.

**Definition:** A **covering map** $\pi: X \to Y$ between Riemann surfaces is a holomorphic map such that every $y \in Y$ has a neighborhood $V$ with $\pi^{-1}(V) = \bigsqcup_{i} U_i$ and each $\pi|_{U_i}: U_i \to V$ is biholomorphic.

**Branched covering:** Allows **branch points** where the covering is locally $z \mapsto z^n$ for some $n > 1$.

#### 11.3 The Riemann Surface of $\sqrt{z}$

Consider $w = \sqrt{z}$. This defines a 2-sheeted cover $X \to \mathbb{C}$.

**Construction:**
- $X = \{(z, w) \in \mathbb{C}^2 : w^2 = z\}$
- Projection $\pi: X \to \mathbb{C}$, $\pi(z, w) = z$
- Two sheets: $w = +\sqrt{z}$ and $w = -\sqrt{z}$
- Branch point at $z = 0$ where sheets meet
- Monodromy: circling $z = 0$ once swaps the sheets

**Topology:** $X$ is biholomorphic to $\mathbb{C}$ via $w \mapsto w$ (i.e., the $w$-plane).

#### 11.4 Riemann Surface of $\sqrt{P(z)}$

For a polynomial $P(z) = \prod_{i=1}^n (z - a_i)$ with distinct roots:

**Construction:**
- $X = \{(z, w) : w^2 = P(z)\}$
- Two sheets joined along branch cuts connecting pairs of roots $a_i$
- Near each $a_i$: locally $w \approx \sqrt{z - a_i}$, so branch point of order 2

**Genus:**
- If $n = 2g + 1$ or $n = 2g + 2$, the genus is $g$
- Example: $w^2 = z^3 - z$ has $n = 3$, so $g = 1$ (elliptic curve)

#### 11.5 Branch Points and Ramification

**Local model:** Near a branch point, the map looks like $z \mapsto z^e$ where $e$ is the **ramification index**.

**Definition:** The ramification index $e_p$ at $p \in X$ for $f: X \to Y$ is the smallest positive integer such that $f(z) - f(p) = (z - p)^{e_p} g(z)$ with $g(p) \neq 0$ in local coordinates.

**Ramification divisor:** $R = \sum_{p \in X} (e_p - 1) \cdot p$

**Branch locus:** $B = \{f(p) : e_p > 1\}$ (the points in $Y$ over which ramification occurs)

---

### XII. MONODROMY

#### 12.1 Analytic Continuation and Monodromy

Given a covering $\pi: X \to Y$ and a path $\gamma: [0, 1] \to Y$ starting at $y_0$, each point $x_0 \in \pi^{-1}(y_0)$ lifts uniquely to a path $\tilde{\gamma}$ in $X$ starting at $x_0$.

**Monodromy action:** A loop $\gamma$ based at $y_0$ induces a permutation of the fiber $\pi^{-1}(y_0)$:

$$\sigma_\gamma: \pi^{-1}(y_0) \to \pi^{-1}(y_0), \quad x_0 \mapsto \tilde{\gamma}(1)$$

#### 12.2 Monodromy Representation

**Definition:** The **monodromy representation** of a covering $\pi: X \to Y$ is the group homomorphism:

$$\rho: \pi_1(Y, y_0) \to \text{Sym}(\pi^{-1}(y_0)) \cong S_n$$

where $n$ is the degree of the covering.

**Monodromy group:** $G = \text{Im}(\rho) \subseteq S_n$

**Key theorem:** The covering $\pi: X \to Y$ is determined (up to isomorphism) by its monodromy representation.

#### 12.3 Examples of Monodromy

**$\sqrt{z}$ over $\mathbb{C}^*$:**
- Fiber over any $z_0 \neq 0$: two points $\{\pm\sqrt{z_0}\}$
- Loop around origin: $(1 \; 2) \in S_2$ (swaps sheets)
- Monodromy group: $\mathbb{Z}/2\mathbb{Z}$

**$\sqrt[n]{z}$ over $\mathbb{C}^*$:**
- Fiber: $n$ points
- Loop around origin: cyclic permutation $(1 \; 2 \; \cdots \; n)$
- Monodromy group: $\mathbb{Z}/n\mathbb{Z}$

**General $\sqrt{P(z)}$ with branch points $a_1, \ldots, a_n$:**
- Loop around $a_i$ alone: transposition (swaps sheets)
- Product of all these loops = identity (since loops compose trivially around all branch points)

#### 12.4 Deck Transformations and Galois Coverings

**Definition:** A **deck transformation** (or covering automorphism) of $\pi: X \to Y$ is a biholomorphism $\phi: X \to X$ with $\pi \circ \phi = \pi$.

**Deck group:** $\text{Deck}(X/Y) = \{\text{deck transformations}\}$

**Regular (Galois) covering:** $|\text{Deck}(X/Y)| = $ degree of $\pi$. Equivalently, the monodromy group acts transitively.

**Example:** $z \mapsto z^n: \mathbb{C}^* \to \mathbb{C}^*$ has deck group $\mathbb{Z}/n\mathbb{Z}$ generated by $z \mapsto e^{2\pi i/n} z$.

---

### XIII. GENUS AND TOPOLOGICAL TYPE

#### 13.1 Topological Classification

**Theorem:** Every compact Riemann surface is an orientable closed surface, determined up to diffeomorphism by its **genus** $g \geq 0$.

Genus $g$ = number of "handles" on the surface.

| Genus | Surface | Standard Model |
|-------|---------|----------------|
| 0 | Sphere | $\hat{\mathbb{C}}$ |
| 1 | Torus | $\mathbb{C}/\Lambda$ |
| 2 | Double torus | Connected sum of two tori |
| $g$ | $g$-holed torus | Connected sum of $g$ tori |

#### 13.2 Euler Characteristic

**Definition:** For a compact surface of genus $g$:

$$\chi = 2 - 2g$$

**Triangulation formula:** For a triangulation with $V$ vertices, $E$ edges, $F$ faces:

$$\chi = V - E + F$$

#### 13.3 Riemann-Hurwitz Formula

**Theorem:** Let $f: X \to Y$ be a non-constant holomorphic map of degree $n$ between compact Riemann surfaces. Then:

$$2g_X - 2 = n(2g_Y - 2) + \sum_{p \in X} (e_p - 1)$$

where $e_p$ is the ramification index at $p$.

**Alternative form:** Using the ramification divisor $R = \sum (e_p - 1) \cdot p$:

$$\chi(X) = n \cdot \chi(Y) - \deg R$$

**Corollary:** The total ramification $\sum (e_p - 1)$ is always even.

#### 13.4 Computing Genus from Algebraic Equations

**Smooth plane curve:** $C = \{[x:y:z] \in \mathbb{CP}^2 : F(x,y,z) = 0\}$ of degree $d$:

$$g = \frac{(d-1)(d-2)}{2}$$

**Hyperelliptic curve:** $w^2 = \prod_{i=1}^{2g+2}(z - a_i)$ or $w^2 = \prod_{i=1}^{2g+1}(z - a_i)$:

$$g = g$$

**Proof via Riemann-Hurwitz:** The 2:1 cover $X \to \mathbb{CP}^1$ has:
- $n = 2$, $g_Y = 0$
- Ramification: one point of index 2 over each $a_i$ and (if $2g+1$ roots) over $\infty$
- Total ramification = $2g + 2$
- $2g_X - 2 = 2(-2) + (2g + 2) = 2g - 2$, so $g_X = g$

#### 13.5 Examples

| Curve | Degree/Type | Genus |
|-------|-------------|-------|
| $\mathbb{CP}^1$ | Rational | 0 |
| Smooth conic | $d = 2$ plane curve | 0 |
| Smooth cubic | $d = 3$ plane curve | 1 |
| Smooth quartic | $d = 4$ plane curve | 3 |
| $y^2 = x^3 - x$ | Elliptic | 1 |
| $y^2 = x^5 - 1$ | Hyperelliptic | 2 |
| $y^2 = x^{2g+1} + \cdots$ | Hyperelliptic | $g$ |

---

### XIV. HOLOMORPHIC AND MEROMORPHIC FUNCTIONS ON RIEMANN SURFACES

#### 14.1 Holomorphic Maps Between Surfaces

**Definition:** $f: X \to Y$ is holomorphic if in local coordinates it is given by holomorphic functions.

**Key properties:**
- Composition of holomorphic maps is holomorphic
- Non-constant holomorphic maps are open (Open Mapping Theorem)
- Non-constant holomorphic map between compact surfaces has finite fibers

**Degree:** If $f: X \to Y$ is non-constant and $X$ is compact, the number of preimages $|f^{-1}(y)|$ (counting multiplicity) is constant = $\deg f$.

#### 14.2 Meromorphic Functions

**Definition:** A **meromorphic function** on $X$ is a holomorphic map $f: X \to \hat{\mathbb{C}}$ that is not identically $\infty$.

Equivalently: in local coordinates, $f$ is meromorphic (holomorphic except for poles).

**Field of meromorphic functions:** $\mathcal{M}(X)$ forms a field under pointwise operations.

**Theorem:** $\mathcal{M}(\hat{\mathbb{C}}) = \mathbb{C}(z)$ (rational functions).

**Theorem:** For compact $X$ of genus $g \geq 1$, $\mathcal{M}(X)$ is a finite extension of $\mathbb{C}(z)$ of degree $\leq g + 1$.

#### 14.3 Global Properties

**On compact Riemann surfaces:**
- The only holomorphic functions $X \to \mathbb{C}$ are constants (Maximum Modulus Principle)
- Meromorphic functions always have poles
- Existence of non-constant meromorphic functions is guaranteed by Riemann-Roch

#### 14.4 Weierstrass $\wp$-Function

On a torus $X = \mathbb{C}/\Lambda$ where $\Lambda = \mathbb{Z}\omega_1 + \mathbb{Z}\omega_2$:

**Definition:** The Weierstrass $\wp$-function is:

$$\wp(z) = \frac{1}{z^2} + \sum_{\omega \in \Lambda \setminus \{0\}} \left(\frac{1}{(z - \omega)^2} - \frac{1}{\omega^2}\right)$$

**Properties:**
- Meromorphic on $\mathbb{C}$, doubly periodic: $\wp(z + \omega) = \wp(z)$ for $\omega \in \Lambda$
- Pole of order 2 at each lattice point, no other singularities
- Even function: $\wp(-z) = \wp(z)$
- Differential equation: $(\wp')^2 = 4\wp^3 - g_2\wp - g_3$ where $g_2, g_3$ are lattice invariants

**Fundamental theorem:** $\mathcal{M}(\mathbb{C}/\Lambda) = \mathbb{C}(\wp, \wp')$.

---

### XV. HOLOMORPHIC DIFFERENTIALS (1-FORMS)

#### 15.1 Definition

A **holomorphic 1-form** (or **abelian differential of the first kind**) on a Riemann surface $X$ is a section of the cotangent bundle $\Omega^1_X$ that is holomorphic in local coordinates.

**Local expression:** In coordinates $z$, $\omega = f(z) \, dz$ where $f$ is holomorphic.

**Transformation rule:** If $w = \phi(z)$ is a coordinate change, then $dz = \phi'(w)^{-1} \, dw$, so:

$$f(z) \, dz = f(\phi(w)) \phi'(w)^{-1} \, dw = g(w) \, dw$$

#### 15.2 Space of Holomorphic Differentials

**Theorem:** For a compact Riemann surface $X$ of genus $g$:

$$\dim_\mathbb{C} H^0(X, \Omega^1_X) = g$$

**Basis for genus 1 (torus $\mathbb{C}/\Lambda$):** $dz$ (pulled back from $\mathbb{C}$)

**Basis for hyperelliptic curve $y^2 = P(z)$ of genus $g$:**

$$\frac{dz}{y}, \quad \frac{z \, dz}{y}, \quad \ldots, \quad \frac{z^{g-1} \, dz}{y}$$

#### 15.3 Period Matrix

Choose a canonical homology basis: $A_1, \ldots, A_g, B_1, \ldots, B_g$ with intersection numbers $A_i \cdot A_j = B_i \cdot B_j = 0$, $A_i \cdot B_j = \delta_{ij}$.

Choose a normalized basis $\omega_1, \ldots, \omega_g$ of holomorphic differentials with:

$$\oint_{A_i} \omega_j = \delta_{ij}$$

The **period matrix** is:

$$\Omega_{ij} = \oint_{B_i} \omega_j$$

**Properties of $\Omega$:**
- $\Omega$ is symmetric: $\Omega_{ij} = \Omega_{ji}$
- $\text{Im}(\Omega)$ is positive definite
- $\Omega$ lies in the **Siegel upper half-space** $\mathfrak{H}_g$

#### 15.4 Riemann Bilinear Relations

For holomorphic differentials $\omega$ and $\eta$:

$$\sum_{i=1}^g \left(\oint_{A_i} \omega \oint_{B_i} \eta - \oint_{B_i} \omega \oint_{A_i} \eta\right) = 0$$

**First Riemann relation:** Taking $\omega = \eta = \omega_j$:

$$\text{Im}\left(\oint_{A_j} \bar{\omega}_j \oint_{B_j} \omega_j\right) \geq 0$$

with equality iff $\omega_j = 0$.

**Second Riemann relation:** $\Omega$ is symmetric and $\text{Im}(\Omega) > 0$.

#### 15.5 Abel-Jacobi Map

**Definition:** The **Jacobian** of $X$ is:

$$\text{Jac}(X) = \mathbb{C}^g / \Lambda$$

where $\Lambda = \mathbb{Z}^g + \Omega \mathbb{Z}^g$ is the period lattice.

**Abel-Jacobi map:** Fix a base point $p_0 \in X$. Define:

$$\mu: X \to \text{Jac}(X), \quad p \mapsto \left(\int_{p_0}^p \omega_1, \ldots, \int_{p_0}^p \omega_g\right) \mod \Lambda$$

**Properties:**
- $\mu$ is a holomorphic embedding of $X$ into $\text{Jac}(X)$
- Extends to divisors: $\mu(D) = \sum n_i \mu(p_i)$ for $D = \sum n_i p_i$
- **Abel's theorem:** $D$ is a principal divisor iff $\mu(D) = 0$ in $\text{Jac}(X)$

---

## LAMBDA 99 -- MASTER MODULI & UNIFORMIZATION KERNEL

### XVI. UNIFORMIZATION THEOREM

#### 16.1 Statement

**Theorem (Uniformization):** Every simply connected Riemann surface is biholomorphic to exactly one of:

1. $\hat{\mathbb{C}}$ (the Riemann sphere)
2. $\mathbb{C}$ (the complex plane)
3. $\mathbb{D}$ (the unit disk) $\cong \mathbb{H}$ (the upper half-plane)

#### 16.2 Consequences for All Riemann Surfaces

Every Riemann surface $X$ is of the form $\tilde{X}/\Gamma$ where:
- $\tilde{X}$ is the universal cover (one of the three model spaces)
- $\Gamma$ is a discrete group of biholomorphic automorphisms acting freely and properly discontinuously

**Classification by genus:**

| Genus | Universal Cover | Automorphism Group | Example |
|-------|----------------|-------------------|---------|
| 0 | $\hat{\mathbb{C}}$ | $PSL(2, \mathbb{C})$ | $\hat{\mathbb{C}}$ itself |
| 1 | $\mathbb{C}$ | Translations | Torus $\mathbb{C}/\Lambda$ |
| $\geq 2$ | $\mathbb{H}$ | Fuchsian group $\Gamma \subset PSL(2, \mathbb{R})$ | Hyperbolic surfaces |

#### 16.3 Elliptic, Parabolic, and Hyperbolic Surfaces

**Elliptic (genus 0):** Universal cover $\hat{\mathbb{C}}$. Only example: $\hat{\mathbb{C}}$ itself.

**Parabolic (genus 1 or specific non-compact surfaces):** Universal cover $\mathbb{C}$.
- Compact: tori $\mathbb{C}/\Lambda$
- Non-compact: $\mathbb{C}$, $\mathbb{C}^*$, punctured torus

**Hyperbolic (genus $\geq 2$ or punctured surfaces):** Universal cover $\mathbb{H}$ (or $\mathbb{D}$).
- Compact: quotients $\mathbb{H}/\Gamma$ for Fuchsian groups
- Admits hyperbolic (constant curvature $-1$) metric

#### 16.4 Fuchsian Groups

**Definition:** A **Fuchsian group** is a discrete subgroup $\Gamma \subset PSL(2, \mathbb{R})$ acting on $\mathbb{H}$.

**Classification of elements:** Each $\gamma \in PSL(2, \mathbb{R})$ is:
- **Elliptic:** $|\text{tr}(\gamma)| < 2$ (rotation, fixed point in $\mathbb{H}$)
- **Parabolic:** $|\text{tr}(\gamma)| = 2$ (translation, fixed point on $\partial\mathbb{H}$)
- **Hyperbolic:** $|\text{tr}(\gamma)| > 2$ (dilation along axis)

**For compact $\mathbb{H}/\Gamma$:** $\Gamma$ contains only hyperbolic elements (except identity).

**Fundamental domain:** A region $F \subset \mathbb{H}$ such that $\mathbb{H} = \bigcup_{\gamma \in \Gamma} \gamma \cdot F$ with disjoint interiors.

---

### XVII. MODULI OF COMPLEX STRUCTURES

#### 17.1 The Moduli Problem

**Question:** How many "essentially different" complex structures exist on a surface of genus $g$?

**Equivalence:** Two Riemann surfaces are **biholomorphically equivalent** if there exists a biholomorphic map between them.

#### 17.2 Moduli Space $\mathcal{M}_g$

**Definition:** The **moduli space** $\mathcal{M}_g$ is the set of biholomorphism classes of compact Riemann surfaces of genus $g$.

**Dimension formula:**

| Genus | $\dim_\mathbb{C} \mathcal{M}_g$ | Description |
|-------|--------------------------------|-------------|
| 0 | 0 | Unique: $\hat{\mathbb{C}}$ |
| 1 | 1 | Parameterized by $j$-invariant |
| $g \geq 2$ | $3g - 3$ | "Riemann's count" |

**Riemann's count for $g \geq 2$:**
- A genus $g$ surface is a $2(2g-1)$-sheeted cover of $\mathbb{CP}^1$ with $2(2g + 2g - 2) = 4g$ branch points
- Branch points give $4g$ complex parameters minus 3 for automorphisms of $\mathbb{CP}^1$: $4g - 3 = 3g - 3$ for $g \geq 2$

#### 17.3 Moduli of Elliptic Curves

An elliptic curve $E = \mathbb{C}/\Lambda$ is determined by the lattice $\Lambda = \mathbb{Z} + \mathbb{Z}\tau$ where $\tau \in \mathbb{H}$.

**Equivalence:** $\tau$ and $\tau'$ give isomorphic curves iff $\tau' = \frac{a\tau + b}{c\tau + d}$ for $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in SL(2, \mathbb{Z})$.

**Moduli space:** $\mathcal{M}_1 = \mathbb{H}/PSL(2, \mathbb{Z})$

**$j$-invariant:** A holomorphic function $j: \mathbb{H} \to \mathbb{C}$ that is $SL(2, \mathbb{Z})$-invariant and induces an isomorphism $\mathcal{M}_1 \xrightarrow{\sim} \mathbb{C}$.

**Formula:** $j(\tau) = \frac{1728 g_2(\tau)^3}{g_2(\tau)^3 - 27 g_3(\tau)^2}$ where $g_2, g_3$ are Eisenstein series.

#### 17.4 Kodaira-Spencer Deformation Theory

**Infinitesimal deformations:** The tangent space to $\mathcal{M}_g$ at $[X]$ is:

$$T_{[X]} \mathcal{M}_g \cong H^1(X, T_X)$$

where $T_X = (\Omega^1_X)^*$ is the tangent sheaf.

**Dimension:** By Serre duality and Riemann-Roch:

$$\dim H^1(X, T_X) = \dim H^0(X, \Omega^1_X \otimes \Omega^1_X) = \dim H^0(X, K_X^2) = 3g - 3$$

for $g \geq 2$.

#### 17.5 Deligne-Mumford Compactification

**Problem:** $\mathcal{M}_g$ is not compact (surfaces can degenerate).

**Solution:** Add **stable curves** (nodal curves with finite automorphism group).

**$\overline{\mathcal{M}}_g$:** The Deligne-Mumford compactification is a projective variety (orbifold) containing $\mathcal{M}_g$ as a dense open subset.

**Boundary:** $\overline{\mathcal{M}}_g \setminus \mathcal{M}_g$ parameterizes stable curves with nodes (pinching handles).

---

### XVIII. TEICHMULLER SPACE

#### 18.1 Definition

**Teichmuller space** $\mathcal{T}_g$ is the space of **marked** Riemann surfaces of genus $g$.

**Marking:** A homeomorphism $\phi: \Sigma_g \to X$ from a fixed reference surface $\Sigma_g$.

**Equivalence:** $(\phi_1, X_1) \sim (\phi_2, X_2)$ if there exists a biholomorphism $f: X_1 \to X_2$ homotopic to $\phi_2 \circ \phi_1^{-1}$.

**Relation to moduli space:**

$$\mathcal{M}_g = \mathcal{T}_g / \text{MCG}(\Sigma_g)$$

where $\text{MCG}(\Sigma_g) = \text{Diff}^+(\Sigma_g) / \text{Diff}_0(\Sigma_g)$ is the **mapping class group**.

#### 18.2 Topological Properties

**Theorem:** $\mathcal{T}_g \cong \mathbb{R}^{6g-6}$ for $g \geq 2$.

In particular:
- $\mathcal{T}_g$ is contractible
- $\mathcal{T}_g$ is simply connected
- All homotopy groups vanish

**Consequence:** All topological complexity of $\mathcal{M}_g$ comes from the mapping class group action.

#### 18.3 Fenchel-Nielsen Coordinates

Choose a pants decomposition of $\Sigma_g$: cut along $3g - 3$ disjoint simple closed curves to obtain $2g - 2$ pairs of pants.

**Coordinates on $\mathcal{T}_g$:**
- $3g - 3$ **length parameters** $\ell_i > 0$: hyperbolic length of the $i$-th curve
- $3g - 3$ **twist parameters** $\tau_i \in \mathbb{R}$: how much to twist when gluing

**Map:** $(\ell_1, \ldots, \ell_{3g-3}, \tau_1, \ldots, \tau_{3g-3}) \mapsto$ marked hyperbolic surface

This gives a real-analytic diffeomorphism $\mathcal{T}_g \cong (\mathbb{R}_{>0})^{3g-3} \times \mathbb{R}^{3g-3}$.

#### 18.4 Teichmuller Metric

**Definition:** The **Teichmuller distance** between two marked surfaces is:

$$d_T(X_1, X_2) = \frac{1}{2} \inf_f \log K(f)$$

where $f: X_1 \to X_2$ runs over quasiconformal maps in the correct homotopy class and $K(f)$ is the maximal dilatation.

**Properties:**
- Complete metric
- Geodesics are given by Teichmuller maps (extremal quasiconformal maps)
- $\mathcal{T}_g$ is a complete metric space

#### 18.5 Weil-Petersson Metric

An alternative metric from the Petersson inner product on quadratic differentials:

$$\langle \phi, \psi \rangle_{WP} = \int_X \frac{\phi \bar{\psi}}{\rho^2}$$

where $\rho$ is the hyperbolic metric on $X$.

**Properties:**
- Kahler metric on $\mathcal{T}_g$
- Negative curvature (but not complete)
- Descends to a metric on $\mathcal{M}_g$

---

## LAMBDA 100 -- MASTER COMPLEX GEOMETRY & LINE BUNDLE KERNEL

### XIX. DIVISORS ON RIEMANN SURFACES

#### 19.1 Definition

**Definition:** A **divisor** on a Riemann surface $X$ is a formal finite sum:

$$D = \sum_{p \in X} n_p \cdot p$$

where $n_p \in \mathbb{Z}$ and only finitely many $n_p \neq 0$.

**Degree:** $\deg D = \sum_p n_p$

**Effective divisor:** $D \geq 0$ means all $n_p \geq 0$.

**Support:** $\text{supp}(D) = \{p : n_p \neq 0\}$

#### 19.2 Divisor of a Meromorphic Function

For $f \in \mathcal{M}(X)^*$ (nonzero meromorphic function), define:

$$\text{div}(f) = \sum_{p \in X} \text{ord}_p(f) \cdot p$$

where $\text{ord}_p(f)$ is the order of zero (positive) or pole (negative) at $p$.

**Properties:**
- $\text{div}(fg) = \text{div}(f) + \text{div}(g)$
- $\text{div}(f/g) = \text{div}(f) - \text{div}(g)$
- $\deg(\text{div}(f)) = 0$ for compact $X$

#### 19.3 Principal Divisors and Linear Equivalence

**Definition:** A divisor $D$ is **principal** if $D = \text{div}(f)$ for some $f \in \mathcal{M}(X)^*$.

**Linear equivalence:** $D_1 \sim D_2$ if $D_1 - D_2$ is principal.

**Divisor class group:**

$$\text{Cl}(X) = \text{Div}(X) / \text{PDiv}(X)$$

**Degree map:** $\deg: \text{Cl}(X) \to \mathbb{Z}$ is well-defined (principal divisors have degree 0).

**Picard group:** $\text{Pic}^0(X) = \ker(\deg) \cong \text{Jac}(X)$ (the degree-0 part).

#### 19.4 Canonical Divisor

**Definition:** The **canonical divisor** $K$ is the divisor of any nonzero meromorphic differential $\omega$.

In local coordinates, if $\omega = f(z) \, dz$, then $K$ has order $\text{ord}_p(f)$ at $p$.

**Degree of canonical divisor:**

$$\deg K = 2g - 2$$

This follows from Riemann-Hurwitz applied to any meromorphic function $X \to \mathbb{CP}^1$.

---

### XX. LINE BUNDLES

#### 20.1 Definition

A **holomorphic line bundle** $L \to X$ is a rank-1 holomorphic vector bundle:
- Total space $L$, base $X$, projection $\pi: L \to X$
- Each fiber $L_p = \pi^{-1}(p) \cong \mathbb{C}$
- Local trivializations $\phi_\alpha: \pi^{-1}(U_\alpha) \xrightarrow{\sim} U_\alpha \times \mathbb{C}$
- Transition functions $g_{\alpha\beta}: U_\alpha \cap U_\beta \to \mathbb{C}^*$ are holomorphic

**Transition cocycle condition:** $g_{\alpha\beta} g_{\beta\gamma} g_{\gamma\alpha} = 1$ on triple overlaps.

#### 20.2 Operations on Line Bundles

**Tensor product:** $L_1 \otimes L_2$ with transitions $g^{(1)}_{\alpha\beta} g^{(2)}_{\alpha\beta}$

**Dual:** $L^* = L^{-1}$ with transitions $g_{\alpha\beta}^{-1}$

**Powers:** $L^n = L \otimes \cdots \otimes L$ ($n$ times) with transitions $g_{\alpha\beta}^n$

**Group structure:** Line bundles form a group under $\otimes$, with identity = trivial bundle.

#### 20.3 Divisors and Line Bundles

**Correspondence:** There is a canonical isomorphism:

$$\text{Cl}(X) \xrightarrow{\sim} \text{Pic}(X)$$

where $\text{Pic}(X)$ is the group of (isomorphism classes of) holomorphic line bundles.

**Construction $D \mapsto \mathcal{O}(D)$:**
- Cover $X$ by open sets $U_\alpha$
- Choose local equations $f_\alpha$ for $D$ on $U_\alpha$ (i.e., $\text{div}(f_\alpha)|_{U_\alpha} = D|_{U_\alpha}$)
- Transition functions: $g_{\alpha\beta} = f_\alpha / f_\beta$

**Inverse $L \mapsto D$:** Take a meromorphic section $s$ of $L$; set $D = \text{div}(s)$.

#### 20.4 Canonical Bundle

**Definition:** The **canonical bundle** is $K_X = \Omega^1_X$ (the cotangent bundle).

**Sections:** Holomorphic sections of $K_X$ are holomorphic 1-forms.

**Degree:** $\deg K_X = 2g - 2$

**Serre duality:** $H^1(X, L) \cong H^0(X, K_X \otimes L^{-1})^*$

#### 20.5 Sections of Line Bundles

**Global sections:** $H^0(X, L)$ = holomorphic sections of $L \to X$.

**For $L = \mathcal{O}(D)$:**

$$H^0(X, \mathcal{O}(D)) = \mathcal{L}(D) = \{f \in \mathcal{M}(X)^* : \text{div}(f) + D \geq 0\} \cup \{0\}$$

These are meromorphic functions whose poles are "bounded" by $D$.

**Notation:** $\ell(D) = \dim H^0(X, \mathcal{O}(D))$

---

### XXI. RIEMANN-ROCH THEOREM

#### 21.1 Statement

**Theorem (Riemann-Roch):** For any divisor $D$ on a compact Riemann surface $X$ of genus $g$:

$$\ell(D) - \ell(K - D) = \deg D - g + 1$$

**Equivalent formulation using cohomology:**

$$h^0(D) - h^1(D) = \deg D - g + 1$$

where $h^i(D) = \dim H^i(X, \mathcal{O}(D))$.

**Using Serre duality:** $h^1(D) = h^0(K - D)$, recovering the first form.

#### 21.2 Special Cases

**$D = 0$:**
$$\ell(0) - \ell(K) = 0 - g + 1$$
$$1 - g = 1 - g \quad \checkmark$$

(Since $\ell(0) = 1$ (only constants) and $\ell(K) = g$ (holomorphic differentials).)

**$D = K$:**
$$\ell(K) - \ell(0) = (2g - 2) - g + 1 = g - 1$$
$$g - 1 = g - 1 \quad \checkmark$$

**$\deg D > 2g - 2$:** Then $\deg(K - D) < 0$, so $\ell(K - D) = 0$. Thus:
$$\ell(D) = \deg D - g + 1$$

**$\deg D < 0$:** Then $\ell(D) = 0$ (no effective divisors of negative degree).

#### 21.3 Proof Sketch

**Approach 1 (Cech cohomology):**
1. Express $\ell(D)$ and $\ell(K-D)$ as Cech cohomology dimensions
2. Use the long exact sequence from $0 \to \mathcal{O}(D-p) \to \mathcal{O}(D) \to \mathbb{C}_p \to 0$
3. Induct on $\deg D$, using that adding/removing a point changes the Euler characteristic predictably

**Approach 2 (Hodge theory/index theorem):**
1. The Riemann-Roch number is the index of the $\bar{\partial}$-operator on sections of $\mathcal{O}(D)$
2. Apply the Atiyah-Singer index theorem
3. The index depends only on topological data (degree of $D$ and genus)

#### 21.4 Corollaries

**Existence of meromorphic functions:** Every compact Riemann surface of genus $g$ admits a meromorphic function with at most $g + 1$ poles.

*Proof:* For $D = (g+1) \cdot p$, $\deg D = g + 1 > 2g - 2$ (for $g \geq 0$), so $\ell(D) = g + 1 - g + 1 = 2 > 1$. Thus non-constant functions exist in $\mathcal{L}(D)$.

**Riemann's inequality:** $\ell(D) \geq \deg D - g + 1$ for all $D$ (since $\ell(K - D) \geq 0$).

---

### XXII. APPLICATIONS OF RIEMANN-ROCH

#### 22.1 Embedding Theorems

**Very ample divisors:** $D$ is **very ample** if $\mathcal{O}(D)$ embeds $X$ into projective space.

**Theorem:** If $\deg D \geq 2g + 1$, then $D$ is very ample.

*Proof sketch:* Need $\ell(D - p - q) = \ell(D) - 2$ for all distinct $p, q$. By Riemann-Roch, this holds when the Serre dual vanishes, i.e., when $\deg(K - D + p + q) < 0$, i.e., $\deg D > 2g$.

**Corollary:** Every compact Riemann surface embeds in $\mathbb{CP}^{2g+1}$.

#### 22.2 Weierstrass Gap Theorem

**Definition:** A positive integer $n$ is a **gap** at $p \in X$ if there is no meromorphic function with a pole of order exactly $n$ at $p$ and no other poles.

**Theorem (Weierstrass):** At each point $p$ of a genus-$g$ surface, there are exactly $g$ gaps, all less than $2g$.

*Proof:* Consider $D_n = n \cdot p$. We have $\ell(D_n) = n - g + 1$ for $n > 2g - 2$. For $n \leq 2g - 2$, $\ell(D_n)$ may be larger than $n - g + 1$. Gaps occur when $\ell(D_n) = \ell(D_{n-1})$. Total gaps = $g$.

**Gap sequence:** $(1, 2, \ldots, g)$ at a generic point. At special **Weierstrass points**, gaps may differ.

#### 22.3 Weierstrass Points

**Definition:** A point $p$ is a **Weierstrass point** if the gap sequence at $p$ differs from $(1, 2, \ldots, g)$.

**Theorem:** On a genus-$g$ surface with $g \geq 2$:
- The number of Weierstrass points is between $2g + 2$ and $g^3 - g$
- For hyperelliptic curves: exactly $2g + 2$ Weierstrass points (the branch points)

---

### XXIII. THETA FUNCTIONS

#### 23.1 Definition

**Riemann theta function:** For $z \in \mathbb{C}^g$ and period matrix $\Omega \in \mathfrak{H}_g$:

$$\theta(z, \Omega) = \sum_{n \in \mathbb{Z}^g} \exp\left(\pi i \, n^T \Omega n + 2\pi i \, n^T z\right)$$

**Convergence:** Absolute and uniform on compact sets (since $\text{Im}(\Omega) > 0$).

#### 23.2 Quasi-Periodicity

**Lattice translations:**

$$\theta(z + e_j, \Omega) = \theta(z, \Omega)$$

$$\theta(z + \Omega e_j, \Omega) = \exp\left(-\pi i \Omega_{jj} - 2\pi i z_j\right) \theta(z, \Omega)$$

where $e_j$ is the $j$-th standard basis vector.

**Consequence:** $\theta$ is not periodic, but transforms by a simple factor under $\Lambda = \mathbb{Z}^g + \Omega \mathbb{Z}^g$ translations.

#### 23.3 Theta Divisor

**Definition:** The **theta divisor** is:

$$\Theta = \{z \in \text{Jac}(X) : \theta(z, \Omega) = 0\}$$

**Properties:**
- $\Theta$ is an analytic hypersurface in $\text{Jac}(X)$
- $\Theta$ is a translate of the image of $X^{(g-1)}$ ($(g-1)$-fold symmetric product) under Abel-Jacobi
- $\dim \Theta = g - 1$

#### 23.4 Theta Characteristics

**Definition:** A **theta characteristic** is a divisor class $\kappa$ with $2\kappa = K$ (half-canonical).

On a genus-$g$ curve, there are $2^{2g}$ theta characteristics.

**Classification:**
- **Even:** $h^0(\kappa) \equiv 0 \pmod 2$
- **Odd:** $h^0(\kappa) \equiv 1 \pmod 2$

Count: $(2^{g-1})(2^g + 1)$ even, $(2^{g-1})(2^g - 1)$ odd.

#### 23.5 Jacobi Inversion Problem

**Problem:** Given $\zeta \in \text{Jac}(X)$, find a divisor $D$ of degree $g$ with $\mu(D) = \zeta$.

**Theorem (Jacobi Inversion):** For generic $\zeta$, there exists a unique effective divisor $D$ of degree $g$ with $\mu(D) = \zeta$.

**Solution via theta:** The divisor $D = \sum_{i=1}^g p_i$ satisfies $\theta(\mu(D) - \zeta) = 0$.

#### 23.6 Applications

**Integrable systems:** Theta functions provide explicit solutions to:
- KdV equation: $u(x,t) = -2 \partial_x^2 \log \theta(Ux + Vt + z_0)$
- KP hierarchy
- Toda lattice

**String theory:** Partition functions on Riemann surfaces involve products of theta functions.

**Number theory:** Modularity of theta functions connects to:
- Jacobi's formula: $\theta_3(q)^4 = 1 + 8\sum_{n=1}^\infty \frac{nq^n}{1-(-q)^n}$
- Representations as sums of squares

---

## QUICK REFERENCE CARD

```
ANALYTIC FUNCTION VERIFICATION:
  INPUT: Function f on domain U

  STEP 1: Check Cauchy-Riemann
    [] u_x = v_y?
    [] u_y = -v_x?
    YES -> Holomorphic

  STEP 2: Identify singularities
    For each singularity z_0:
      [] Bounded near z_0? -> Removable
      [] |f(z)| -> infty? -> Pole (find order m)
      [] Neither? -> Essential

  STEP 3: Classify domain
    [] Simply connected? -> Riemann mapping to disk exists
    [] Multiply connected? -> Moduli matter

  OUTPUT: (holomorphic_on, singularities, domain_type)
```

```
RESIDUE COMPUTATION:
  INPUT: f with isolated singularity at z_0

  CASE 1: Simple pole (m = 1)
    Res = lim_{z -> z_0} (z - z_0) f(z)

  CASE 2: Pole of order m >= 2
    Res = (1/(m-1)!) lim_{z -> z_0} d^{m-1}/dz^{m-1} [(z-z_0)^m f(z)]

  CASE 3: f = g/h, simple zero of h at z_0
    Res = g(z_0) / h'(z_0)

  CASE 4: Essential singularity
    Compute Laurent series, extract a_{-1}

  OUTPUT: Res_{z_0}(f)
```

```
CONTOUR INTEGRAL EVALUATION:
  INPUT: Integral int_{-infty}^{infty} f(x) dx

  STEP 1: Identify poles of f in C
  STEP 2: Choose contour
    [] f decays like 1/|z|^{1+epsilon}? -> Semicircle
    [] f has e^{iax} factor (a > 0)? -> Upper semicircle + Jordan
    [] Branch cut needed? -> Keyhole contour
    [] Poles on real axis? -> Indent

  STEP 3: Apply residue theorem
    int_contour = 2 pi i sum Res (upper half-plane poles)

  STEP 4: Show arc contribution vanishes
    [] Use Jordan's lemma or direct estimate

  OUTPUT: int_{-infty}^{infty} f(x) dx = 2 pi i sum Res
```

```
RIEMANN SURFACE CONSTRUCTION:
  INPUT: Algebraic equation P(z, w) = 0

  STEP 1: Find branch points
    Solve: P = 0 and dP/dw = 0 simultaneously
    Branch points = values of z

  STEP 2: Determine sheets and monodromy
    Generic fiber has n = deg_w(P) points
    Loop around each branch point -> permutation in S_n

  STEP 3: Compute genus
    Riemann-Hurwitz: 2g - 2 = n(2 * 0 - 2) + sum(e_p - 1)
    Or: degree formula for smooth plane curves

  OUTPUT: (branch_points, monodromy, genus)
```

```
GENUS COMPUTATION:
  INPUT: Compact Riemann surface X

  METHOD 1: Riemann-Hurwitz
    Find cover f: X -> CP^1 of degree n
    Count ramification: R = sum(e_p - 1)
    g = (R - 2n + 2) / 2 + 1

  METHOD 2: Smooth plane curve degree d
    g = (d-1)(d-2) / 2

  METHOD 3: Hyperelliptic w^2 = P(z)
    g = floor((deg P - 1) / 2)

  METHOD 4: Count holomorphic differentials
    g = dim H^0(X, Omega^1)

  OUTPUT: genus g
```

```
RIEMANN-ROCH APPLICATION:
  INPUT: Divisor D on compact Riemann surface X of genus g

  STEP 1: Compute deg(D)

  STEP 2: Check degree bounds
    [] deg(D) < 0? -> l(D) = 0
    [] deg(D) > 2g - 2? -> l(D) = deg(D) - g + 1

  STEP 3: For 0 <= deg(D) <= 2g - 2
    l(D) = deg(D) - g + 1 + l(K - D)
    May need to analyze l(K - D) separately

  STEP 4: Serre duality (if needed)
    l(K - D) = h^1(D) = dim H^1(X, O(D))

  OUTPUT: l(D) = dim L(D)
```

```
DIVISOR <-> LINE BUNDLE CORRESPONDENCE:
  INPUT: Either divisor D or line bundle L

  DIVISOR -> LINE BUNDLE:
    Choose local equations f_alpha for D
    Transition functions: g_{alpha,beta} = f_alpha / f_beta
    Output: L = O(D)

  LINE BUNDLE -> DIVISOR:
    Choose meromorphic section s of L
    Output: D = div(s)

  DEGREE:
    deg(D) = deg(L) = c_1(L)[X]
    For O(D): deg = sum n_p

  TENSOR:
    O(D_1) tensor O(D_2) = O(D_1 + D_2)
    L^{-1} = L* (dual)
```

---

## CONNECTIONS TO OTHER LAMBDA KERNELS

| Lambda | Connection to Complex Analysis & Riemann Surfaces |
|--------|---------------------------------------------------|
| Lambda 11-15 (Measure/Probability) | $L^2$ spaces of holomorphic functions, harmonic measure |
| Lambda 21-25 (PDE/Optimization) | Laplace equation, harmonic functions, potential theory |
| Lambda 26 (Diff Geometry) | Riemann surfaces as complex manifolds, Kahler geometry |
| Lambda 27 (ADM/Gauge) | Holonomy, connections on line bundles, Chern classes |
| Lambda 28 (GR Core) | Penrose diagrams use conformal compactification |
| Lambda 29 (QG Fundamentals) | String worldsheets are Riemann surfaces, moduli in string theory |
| Lambda 30 (Functional Analysis) | Hardy spaces, Bergman spaces, Toeplitz operators |
| Lambda 61-65 (Pedagogy/Linguistics) | Complex analysis as a pedagogical exemplar of analytic thinking |
| Lambda 66 (Monads/Effects) | Riemann surfaces as branched covers ~ monadic composition |
| Lambda 68 (Algorithms) | Fast Fourier Transform, polynomial root-finding |
| Lambda 69 (Graphs/Tensors) | Dessins d'enfants: graphs encoding Riemann surface covers |
| Lambda 70 (Dynamical Systems) | Julia sets, Fatou sets, complex dynamics |
| Lambda 76-80 (Algebraic Geometry) | Algebraic curves = compact Riemann surfaces |
| Lambda 81-85 (Homological Algebra) | Sheaf cohomology, derived categories of coherent sheaves |
| Lambda 86-90 (Representation Theory) | Conformal field theory, Verlinde formula, modular functors |
| Lambda 91-95 (Number Theory) | Modular curves, elliptic curves, L-functions |

---

## NOTATION INDEX

| Symbol | Meaning |
|--------|---------|
| $\mathbb{C}$ | Complex plane |
| $\hat{\mathbb{C}}$ | Riemann sphere $\mathbb{C} \cup \{\infty\}$ |
| $\mathbb{D}$ | Unit disk $\{|z| < 1\}$ |
| $\mathbb{H}$ | Upper half-plane $\{\text{Im}(z) > 0\}$ |
| $\mathcal{O}(D)$ | Line bundle associated to divisor $D$ |
| $\mathcal{L}(D)$ | Space of meromorphic functions with $\text{div}(f) + D \geq 0$ |
| $\ell(D)$ | $\dim \mathcal{L}(D)$ |
| $K$ or $K_X$ | Canonical divisor/bundle |
| $\Omega^1_X$ | Sheaf of holomorphic 1-forms |
| $g$ | Genus of Riemann surface |
| $\text{Res}_{z_0}(f)$ | Residue of $f$ at $z_0$ |
| $\text{ord}_p(f)$ | Order of zero/pole of $f$ at $p$ |
| $\text{div}(f)$ | Divisor of meromorphic function $f$ |
| $\text{Jac}(X)$ | Jacobian variety of $X$ |
| $\mathcal{M}_g$ | Moduli space of genus-$g$ curves |
| $\mathcal{T}_g$ | Teichmuller space of genus $g$ |
| $\theta(z, \Omega)$ | Riemann theta function |
| $\wp(z)$ | Weierstrass elliptic function |

---

*Document generated by The Inspector (Lambda_complex 96-97, Lambda_riemann 98-100). Part of The Hundredfold Engine -- Advanced Math/Physics Extension (Lambdas 76-100), Panepistimion Council.*
