--- yaml
title: multivar_linalg
file_name: multivar_linalg.md
file_location: ~/anomalon/anomalon_kernel/.codex/tiers/t03_advanced_math/multivar_linalg.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Analyst: Multivariable Calculus & Linear Algebra Reference

**Lambda Kernels:** Lambda_grad, Lambda_hess, Lambda_spec, Lambda_svd
**Role:** Verify vector calculus operations, critical point classification, spectral decompositions, and matrix factorizations.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** Fifteenfold Lambda Engine Extension (Lambdas 11-15)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## LAMBDA 11 --- MASTER MULTIVARIABLE CALCULUS KERNEL

---

## I. GRADIENT & DIRECTIONAL DERIVATIVES

### 1.1 The Gradient in R^n

**Definition:** For f: R^n -> R differentiable at x, the gradient is:
\[
\nabla f(x) = \left( \frac{\partial f}{\partial x_1}, \frac{\partial f}{\partial x_2}, \ldots, \frac{\partial f}{\partial x_n} \right)
\]

**Geometric Interpretation:**
- nabla f points in the direction of steepest ascent
- |nabla f| gives the rate of maximum increase
- nabla f is perpendicular to level sets {x : f(x) = c}

### 1.2 Directional Derivative

**Definition:** The directional derivative of f at x in direction v (unit vector) is:
\[
D_v f(x) = \lim_{t \to 0} \frac{f(x + tv) - f(x)}{t}
\]

**Computation Formula:**
\[
D_v f(x) = \nabla f(x) \cdot v = \sum_{i=1}^n \frac{\partial f}{\partial x_i} v_i
\]
This gives the directional derivative per unit distance when \(v\) is a unit vector; for a non-unit direction vector \(v\), the rate of change per unit distance is
\[
\frac{D_v f(x)}{\|v\|} = \frac{\nabla f(x) \cdot v}{\|v\|}.
\]

**Warning:** v must be a unit vector for D_v f to represent the rate of change per unit distance.

### 1.3 Extremal Directions

**Maximum Rate of Increase:**
\[
\max_{|v|=1} D_v f = |\nabla f|, \quad \text{achieved when } v = \frac{\nabla f}{|\nabla f|}
\]

**Maximum Rate of Decrease:**
\[
\min_{|v|=1} D_v f = -|\nabla f|, \quad \text{achieved when } v = -\frac{\nabla f}{|\nabla f|}
\]

**Zero Directional Derivative:**
\[
D_v f = 0 \iff v \perp \nabla f \iff v \text{ is tangent to the level set}
\]

### 1.4 Gradient Decision Procedure

```
INPUT: Function f(x_1, ..., x_n), point p, direction vector w

STEP 1: COMPUTE PARTIAL DERIVATIVES
    Compute df/dx_i for i = 1, ..., n.

STEP 2: EVALUATE AT POINT
    nabla f(p) = (df/dx_1(p), ..., df/dx_n(p))

STEP 3: NORMALIZE DIRECTION (if needed)
    If |w| != 1, compute v = w/|w|

STEP 4: COMPUTE DIRECTIONAL DERIVATIVE
    D_v f(p) = nabla f(p) . v

STEP 5: INTERPRET RESULT
    D_v f > 0: f increases in direction v
    D_v f < 0: f decreases in direction v
    D_v f = 0: v is tangent to level set

OUTPUT: Gradient vector, directional derivative value, geometric interpretation
```

---

## II. HESSIAN & CRITICAL POINT CLASSIFICATION

### 2.1 The Hessian Matrix

**Definition:** For f: R^n -> R with continuous second partials:
\[
H_f(x) = \left[\frac{\partial^2 f}{\partial x_i \partial x_j}\right]_{n \times n}
\]

**Symmetry:** By Schwarz's theorem, H_f is symmetric when mixed partials are continuous.

**Quadratic Approximation:** Near critical point p (where nabla f(p) = 0):
\[
f(x) \approx f(p) + \frac{1}{2}(x-p)^T H_f(p) (x-p)
\]

### 2.2 Second Derivative Test via Eigenvalues

**Theorem:** Let p be a critical point of f. Let lambda_1, ..., lambda_n be eigenvalues of H_f(p).

| Eigenvalue Condition | Classification |
|---------------------|----------------|
| All lambda_i > 0 | Local minimum (H_f positive definite) |
| All lambda_i < 0 | Local maximum (H_f negative definite) |
| Some lambda_i > 0, some < 0 | Saddle point (H_f indefinite) |
| Some lambda_i = 0, rest same sign | Degenerate, test inconclusive |

**Equivalent Conditions for Positive Definiteness:**
1. All eigenvalues positive
2. All leading principal minors positive (Sylvester's criterion)
3. v^T H v > 0 for all v != 0

### 2.3 Two-Variable Special Case

**Discriminant Test:** At critical point (a,b), let D = f_{xx} f_{yy} - (f_{xy})^2.

| Condition | Classification |
|-----------|----------------|
| D > 0 and f_{xx} > 0 | Local minimum |
| D > 0 and f_{xx} < 0 | Local maximum |
| D < 0 | Saddle point |
| D = 0 | Test inconclusive |

### 2.4 Bordered Hessian for Constrained Optimization

For optimizing f(x) subject to g(x) = c:
\[
\bar{H} = \begin{pmatrix}
0 & \nabla g^T \\
\nabla g & H_L
\end{pmatrix}
\]
where H_L is the Hessian of the Lagrangian L = f - lambda g.

### 2.5 Critical Point Classification Procedure

```
INPUT: Function f(x_1, ..., x_n)

STEP 1: FIND CRITICAL POINTS
    Solve nabla f = 0

STEP 2: COMPUTE HESSIAN
    For each critical point p, compute H_f(p)

STEP 3: ANALYZE EIGENVALUES
    Method A: Compute eigenvalues directly
    Method B: Compute leading principal minors (Sylvester)

STEP 4: CLASSIFY
    All eigenvalues positive -> LOCAL MINIMUM
    All eigenvalues negative -> LOCAL MAXIMUM
    Mixed signs -> SADDLE POINT
    Zero eigenvalue -> DEGENERATE (higher-order analysis needed)

OUTPUT: List of critical points with classifications
```

---

## III. JACOBIAN FOR TRANSFORMATIONS

### 3.1 Jacobian Matrix

**Definition:** For F: R^n -> R^m with F = (F_1, ..., F_m):
\[
J_F(x) = \left[\frac{\partial F_i}{\partial x_j}\right]_{m \times n}
\]

**Linear Approximation:** F(x + h) approx F(x) + J_F(x) h

### 3.2 Change of Variables Formula

\[
\int_R f(x,y,\ldots)\, dx\, dy \cdots = \int_{T^{-1}(R)} f(T(u,v,\ldots)) |J_T|\, du\, dv \cdots
\]

### 3.3 Common Jacobians Reference Table

| Transformation | Jacobian \|J\| |
|---------------|----------|
| Polar: x = r cos(theta), y = r sin(theta) | r |
| Cylindrical: x = r cos(theta), y = r sin(theta), z = z | r |
| Spherical: x = rho sin(phi) cos(theta), y = rho sin(phi) sin(theta), z = rho cos(phi) | rho^2 sin(phi) |
| Linear: x = au + bv, y = cu + dv | \|ad - bc\| |

### 3.4 Inverse Function Theorem

**Theorem:** If F: R^n -> R^n is C^1 and det(J_F(a)) != 0, then F is locally invertible near a, and:
\[
J_{F^{-1}}(F(a)) = (J_F(a))^{-1}
\]

---

## IV. DIVERGENCE, CURL, AND VECTOR CALCULUS IDENTITIES

### 4.1 Differential Operators in R^3

| Operator | Input | Output | Formula |
|----------|-------|--------|---------|
| Gradient | Scalar | Vector | nabla f = (f_x, f_y, f_z) |
| Divergence | Vector | Scalar | nabla . F = dF_1/dx + dF_2/dy + dF_3/dz |
| Curl | Vector | Vector | nabla x F (determinant formula) |
| Laplacian | Scalar | Scalar | nabla^2 f = f_xx + f_yy + f_zz |

### 4.2 Fundamental Identities

**Zero Composition:**
\[
\nabla \times (\nabla f) = \mathbf{0}, \quad \nabla \cdot (\nabla \times \mathbf{F}) = 0
\]

**Product Rules:**
\[
\nabla(fg) = f\nabla g + g\nabla f
\]
\[
\nabla \cdot (f\mathbf{F}) = f(\nabla \cdot \mathbf{F}) + \mathbf{F} \cdot \nabla f
\]
\[
\nabla \times (f\mathbf{F}) = f(\nabla \times \mathbf{F}) + (\nabla f) \times \mathbf{F}
\]

**Second-Order:**
\[
\nabla \times (\nabla \times \mathbf{F}) = \nabla(\nabla \cdot \mathbf{F}) - \nabla^2 \mathbf{F}
\]

### 4.3 Integral Theorems

**Green's Theorem (2D):**
\[
\oint_C (P\, dx + Q\, dy) = \iint_R \left( \frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y} \right) dA
\]

**Stokes' Theorem (3D):**
\[
\oint_C \mathbf{F} \cdot d\mathbf{r} = \iint_S (\nabla \times \mathbf{F}) \cdot d\mathbf{S}
\]

**Divergence Theorem (Gauss):**
\[
\oiint_S \mathbf{F} \cdot d\mathbf{S} = \iiint_V (\nabla \cdot \mathbf{F})\, dV
\]

### 4.4 Physical Interpretations

| Operator | Physical Meaning |
|----------|------------------|
| div F | Net outward flux per unit volume (source density) |
| curl F | Local rotation/circulation density |
| Laplacian f | Deviation from local average (diffusion rate) |

---

## V. IMPLICIT & INVERSE FUNCTION THEOREMS

### 5.1 Implicit Function Theorem

For F(x, y) = 0 defining y implicitly as a function of x:
\[
\frac{dy}{dx} = -\frac{F_x}{F_y} \quad (\text{provided } F_y \neq 0)
\]

General case: If F: R^{n+m} -> R^m with det(dF/dy) != 0, then y = g(x) exists locally with:
\[
\frac{\partial g}{\partial x} = -\left(\frac{\partial F}{\partial y}\right)^{-1} \frac{\partial F}{\partial x}
\]

---

## VI. MULTIPLE INTEGRALS

### 6.1 Fubini's Theorem

For continuous f on R = [a,b] x [c,d]:
\[
\iint_R f\, dA = \int_a^b \int_c^d f(x,y)\, dy\, dx = \int_c^d \int_a^b f(x,y)\, dx\, dy
\]

### 6.2 Volume Elements

| System | Volume Element |
|--------|---------------|
| Cartesian | dV = dx dy dz |
| Cylindrical | dV = r dr d(theta) dz |
| Spherical | dV = rho^2 sin(phi) d(rho) d(phi) d(theta) |

### 6.3 Line and Surface Integrals

**Conservative Fields:** If F = nabla f, then integral_C F . dr = f(end) - f(start).

---

## VII. LAMBDA 11 WORKED EXAMPLES

### Example A: Critical Point Classification

**Problem:** Classify all critical points of f(x,y) = x^3 + y^3 - 3xy.

f_x = 3x^2 - 3y = 0 => y = x^2
f_y = 3y^2 - 3x = 0 => x = y^2

Substituting: x = x^4, so x(x^3 - 1) = 0. Critical points: (0,0) and (1,1).

H_f = [[6x, -3], [-3, 6y]]

At (0,0): D = 0 - 9 = -9 < 0. **SADDLE POINT.**
At (1,1): D = 36 - 9 = 27 > 0, f_{xx} = 6 > 0. **LOCAL MINIMUM.** f(1,1) = -1.

### Example B: Change of Variables with Jacobian

**Problem:** Evaluate integral over ellipse x^2/a^2 + y^2/b^2 <= 1 of (x^2 + y^2) dA.

Transform: x = ar cos(theta), y = br sin(theta). |J| = abr.

\[
I = ab \int_0^1 r^3 dr \int_0^{2\pi} (a^2\cos^2\theta + b^2\sin^2\theta) d\theta = \frac{\pi ab(a^2 + b^2)}{4}
\]

### Example C: Verify Divergence Theorem

**Problem:** F = (x^2, y^2, z^2) over unit cube [0,1]^3.

Volume integral: integral (2x + 2y + 2z) dV = 3.
Surface integral: Flux through six faces = 0+1+0+1+0+1 = 3. Confirmed.

---

## LAMBDA 13 --- MASTER LINEAR ALGEBRA KERNEL

---

## VIII. SPECTRAL KERNEL

### 8.1 Characteristic Polynomial

\[
p(\lambda) = \det(A - \lambda I)
\]

**Properties:** sum lambda_i = tr(A), prod lambda_i = det(A).

### 8.2 Eigenvalue Computation Procedure

```
INPUT: n x n matrix A

STEP 1: Compute det(A - lambda I) = 0
STEP 2: Find roots (eigenvalues)
STEP 3: Verify: sum eigenvalues = trace, product = determinant

OUTPUT: Eigenvalues with multiplicities
```

### 8.3 Eigenvector Computation

```
INPUT: Matrix A, eigenvalue lambda

STEP 1: Form (A - lambda I)v = 0
STEP 2: Row reduce
STEP 3: Express null space basis
STEP 4: Verify Av = lambda v

OUTPUT: Basis for eigenspace E_lambda
```

### 8.4 Algebraic vs. Geometric Multiplicity

1 <= geometric multiplicity <= algebraic multiplicity.
A is diagonalizable iff equality holds for all eigenvalues.

### 8.5 Cayley-Hamilton Theorem

Every square matrix satisfies its own characteristic polynomial: p(A) = 0.

---

## IX. DIAGONALIZATION

### 9.1 Diagonalization: A = PDP^{-1}

**Conditions:** n linearly independent eigenvectors exist (geo mult = alg mult for all eigenvalues).

**Power Formula:** A^k = PD^kP^{-1}.

### 9.2 Spectral Theorem (Symmetric Matrices)

Every real symmetric matrix: A = Q Lambda Q^T with Q orthogonal.
All eigenvalues real. Eigenvectors for distinct eigenvalues orthogonal.

### 9.3 Jordan Normal Form

For non-diagonalizable matrices: A = PJP^{-1} with Jordan blocks on diagonal.

---

## X. RANK-NULLITY

### 10.1 Theorem

rank(A) + nullity(A) = n.

### 10.2 Four Fundamental Subspaces

| Subspace | Dimension | Space |
|----------|-----------|-------|
| Column space C(A) | r | R^m |
| Row space C(A^T) | r | R^n |
| Null space N(A) | n - r | R^n |
| Left null space N(A^T) | m - r | R^m |

Orthogonality: C(A) perp N(A^T), C(A^T) perp N(A).

---

## XI. SINGULAR VALUE DECOMPOSITION

### 11.1 SVD: A = U Sigma V^T

- U: m x m orthogonal (left singular vectors)
- Sigma: m x n diagonal (singular values sigma_1 >= sigma_2 >= ... >= 0)
- V: n x n orthogonal (right singular vectors)
- sigma_i = sqrt(lambda_i(A^T A))

### 11.2 SVD Computation Procedure

```
INPUT: m x n matrix A

STEP 1: Compute A^T A
STEP 2: Find eigenvalues -> singular values sigma_i = sqrt(lambda_i)
STEP 3: Find V (eigenvectors of A^T A)
STEP 4: Find U: u_i = (1/sigma_i) A v_i
STEP 5: Form Sigma

OUTPUT: U, Sigma, V
```

### 11.3 Applications

- **Pseudoinverse:** A^+ = V Sigma^+ U^T
- **Low-rank approximation (Eckart-Young):** Best rank-k approx is A_k = sum_{i=1}^k sigma_i u_i v_i^T
- **PCA:** Principal components are columns of V

---

## XII. MATRIX DECOMPOSITIONS REFERENCE TABLE

| Decomposition | Form | Conditions | Purpose | Cost |
|--------------|------|------------|---------|------|
| LU | A = LU | Square | Solve Ax = b | O(n^3/3) |
| QR | A = QR | Any m x n | Least squares | O(2mn^2) |
| Cholesky | A = LL^T | SPD | Efficient SPD | O(n^3/6) |
| Eigendecomp | A = PDP^{-1} | Diagonalizable | Powers, exp | O(n^3) |
| Spectral | A = Q Lambda Q^T | Symmetric | Quadratic forms | O(n^3) |
| SVD | A = U Sigma V^T | Any m x n | Rank, pseudoinverse | O(mn^2) |
| Jordan | A = PJP^{-1} | Square | Non-diagonalizable | O(n^3) |

---

## XIII. INNER PRODUCTS & ORTHOGONALITY

### 13.1 Gram-Schmidt Process

Input: {v_1, ..., v_n} linearly independent.
Output: {u_1, ..., u_n} orthonormal.
\[
w_k = v_k - \sum_{j=1}^{k-1} (v_k \cdot u_j) u_j, \quad u_k = \frac{w_k}{\|w_k\|}
\]

### 13.2 Least Squares

Normal equations: A^T A x = A^T b.
Solution: x = (A^T A)^{-1} A^T b (full column rank).
Via QR: x = R^{-1} Q^T b.
Via SVD: x = A^+ b.

---

## XIV. DETERMINANT PROPERTIES

| Property | Formula |
|----------|---------|
| Multiplicative | det(AB) = det(A)det(B) |
| Transpose | det(A^T) = det(A) |
| Inverse | det(A^{-1}) = 1/det(A) |
| Scalar | det(cA) = c^n det(A) |
| Triangular | Product of diagonal |
| Volume | |det(A)| = volume of parallelepiped |

**Cramer's Rule:** x_i = det(A_i)/det(A) where A_i has column i replaced by b.

---

## XV. LAMBDA 13 WORKED EXAMPLES

### Example A: Full Diagonalization

A = [[4, 1], [2, 3]]. Char poly: (lambda-5)(lambda-2) = 0.
lambda_1 = 5: v_1 = (1,1)^T. lambda_2 = 2: v_2 = (1,-2)^T.
P = [[1,1],[1,-2]], D = diag(5,2). Verified: PDP^{-1} = A.

### Example B: SVD of 2x3 Matrix

A = [[1,0,1],[0,1,1]]. A^T A eigenvalues: 3, 1, 0.
sigma_1 = sqrt(3), sigma_2 = 1. rank(A) = 2.
||A||_2 = sqrt(3), ||A||_F = 2.

### Example C: Least Squares

A = [[1,1],[1,2],[1,3]], b = (1,2,2)^T.
A^T A = [[3,6],[6,14]], A^T b = (5,11)^T.
x = (2/3, 1/2)^T. Residual orthogonal to column space: confirmed.

---

## XVI. QUICK REFERENCE CARD

```
EIGENVALUE FLOW:
  det(A - lambda I) = 0 -> eigenvalues
  null(A - lambda I) -> eigenvectors
  geo = alg for all? -> diagonalizable (PDP^{-1})
  else -> Jordan form

CRITICAL POINT FLOW:
  nabla f = 0 -> critical points
  H_f eigenvalues: all+ = min, all- = max, mixed = saddle

KEY FORMULAS:
  D_v f = nabla f . v
  max D_v f = |nabla f|
  rank + nullity = n
  sigma_i = sqrt(lambda_i(A^T A))
  div thm: flux = integral of div
  Stokes: circulation = integral of curl
```

---

*Document generated by The Analyst (Lambda_grad, Lambda_hess, Lambda_spec, Lambda_svd).*
*Part of the Fifteenfold Lambda Engine Extension, Panepistimion Council.*
