--- yaml
title: lambda_cartographer_pde_optimization_reference
file_name: lambda_cartographer_pde_optimization_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_cartographer_pde_optimization_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Cartographer: PDE and Optimization Kernel Reference

**Lambda Kernels:** Lambda_pde, Lambda_char, Lambda_lag, Lambda_kkt
**Role:** Classify and solve partial differential equations, characterize optimization problems via Lagrangian methods, verify convexity and duality conditions.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** Fifteenfold Lambda Engine Extension (Lambdas 11-15)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## PART I: LAMBDA 12 - MASTER PDE KERNEL

---

## I. PDE CLASSIFICATION ENGINE

### 1.1 The Master Classification Procedure

```
INPUT: Second-order linear PDE in two variables
       a(x,y) u_xx + 2b(x,y) u_xy + c(x,y) u_yy + (lower order terms) = 0

STEP 1: COMPUTE DISCRIMINANT
    D(x,y) = b^2 - ac

STEP 2: CLASSIFY BY SIGN OF D
    D > 0  -> HYPERBOLIC (wave-like behavior)
    D = 0  -> PARABOLIC (diffusion-like behavior)
    D < 0  -> ELLIPTIC (equilibrium behavior)

STEP 3: DETERMINE CANONICAL FORM
    HYPERBOLIC: u_{xi eta} = (lower order)
    PARABOLIC:  u_{xi} = u_{eta eta}
    ELLIPTIC:   u_{xi xi} + u_{eta eta} = (lower order)

OUTPUT: Classification + canonical form
```

### 1.2 Classification Master Table

| Equation | a | b | c | D = b^2 - ac | Type |
|----------|---|---|---|--------------|------|
| u_tt = c^2 u_xx | c^2 | 0 | -1 | c^2 > 0 | Hyperbolic |
| u_t = k u_xx | 0 | 0 | k | 0 | Parabolic |
| u_xx + u_yy = 0 | 1 | 0 | 1 | -1 < 0 | Elliptic |
| u_xx + u_yy = f | 1 | 0 | 1 | -1 < 0 | Elliptic |
| u_xx - u_yy = 0 | 1 | 0 | -1 | 1 > 0 | Hyperbolic |

### 1.3 Characteristic Equations

For a u_xx + 2b u_xy + c u_yy = 0, characteristics satisfy:
\[
\frac{dy}{dx} = \frac{b \pm \sqrt{b^2 - ac}}{a}
\]

### 1.4 Physical Properties by Type

| Type | Propagation Speed | Smoothing | Maximum Principle |
|------|-------------------|-----------|-------------------|
| Hyperbolic | Finite | None | No |
| Parabolic | Infinite | Yes | Yes (weak) |
| Elliptic | N/A (equilibrium) | N/A | Yes (strong) |

---

## II. SEPARATION OF VARIABLES

### 2.1 The Master Separation Procedure

```
INPUT: Linear PDE with boundary conditions on separable domain

STEP 1: ASSUME PRODUCT FORM
    u(x,t) = X(x) T(t)

STEP 2: SUBSTITUTE AND DIVIDE
    Isolate variables: (function of x) = (function of t) = -lambda

STEP 3: SOLVE STURM-LIOUVILLE PROBLEM
    X'' + lambda X = 0 with boundary conditions
    -> Eigenvalues lambda_n and eigenfunctions X_n(x)

STEP 4: SOLVE TEMPORAL ODE
    For each lambda_n, solve for T_n(t)

STEP 5: FORM GENERAL SOLUTION
    u(x,t) = sum c_n X_n(x) T_n(t)

STEP 6: APPLY INITIAL CONDITIONS
    Use orthogonality to find c_n

OUTPUT: Complete eigenfunction expansion solution
```

### 2.2 Standard Eigenvalue Solutions

| Domain | BCs | Eigenvalues | Eigenfunctions |
|--------|-----|-------------|----------------|
| [0, L] | Dirichlet | (n pi / L)^2 | sin(n pi x / L) |
| [0, L] | Neumann | (n pi / L)^2 | cos(n pi x / L) |
| [0, L] | Mixed | ((2n-1) pi / 2L)^2 | sin((2n-1) pi x / 2L) |

### 2.3 When Separation Fails

Requires: separable domain, linear PDE, homogeneous BCs, constant (or special) coefficients.
Remedy for inhomogeneous BCs: subtract steady-state solution.

---

## III. THE BIG THREE FUNDAMENTAL SOLUTIONS

### 3.1 Heat Equation: u_t = k u_xx

**Fundamental solution (heat kernel):**
\[
\Phi(x,t) = \frac{1}{\sqrt{4\pi k t}} \exp\left(-\frac{x^2}{4kt}\right), \quad t > 0
\]

**IVP solution on R:**
\[
u(x,t) = \frac{1}{\sqrt{4\pi k t}} \int_{-\infty}^{\infty} e^{-(x-y)^2/(4kt)} f(y) \, dy
\]

**Key properties:**
1. Infinite propagation speed
2. Smoothing (discontinuous IC becomes smooth for t > 0)
3. Maximum principle: max u = max of boundary/initial data
4. Energy decay: integral u^2 dx is non-increasing

### 3.2 Wave Equation: u_tt = c^2 u_xx

**d'Alembert's formula:**
\[
u(x,t) = \frac{1}{2}[f(x-ct) + f(x+ct)] + \frac{1}{2c} \int_{x-ct}^{x+ct} g(s) \, ds
\]

**Key properties:**
1. Finite propagation speed c
2. Domain of dependence: [x-ct, x+ct]
3. No smoothing: discontinuities propagate along characteristics
4. Energy conservation: E = (1/2) integral [u_t^2 + c^2 u_x^2] dx = const

### 3.3 Laplace Equation: Delta u = 0

**Mean value property:**
\[
u(x_0) = \frac{1}{|\partial B_r|} \oint_{\partial B_r} u \, ds
\]

**Strong maximum principle:** Non-constant harmonic functions attain extrema only on boundary.

**Poisson's formula for disk (r < R):**
\[
u(r, \theta) = \frac{1}{2\pi} \int_0^{2\pi} \frac{R^2 - r^2}{R^2 - 2Rr\cos(\theta - \phi) + r^2} f(\phi) \, d\phi
\]

**Fundamental solutions:**
- 2D: Phi = -(1/2pi) ln r
- 3D: Phi = 1/(4pi r)

---

## IV. BOUNDARY AND INITIAL CONDITIONS

### 4.1 Boundary Condition Types

| Type | Condition | Physical Meaning |
|------|-----------|------------------|
| Dirichlet | u = f | Fixed temperature/displacement |
| Neumann | du/dn = g | Fixed flux/force |
| Robin | au + b du/dn = f | Convective transfer |

### 4.2 Well-Posedness (Hadamard)

1. Existence
2. Uniqueness
3. Continuous dependence on data

### 4.3 Green's Function Method

G satisfies Delta G = delta(x - x') with G = 0 on boundary.
Solution to Delta u = f: u = integral G f dA.

---

## V. TRANSFORM METHODS

### 5.1 Fourier Transform

Converts spatial derivatives to multiplication: u_hat_xx = -k^2 u_hat.
Heat equation: u_hat(k,t) = f_hat(k) exp(-k^2 kappa t).

### 5.2 Laplace Transform

Converts time derivatives using ICs: L[u_t] = sL[u] - u(0).
Reduces PDE to ODE in spatial variable.

---

## VI. NONLINEAR PDEs (BRIEF)

### 6.1 Method of Characteristics (First-Order)

For a u_x + b u_y = c: characteristic equations dx/a = dy/b = du/c.

### 6.2 Burgers Equation: u_t + u u_x = 0

Shock formation from crossing characteristics.
Rankine-Hugoniot: shock speed s = (u_L + u_R)/2.

### 6.3 Viscous Burgers: u_t + u u_x = nu u_xx

Cole-Hopf transform reduces to heat equation.

---

## VII. PDE WORKED EXAMPLES

### Example A: Classify and Reduce

x^2 u_xx - 2xy u_xy + y^2 u_yy = 0.
D = x^2y^2 - x^2y^2 = 0. **PARABOLIC.**
Characteristics: dy/dx = -y/x, giving xy = const.
General solution: u = F(xy) + x G(xy).

### Example B: Heat Equation by Separation

u_t = k u_xx on [0,L], u(0,t) = u(L,t) = 0, u(x,0) = sin(pi x/L).
lambda_n = (n pi/L)^2, X_n = sin(n pi x/L), T_n = exp(-k lambda_n t).
IC matches n=1 exactly: **u(x,t) = sin(pi x/L) exp(-k pi^2 t/L^2).**

### Example C: Wave by d'Alembert

u_tt = c^2 u_xx, u(x,0) = exp(-x^2), u_t(x,0) = 0.
**u(x,t) = (1/2)[exp(-(x-ct)^2) + exp(-(x+ct)^2)].**
Gaussian splits into two pulses traveling at speed c.

---

## PART II: LAMBDA 14 - MASTER OPTIMIZATION KERNEL

---

## VIII. UNCONSTRAINED OPTIMIZATION

### 8.1 Optimality Conditions

**FONC:** nabla f(x*) = 0 (necessary).
**SONC:** H_f(x*) >= 0 (positive semidefinite, necessary for min).
**SOSC:** nabla f = 0 and H_f > 0 (positive definite) => strict local min.

### 8.2 Classification Table

| H condition | Classification |
|-------------|----------------|
| All eigenvalues > 0 | Strict local min |
| All eigenvalues < 0 | Strict local max |
| Mixed signs | Saddle point |
| Zero eigenvalue present | Inconclusive |

### 8.3 Algorithms (Sketch)

**Gradient descent:** x_{k+1} = x_k - alpha nabla f(x_k). Linear convergence.
**Newton's method:** x_{k+1} = x_k - H^{-1} nabla f. Quadratic convergence near min.

---

## IX. LAGRANGE MULTIPLIERS

### 9.1 Procedure

```
INPUT: Minimize f(x) subject to g_i(x) = 0, i = 1, ..., m

STEP 1: FORM LAGRANGIAN
    L(x, lambda) = f(x) + sum lambda_i g_i(x)

STEP 2: STATIONARITY
    nabla_x L = nabla f + sum lambda_i nabla g_i = 0  (n equations)
    g_i(x) = 0 for all i                               (m equations)

STEP 3: SOLVE n + m equations in n + m unknowns

STEP 4: CLASSIFY via bordered Hessian or second-order conditions

OUTPUT: Constrained optima
```

### 9.2 Geometric Interpretation

At optimum: nabla f is a linear combination of nabla g_i (gradients parallel to constraint normals).

**Sensitivity:** df*/d(epsilon) = -lambda when constraint changes from g = 0 to g = epsilon.

### 9.3 LICQ

Lagrange conditions require linear independence of active constraint gradients.

---

## X. CONVEXITY

### 10.1 Characterizations

| Characterization | Condition |
|------------------|-----------|
| Definition | f(theta x + (1-theta)y) <= theta f(x) + (1-theta) f(y) |
| First-order | f(y) >= f(x) + nabla f(x)^T (y - x) |
| Second-order | H_f >= 0 (PSD) everywhere |

### 10.2 Jensen's Inequality

For convex f: f(E[X]) <= E[f(X)].

### 10.3 Fundamental Theorem

For convex f on convex set:
- Every local min is global min
- Set of minimizers is convex
- Strict convexity => unique global min

---

## XI. KKT CONDITIONS

### 11.1 The KKT System

```
INPUT: Minimize f(x) subject to g_i(x) <= 0, h_j(x) = 0

1. STATIONARITY
   nabla f + sum mu_i nabla g_i + sum lambda_j nabla h_j = 0

2. PRIMAL FEASIBILITY
   g_i(x) <= 0,  h_j(x) = 0

3. DUAL FEASIBILITY
   mu_i >= 0

4. COMPLEMENTARY SLACKNESS
   mu_i g_i(x) = 0

OUTPUT: KKT points (x*, mu*, lambda*)
```

### 11.2 Complementary Slackness Interpretation

- g_i(x*) < 0 (slack) => mu_i = 0
- mu_i > 0 => g_i(x*) = 0 (active)

### 11.3 KKT Sufficiency Under Convexity

For convex f, convex g_i, affine h_j with Slater's condition: KKT necessary AND sufficient.

---

## XII. DUALITY

### 12.1 Lagrangian and Dual Function

L(x, mu, lambda) = f(x) + sum mu_i g_i(x) + sum lambda_j h_j(x)
g(mu, lambda) = inf_x L(x, mu, lambda)

### 12.2 Weak and Strong Duality

**Weak:** d* <= p* (always).
**Strong:** d* = p* (convex + Slater's condition, or LP).

---

## XIII. LINEAR PROGRAMMING (BRIEF)

Primal: min c^T x s.t. Ax = b, x >= 0.
Dual: max b^T y s.t. A^T y <= c.
Strong duality always holds for LP (if feasible).

---

## XIV. CALCULUS OF VARIATIONS (BRIEF)

### 14.1 Euler-Lagrange Equation

Minimize J[y] = integral F(x, y, y') dx => dF/dy - d/dx(dF/dy') = 0.

### 14.2 Brachistochrone

Fastest descent under gravity: solution is cycloid.
x = r(theta - sin theta), y = r(1 - cos theta).

---

## XV. OPTIMIZATION WORKED EXAMPLES

### Example A: Lagrange with Two Constraints

Extrema of f = x + y + z subject to x^2 + y^2 = 2, x + z = 1.
From KKT: lambda_2 = -1, x = 0, y = +/- sqrt(2), z = 1.
Max: f = 1 + sqrt(2) at (0, sqrt(2), 1).
Min: f = 1 - sqrt(2) at (0, -sqrt(2), 1).

### Example B: KKT for Inequality Constraint

Min f = x^2 + y^2 subject to x + y <= 1.
Case mu = 0: x = y = 0 is feasible. f = 0.
Case mu > 0: leads to mu = -1 < 0, infeasible.
**Minimum: f = 0 at (0, 0).**

### Example C: Convexity Verification

f(x,y) = x^2 + xy + y^2 + x - y.
H = [[2, 1], [1, 2]], eigenvalues 3 and 1. H > 0 => strictly convex.
nabla f = 0 => x = -1, y = 1. **Global minimum: f(-1, 1) = -1.**

---

## XVI. QUICK REFERENCE CARD

```
PDE CLASSIFICATION:
  D = b^2 - ac
  D > 0: hyperbolic, D = 0: parabolic, D < 0: elliptic

PDE SOLUTION METHODS:
  Heat on [0,L] -> Separation of variables
  Heat on R -> Fourier transform / convolution with Gaussian
  Wave on R -> d'Alembert
  Laplace on disk -> Poisson formula

OPTIMIZATION:
  Unconstrained: nabla f = 0, check H eigenvalues
  Equality constrained: nabla f = sum lambda nabla g
  Inequality constrained: KKT system
  Convex problem: KKT necessary AND sufficient (with Slater)

KEY FORMULAS:
  Heat kernel: (1/sqrt(4 pi k t)) exp(-x^2/(4kt))
  d'Alembert: u = (1/2)[f(x-ct)+f(x+ct)] + (1/2c) integral g ds
  KKT: stationarity + primal + dual + complementary slackness
  Weak duality: d* <= p*
  Strong duality: d* = p* (convex + Slater)
```

---

*Document generated by The Cartographer (Lambda_pde, Lambda_char, Lambda_lag, Lambda_kkt).*
*Part of the Fifteenfold Lambda Engine Extension, Panepistimion Council.*
