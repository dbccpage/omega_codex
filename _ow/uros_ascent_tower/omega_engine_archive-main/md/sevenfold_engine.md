--- yaml
title: sevenfold_engine
file_name: sevenfold_engine.md
file_location: ~/anomalon/anomalon_kernel/.codex/tiers/t01_series/sevenfold_engine.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Tier 1: Sevenfold Engine — Lambdas 1–7

**Lambda Kernels:** Lambda_power (1), Lambda_integral (2), Lambda_cmp (3), Lambda_alt (4), Lambda_diff (5), Lambda_asymp (6), Lambda_closed (7).

**Role:** Radius of convergence, integral test, comparison hierarchy, alternating series, term-by-term differentiation and integration, asymptotics, closed-form recognition.

**Status:** CANONICAL. Single folded reference from Analyst, Cartographer, and Inspector reports (Sprint 132).

**Version:** 1.0

---

## Part A — Analyst: Power Series, Integral Test, Comparison

### 1. Radius of Convergence (R)

**Theorem (Cauchy–Hadamard).** For any power series sum c_n x^n:

R = 1 / limsup_{n -> infty} |c_n|^{1/n}

Conventions: limsup = 0 => R = infty; limsup = infty => R = 0.

**Theorem (Ratio).** If lim |c_n/c_{n+1}| exists (including infty), then R = lim |c_n/c_{n+1}|.

| Method | Applicability | Advantages | Disadvantages |
|--------|---------------|------------|---------------|
| Cauchy–Hadamard | Always valid | Handles oscillating coefficients | Hard to compute limsup |
| Ratio | When limit exists | Easier for factorial/exponential | Fails when limit DNE |

### 2. Endpoint Classification

For R in (0, infty): substitute x = R and x = -R; apply tests; classify interval.

**Worked examples:** sum x^n/n → R=1, interval [-1, 1), sum = -ln(1-x). sum x^n/n^2 → [-1, 1]. sum x^n/n! → R = infty. sum n! x^n → R = 0.

### 3. Uniform Convergence

Weierstrass M-test: if |f_n(x)| <= M_n on S and sum M_n < infty, then sum f_n converges uniformly on S. Power series: uniform on [-r, r] for every r < R. Abel: if sum c_n converges then lim_{x->1^-} sum c_n x^n = sum c_n.

### 4. Integral Test

Let f: [1, infty) -> R with f(n) = a_n, f > 0, continuous, eventually decreasing. Then sum a_n converges iff integral_1^infty f(x) dx < infty. Partial sum bounds: integral_{N+1}^infty f <= S - S_N <= integral_N^infty f.

### 5. Comparison Hierarchy

Growth (slowest to fastest): 1/(n ln n (ln ln n)^p) << 1/(n(ln n)^p) << 1/n^p << r^n/n^k << r^n << n^k/n! << n!/n^n. Direct and limit comparison theorems apply.

---

## Part B — Cartographer: Derivatives, Asymptotics, Interchange

### 1. Term-by-Term Differentiation (Lambda_diff)

If f(x) = sum c_n x^n has radius R > 0 then f'(x) = sum n c_n x^{n-1} for |x| < R; differentiated series has the same R. Endpoint warning: differentiation can destroy endpoint convergence; integration can create it.

### 2. Parameter Region Mapping

p-series sum 1/n^theta: theta > 1 converges. Exponential sum theta^n/n!: converges for all theta. Power-geometric sum n^theta x^n: R = 1; behavior at x = ±1 by p-series. Dirichlet sum 1/n^{sigma+it}: sigma > 1 absolute; 0 < sigma <= 1 conditional for zeta.

### 3. Asymptotic Dominance (Lambda_asymp)

Hierarchy: 1 << ln ln n << ln n << (ln n)^k << n^epsilon << n^p << a^n << n! << n^n. Stirling: n! ~ sqrt(2 pi n)(n/e)^n. Tail estimates for p-series, exponential, alternating remainder, harmonic partial sums.

### 4. Limit-Sum Interchange

Uniform convergence implies continuity and integral/limit interchange. Dominated and monotone convergence (discrete). Tannery. Fubini for double series.

---

## Part C — Inspector: Classification, Alternating, Closed Form

### 1. Master Decision Procedure

Step 1: Absolute convergence (ratio, root, comparison, integral, borderline tests). Step 2: If not absolute, conditional (Leibniz, Dirichlet, Abel). Output: ABSOLUTELY CONVERGENT | CONDITIONALLY CONVERGENT | DIVERGENT.

### 2. Alternating Series (Lambda_alt)

Leibniz: b_n > 0, decreasing, lim b_n = 0 => sum (-1)^{n+1} b_n converges. Error |S - S_N| <= b_{N+1}. Riemann rearrangement: conditionally convergent series can be rearranged to any limit. Dirichlet and Abel tests. Euler transform for acceleration.

### 3. Closed-Form Recognition (Lambda_closed)

Master table: geometric, logarithmic, exponential, binomial, trig, polylog, Catalan, Fibonacci, Bernoulli, etc. Recognition algorithm: zero pattern, ratio r_n, recurrence, match table, derivative/integral relations. Linear recurrence => rational GF. EGF vs OGF. Hadamard product. Coefficient extraction and Lagrange inversion.

### 4. Borderline Tests (Ratio/Root = 1)

Raabe, Bertrand, Gauss, Cauchy condensation, Kummer. Hierarchy: ratio < Raabe < Bertrand.

### 5. Tail Behavior and Rates

Supergeometric, geometric, algebraic, logarithmic. Acceleration: Euler transform, Richardson, Pade, Aitken.

---

*Folded from reports/analyst.md, reports/cartographer.md, reports/inspector.md. Tier 1 Series Analysis (Sevenfold Engine).*
