--- yaml
title: analyst
file_name: analyst.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/reports/analyst.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Analyst: Power Series, Integral Test, and Comparison Reference

**Lambda Kernels:** Lambda_power, Lambda_integral, Lambda_cmp
**Role:** Radius of convergence, endpoint classification, uniform convergence, integral test decision procedures, comparison hierarchy.
**Version:** 1.0
**Agent:** Panepistimion (The University)

---

## 1. Radius of Convergence (R)

### 1.1 Cauchy-Hadamard Formula

**Theorem.** For any power series sum c_n x^n:

R = 1 / limsup_{n -> infty} |c_n|^{1/n}

Conventions: limsup = 0 => R = infty; limsup = infty => R = 0.

**Justification.** Root test: sum a_n converges absolutely if limsup |a_n|^{1/n} < 1. For a_n = c_n x^n: |a_n|^{1/n} = |c_n|^{1/n} |x|. Convergence when |x| * limsup |c_n|^{1/n} < 1, i.e., |x| < R.

### 1.2 Ratio Formula

**Theorem.** If lim |c_n/c_{n+1}| exists (including infty), then R = lim |c_n/c_{n+1}|.

### 1.3 When to Use Each

| Method | Applicability | Advantages | Disadvantages |
|--------|---------------|------------|---------------|
| Cauchy-Hadamard | Always valid | Handles oscillating coefficients | Hard to compute limsup |
| Ratio | When limit exists | Easier for factorial/exponential | Fails when limit DNE |

### 1.4 Edge Cases

**R = 0:** sum n! x^n. R = lim 1/(n+1) = 0.
**R = infty:** sum x^n/n!. R = lim (n+1) = infty.
**Oscillating:** c_n = 2^n (even), 3^n (odd). limsup |c_n|^{1/n} = 3, so R = 1/3.

---

## 2. Endpoint Classification Table

### 2.1 Systematic Method

For R in (0, infty):
1. Substitute x = R: test sum c_n R^n
2. Substitute x = -R: test sum (-1)^n c_n R^n
3. Apply tests: divergence -> known series -> alternating -> absolute -> conditional
4. Classify and construct interval

### 2.2 Worked Examples

**sum x^n/n:** R = 1. At x=1: sum 1/n diverges (harmonic). At x=-1: sum (-1)^n/n converges conditionally (Leibniz). Interval: [-1, 1). Sum = -ln(1-x).

**sum x^n/n^2:** R = 1. At x=+/-1: sum 1/n^2 converges absolutely (p=2>1). Interval: [-1, 1]. Sum = Li_2(x).

**sum x^n/n!:** R = infty. No finite endpoints. Interval: (-infty, infty). Sum = e^x.

**sum n! x^n:** R = 0. Only x=0. Sum = 1 at x=0.

---

## 3. Uniform Convergence

### 3.1 Weierstrass M-Test

If |f_n(x)| <= M_n on S and sum M_n < infty, then sum f_n converges uniformly on S.

### 3.2 Power Series Application

sum c_n x^n converges uniformly on [-r, r] for every 0 < r < R.
Proof: M_n = |c_n| r^n, and sum |c_n| r^n < infty since r < R.

### 3.3 Full Interval [-R, R]

Uniform on [-R, R] iff sum |c_n| R^n < infty (absolute convergence at both endpoints).

| Series | Uniform on [-R,R]? | Reason |
|--------|-------------------|--------|
| sum x^n/n^2 | Yes | Both endpoints abs. convergent |
| sum x^n/n | No | x=1 diverges |
| sum x^n | No | Both endpoints diverge |

### 3.4 Abel's Theorem

If sum c_n converges and f(x) = sum c_n x^n for |x| < 1, then lim_{x->1^-} f(x) = sum c_n.

---

## 4. Integral Test Decision Tree

### 4.1 Formal Statement

Let f: [1, infty) -> R with f(n) = a_n, f > 0, f continuous, f eventually decreasing. Then:
sum a_n converges iff integral_1^infty f(x) dx < infty.

### 4.2 Partial Sum Bounds

integral_{N+1}^infty f(x) dx <= S - S_N <= integral_N^infty f(x) dx

### 4.3 Standard Applications

| Series | f(x) | Integral | Convergence |
|--------|-------|----------|-------------|
| sum 1/n^p | x^{-p} | 1/(p-1) if p>1 | p > 1 |
| sum 1/(n ln n) | 1/(x ln x) | infty | No |
| sum 1/(n(ln n)^p) | 1/(x(ln x)^p) | finite iff p>1 | p > 1 |
| sum 1/(n ln n (ln ln n)^p) | sub u=ln ln x | finite iff p>1 | p > 1 |
| sum (ln n)/n^2 | (ln x)/x^2 | IBP: finite | Yes |

---

## 5. Comparison Hierarchy

### 5.1 Growth Rate Ordering (slowest decay to fastest)

1/(n(ln n)(ln ln n)^p) << 1/(n(ln n)^p) << 1/n^p << r^n/n^k << r^n << n^k/n! << n!/n^n

### 5.2 Convergence Thresholds

| Class | Form | Converges When |
|-------|------|---------------|
| Triple-log | sum 1/(n ln n (ln ln n)^p) | p > 1 |
| Double-log | sum 1/(n(ln n)^p) | p > 1 |
| p-series | sum 1/n^p | p > 1 |
| Geometric-poly | sum n^k/r^n | r > 1 (any k) |
| Geometric | sum r^n | |r| < 1 |
| Factorial ratio | sum n!/n^n | Always |

### 5.3 Comparison Theorems

**Direct:** 0 <= a_n <= b_n, sum b_n conv. => sum a_n conv.
**Limit:** lim a_n/b_n = L in (0,infty) => same behavior.
**Asymptotic:** a_n ~ b_n => same behavior.

### 5.4 Strategic Selection

| Pattern | Comparator |
|---------|-----------|
| P(n)/Q(n) rational | 1/n^{deg Q - deg P} |
| r^n/P(n) | r^n |
| sin(1/n) | 1/n |
| 1-cos(1/n) | 1/(2n^2) |

---

## 6. Worked Examples

### 6a: sum 1/n^p (complete classification)

p <= 0: a_n doesn't -> 0, diverges.
0 < p <= 1: integral = infty, diverges.
p > 1: integral = 1/(p-1), converges.
Values: zeta(2)=pi^2/6, zeta(3)~1.2021, zeta(4)=pi^4/90.
Tail: S - S_N ~ N^{1-p}/(p-1).

### 6b: sum x^n/n (full pipeline)

R=1, interval [-1,1), sum = -ln(1-x). Uniform on [-r,r] for r<1, not on [-1,1). Abel: f(-1) = -ln 2.

### 6c: sum n^2/3^n

Ratio L = 1/3 < 1, converges. Closed form: x(1+x)/(1-x)^3 at x=1/3 gives sum = 3/2.

### 6d: sum 1/(n ln n (ln ln n)^2)

Integral test with u = ln ln x gives integral = 1 < infty. Converges. Threshold p = 1.

---

## Appendix: Root Test and Ratio Test Proofs

**Root Test.** rho = limsup |a_n|^{1/n}. If rho < 1: choose r with rho < r < 1. Eventually |a_n| < r^n. Compare with geometric sum r^n. If rho > 1: |a_n| > 1 infinitely often, so a_n doesn't -> 0.

**Ratio Test.** rho = lim |a_{n+1}/a_n|. If rho < 1: choose r with rho < r < 1. Eventually |a_{N+k}| < r^k |a_N|. Geometric tail.

**Root stronger than ratio:** If ratio limit exists, limsup |a_n|^{1/n} equals it. But root test applies even when ratio limit DNE.

---

*Report by the Analyst (Panepistimion). Lambda_power, Lambda_integral, Lambda_cmp.*
