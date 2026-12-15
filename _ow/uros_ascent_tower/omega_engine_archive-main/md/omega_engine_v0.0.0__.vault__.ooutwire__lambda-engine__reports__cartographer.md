--- yaml
title: cartographer
file_name: cartographer.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/reports/cartographer.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Cartographer: Derivatives, Asymptotics, and Interchange Reference

**Lambda Kernels:** Lambda_diff, Lambda_asymp, Lambda_integral (supporting)
**Role:** Term-by-term differentiation/integration, parameter region mapping, asymptotic dominance hierarchy, tail estimates, limit-sum interchange conditions.
**Version:** 1.0
**Agent:** Anomalon Research Engine (ARE)

---

## 1. Term-by-Term Differentiation (Lambda_diff)

### 1.1 Master Theorem

If f(x) = sum c_n x^n has radius R > 0, then:
- f'(x) = sum n c_n x^{n-1} for |x| < R
- Differentiated series has the SAME radius R
- f is infinitely differentiable on (-R, R)
- f^{(k)}(x) = sum_{n>=k} (n!/(n-k)!) c_n x^{n-k}

**Proof sketch.** Radius preservation: limsup |n c_n|^{1/n} = limsup n^{1/n} |c_n|^{1/n} = limsup |c_n|^{1/n} since lim n^{1/n} = 1. Uniform convergence on compact subsets justifies interchange.

### 1.2 Endpoint Warning

**Differentiation can DESTROY endpoint convergence.**

Example: sum x^n/n converges at x=-1 (alternating harmonic).
Derivative: sum x^{n-1} = 1/(1-x) diverges at x=-1 (oscillates).

Example: sum x^n/n^2 converges at both endpoints.
First derivative sum x^{n-1}/n converges at x=-1, diverges at x=1.
Second derivative sum x^{n-2} diverges at both endpoints.

### 1.3 Coefficient Extraction

c_n = f^{(n)}(0) / n! (Taylor's formula)

---

## 2. Term-by-Term Integration

### 2.1 Master Theorem

integral_0^x f(t) dt = sum c_n x^{n+1}/(n+1), same radius R.

### 2.2 Endpoint Improvement

**Integration can CREATE endpoint convergence.**

| Original | Integral | Endpoint Change |
|----------|----------|----------------|
| sum x^n = 1/(1-x) | sum x^{n+1}/(n+1) = -ln(1-x) | Gains x=-1 |
| -ln(1-x) = sum x^n/n | sum x^{n+1}/(n(n+1)) | Gains x=1 |
| 1/(1+x^2) = sum (-1)^n x^{2n} | arctan(x) = sum (-1)^n x^{2n+1}/(2n+1) | Gains x=+/-1 |

---

## 3. Parameter Region Mapping

### 3.1 p-Series: sum 1/n^theta

theta > 1: converges. theta <= 1: diverges.
Boundary: zeta(theta) ~ 1/(theta-1) + gamma as theta -> 1^+.

### 3.2 Exponential: sum theta^n/n!

Converges for ALL theta (ratio test: |theta|/(n+1) -> 0). Sum = e^theta.

### 3.3 Power-Geometric: sum n^theta x^n

R = 1 for all theta. Interior |x|<1: converges for all theta.

| x = 1 | x = -1 |
|--------|--------|
| Converges iff theta < -1 (p-series) | Converges iff theta < 0 |
| | Conditionally for -1 <= theta < 0 |

Closed form: Li_{-theta}(x) (polylogarithm).

### 3.4 Dirichlet: sum 1/n^{sigma+it}

sigma > 1: absolute convergence.
0 < sigma <= 1: conditional convergence (for ζ).
sigma <= 0: diverges (for ζ).

---

## 4. Asymptotic Dominance Atlas (Lambda_asymp)

### 4.1 Master Hierarchy

1 << ln ln n << ln n << (ln n)^k << n^epsilon << n^p << n^p(ln n)^k << a^n << n! << n^n

where f << g means lim f/g = 0, for all epsilon > 0, k > 0, p > 0, a > 1.

### 4.2 Proofs of Each Link

1 << ln ln n: trivial.
ln ln n << ln n: substitute u = ln n, lim (ln u)/u = 0.
ln n << (ln n)^k: lim 1/(ln n)^{k-1} = 0.
(ln n)^k << n^epsilon: L'Hopital k times -> lim (k!/epsilon^k)/x^epsilon = 0.
n^epsilon << n^p (epsilon < p): lim n^{epsilon-p} = 0.
n^p << n^p(ln n)^k: lim 1/(ln n)^k = 0.
n^p(ln n)^k << a^n: exponential dominates polynomial-log.
a^n << n!: Stirling. a^n/n! ~ (1/sqrt(2pi n))(ae/n)^n -> 0.
n! << n^n: n!/n^n = prod(k/n) <= (1/n)^{n-1} -> 0.

### 4.3 Stirling's Approximation

n! = sqrt(2 pi n) (n/e)^n * exp(theta_n/(12n)), 0 < theta_n < 1.

Log form: ln(n!) = n ln n - n + (1/2)ln(2 pi n) + O(1/n).
Central binomial: C(2n,n) ~ 4^n / sqrt(pi n).

---

## 5. Tail Estimates

### 5.1 p-Series Tail (p > 1)

sum_{k=N+1}^infty 1/k^p = N^{1-p}/(p-1) + O(N^{-p})

Special: sum_{N+1}^infty 1/k^2 ~ 1/N. sum_{N+1}^infty 1/k^3 ~ 1/(2N^2).

### 5.2 Exponential Tail

sum_{k=N+1}^infty x^k/k! < x^{N+1}/(N+1)! * (N+2)/(N+2-x) for N+2 > x.

### 5.3 Alternating Remainder

|sum_{k=N+1}^infty (-1)^k a_k| <= a_{N+1} (Leibniz bound).

### 5.4 Harmonic Partial Sums

H_N = ln N + gamma + 1/(2N) - 1/(12N^2) + 1/(120N^4) - ...

gamma = 0.5772156649... (Euler-Mascheroni).
Tail: sum_{k=N+1}^M 1/k = ln(M/N) + O(1/N).

---

## 6. Limit-Sum Interchange Conditions

### 6.1 Uniform Convergence

If sum f_n converges uniformly on X:
- Continuity preserved
- integral sum = sum integral
- lim sum = sum lim

### 6.2 Dominated Convergence (Discrete)

If lim_{n} a_{n,k} = a_k for each k, and |a_{n,k}| <= b_k with sum b_k < infty, then:
lim_n sum_k a_{n,k} = sum_k a_k.

### 6.3 Monotone Convergence (Discrete)

If a_{n,k} >= 0 and a_{n,k} increasing in n for each k, then:
lim_n sum_k a_{n,k} = sum_k lim_n a_{n,k} (possibly infty).

### 6.4 Tannery's Theorem

If lim_{n} a_{n,k} = a_k, |a_{n,k}| <= M_k, sum M_k < infty, and K(n) -> infty:
lim_n sum_{k=0}^{K(n)} a_{n,k} = sum_{k=0}^infty a_k.

Classic application: lim (1+1/n)^n = e. Set a_{n,k} = C(n,k)/n^k -> 1/k!, |a_{n,k}| <= 1/k!.

### 6.5 Fubini for Double Series

If sum_{m,n} |a_{m,n}| < infty, then sum_m sum_n = sum_n sum_m.

---

## 7. Worked Examples

### 7.1 f(x) = -ln(1-x) = sum x^n/n

R = 1. Domain [-1, 1).
Differentiate: f'(x) = 1/(1-x) = sum x^{n-1}. Loses x=-1.
Integrate: (1-x)ln(1-x)+x = sum x^{n+1}/(n(n+1)). Gains x=1.
Partial sums: S_N(x) -> -ln(1-x) exponentially for |x|<1. At x=-1: error O(1/N).

### 7.2 Parameter Map for sum n^theta x^n

Interior |x|<1: converges for all theta.
At x=1, theta=-p: sum n^{-p} = zeta(p) for p>1.
At x=-1, theta=-p: sum (-1)^n n^{-p} = -(1-2^{1-p}) zeta(p) for p>0.

### 7.3 Harmonic Asymptotics

H_N = ln N + gamma + O(1/N).
Proof: gamma_N = H_N - ln N is decreasing (since ln(1+1/N) > 1/(N+1)) and positive (since 1/k > ln(1+1/k) for each k). Monotone convergence gives gamma = lim gamma_N.

### 7.4 Exponential Tail

e^x - sum_{k=0}^N x^k/k! = sum_{k=N+1}^infty x^k/k!.
Upper bound: x^{N+1}/(N+1)! * (N+2)/(N+2-x).
Lagrange: R_N(x) = e^xi x^{N+1}/(N+1)! for some xi in (0,x).
At x=1, N=10: error ~ 2.5e-8.

---

## Cartographer's Axioms

C1 (Radius Invariance): d/dx and integral preserve R.
C2 (Endpoint Fragility): d/dx may lose; integral may gain.
C3 (Uniform Convergence is Key): Interchange requires uniform convergence.
C4 (Dominance Hierarchy): 1 << ln n << n^epsilon << n^p << a^n << n! << n^n.
C5 (Tail Estimation): Integral test gives leading tail asymptotic.

---

*Report by the Cartographer (ARE). Lambda_diff, Lambda_asymp, Lambda_integral.*
