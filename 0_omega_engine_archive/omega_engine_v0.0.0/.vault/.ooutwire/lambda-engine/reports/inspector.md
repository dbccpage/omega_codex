--- yaml
title: inspector
file_name: inspector.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/reports/inspector.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Inspector: Series Classification Reference

**Lambda Kernels:** Lambda_alt, Lambda_cmp, Lambda_closed, Lambda_asymp
**Role:** Classify series into absolute/conditional/divergent regimes, identify closed forms and generating functions, characterize tail behavior.
**Version:** 1.0
**Status:** CANONICAL

---

## I. ABSOLUTE / CONDITIONAL / DIVERGENT CLASSIFICATION ENGINE

### The Master Decision Procedure

```
INPUT: Series sum_{n=1}^{infty} a_n

STEP 1: ABSOLUTE CONVERGENCE TEST
────────────────────────────────
Does sum |a_n| converge?

    Apply (in order of preference):

    1.1  Ratio Test:  L = lim |a_{n+1}/a_n|
         L < 1 → ABSOLUTELY CONVERGENT. STOP.
         L > 1 → DIVERGENT. STOP.
         L = 1 → INCONCLUSIVE. Continue to 1.2.

    1.2  Root Test:  L = lim |a_n|^{1/n}
         L < 1 → ABSOLUTELY CONVERGENT. STOP.
         L > 1 → DIVERGENT. STOP.
         L = 1 → INCONCLUSIVE. Continue to 1.3.

    1.3  Direct Comparison:
         If |a_n| <= b_n for all n >= N and sum b_n converges
         → ABSOLUTELY CONVERGENT. STOP.
         If |a_n| >= b_n for all n >= N and sum b_n diverges
         → |a_n| diverges. Continue to STEP 2.

    1.4  Limit Comparison:  L = lim |a_n|/b_n where 0 < L < infty
         If sum b_n converges → ABSOLUTELY CONVERGENT. STOP.
         If sum b_n diverges → |a_n| diverges. Continue to STEP 2.

    1.5  Integral Test (for positive decreasing a_n):
         sum a_n and int_1^infty a(x) dx converge/diverge together.

    1.6  BORDERLINE TESTS (when ratio/root give L = 1):
         See Section V for Raabe, Bertrand, Gauss, Condensation.

    If |a_n| diverges → Continue to STEP 2.

STEP 2: CONDITIONAL CONVERGENCE TEST
─────────────────────────────────────
Does sum a_n converge despite sum |a_n| diverging?

    2.1  Alternating Series Test (Leibniz):
         If a_n = (-1)^n b_n with b_n > 0, b_n decreasing, lim b_n = 0
         → CONDITIONALLY CONVERGENT. STOP.

    2.2  Dirichlet's Test:
         If sum a_n b_n where:
           - Partial sums of a_n are bounded: |sum_{k=1}^N a_k| <= M
           - b_n -> 0 monotonically
         → CONDITIONALLY CONVERGENT. STOP.

    2.3  Abel's Test:
         If sum a_n b_n where:
           - sum a_n converges
           - b_n is bounded and monotone
         → CONDITIONALLY CONVERGENT. STOP.

    If none apply → DIVERGENT. STOP.

OUTPUT: Classification in {ABSOLUTELY CONVERGENT, CONDITIONALLY CONVERGENT, DIVERGENT}
```

### Justification of Test Order

The ratio and root tests are applied first because:
1. They provide the strongest conclusions (L != 1 is definitive)
2. They handle the most common series forms (factorials, exponentials, polynomials)
3. They are computationally straightforward

Comparison tests require finding a reference series, which requires domain knowledge. They are fallback options.

Borderline tests (Section V) are expensive and reserved for when L = 1.

### Key Reference Series for Comparison

| Series | Convergence | Notes |
|--------|-------------|-------|
| sum 1/n^p | p > 1: converges; p <= 1: diverges | p-series, fundamental reference |
| sum 1/n | diverges | Harmonic series, archetype of slow divergence |
| sum 1/(n ln n) | diverges | Slower divergence than harmonic |
| sum 1/(n (ln n)^p) | p > 1: converges; p <= 1: diverges | Log-corrected p-series |
| sum r^n | |r| < 1: converges; |r| >= 1: diverges | Geometric series |
| sum 1/n! | converges | Factorial decay, archetype of fast convergence |
| sum n!/n^n | converges | Stirling comparison |

---

## II. ALTERNATING SERIES MASTER REFERENCE

### 2.1 The Leibniz Criterion

**Theorem (Leibniz, 1682):** Let b_n be a sequence of positive real numbers. If:
1. b_n is eventually monotonically decreasing: b_{n+1} <= b_n for all n >= N
2. lim_{n -> infty} b_n = 0

Then the alternating series sum_{n=1}^{infty} (-1)^{n+1} b_n converges.

**Proof sketch:** The partial sums S_{2n} form an increasing sequence bounded above by S_1 = b_1. The partial sums S_{2n+1} form a decreasing sequence bounded below by S_2 = b_1 - b_2. Both converge to the same limit L.

**Warning:** The decreasing condition cannot be dropped. Counterexample: b_n = 1/n for odd n, b_n = 1/n^2 for even n gives a divergent alternating series.

### 2.2 Alternating Series Error Bound

**Theorem (Alternating Series Estimation):** If sum (-1)^{n+1} b_n converges by the Leibniz criterion, then the error after N terms satisfies:

\[
|S - S_N| \leq b_{N+1}
\]

The error is bounded by the first omitted term.

**Corollary:** The sign of the error is determined by the sign of the first omitted term. If S_N includes terms up to (-1)^{N+1} b_N, then:
- If (-1)^{N+2} b_{N+1} > 0, then S > S_N
- If (-1)^{N+2} b_{N+1} < 0, then S < S_N

**Application:** To compute sum (-1)^{n+1}/n to 4 decimal places:
- Need b_{N+1} = 1/(N+1) < 0.00005
- So N+1 > 20000, i.e., N >= 20000
- This illustrates the slow convergence of conditionally convergent series.

### 2.3 Rearrangement Theorem (Riemann)

**Theorem (Riemann, 1854):** If sum a_n is conditionally convergent, then for any real number L (or +infty or -infty), there exists a rearrangement of the terms such that the rearranged series converges to L.

**Proof idea:**
1. The positive terms sum to +infty, the negative terms sum to -infty (otherwise the series would be absolutely convergent).
2. To reach target L: Add positive terms until sum exceeds L. Add negative terms until sum is below L. Repeat.
3. As terms approach zero, oscillations around L decrease to zero.

**Consequence:** The "value" of a conditionally convergent series depends on the order of summation. Only absolutely convergent series have order-independent sums.

**Example:** The alternating harmonic series sum (-1)^{n+1}/n = ln(2).
Rearrangement: 1 - 1/2 - 1/4 + 1/3 - 1/6 - 1/8 + 1/5 - ... = (1/2) ln(2).

### 2.4 Dirichlet's Test

**Theorem (Dirichlet, 1829):** Let a_n and b_n be sequences. If:
1. The partial sums A_N = sum_{n=1}^N a_n are bounded: |A_N| <= M for all N
2. b_n -> 0 monotonically (eventually non-increasing)

Then sum_{n=1}^{infty} a_n b_n converges.

**Proof idea:** Abel's summation formula (discrete integration by parts):
sum_{n=1}^N a_n b_n = A_N b_N + sum_{n=1}^{N-1} A_n (b_n - b_{n+1})

The first term vanishes as b_N -> 0. The sum converges absolutely because:
sum |A_n (b_n - b_{n+1})| <= M sum (b_n - b_{n+1}) = M b_1 (telescoping).

**Application (Leibniz as special case):**
Take a_n = (-1)^n, so A_N alternates between -1 and 0 (bounded).
Take b_n decreasing to 0.
Dirichlet applies, recovering the Leibniz criterion.

### 2.5 Abel's Test

**Theorem (Abel):** If:
1. sum a_n converges
2. b_n is bounded and monotone

Then sum a_n b_n converges.

**Proof:** Uses Abel's summation formula with convergent sum instead of bounded partial sums.

**Note:** Abel's test is stronger for sum a_n convergent; Dirichlet's test is stronger for bounded partial sums with b_n -> 0.

### 2.6 Euler Transform for Acceleration

The Euler transform accelerates the convergence of slowly converging alternating series.

**Definition:** Given sum_{n=0}^{infty} (-1)^n a_n, define:
- Delta a_n = a_n - a_{n+1} (forward difference operator)
- Delta^k a_n = Delta^{k-1} a_n - Delta^{k-1} a_{n+1} (k-th difference)

**Euler Transform:**
\[
\sum_{n=0}^{\infty} (-1)^n a_n = \sum_{k=0}^{\infty} \frac{(-1)^k \Delta^k a_0}{2^{k+1}}
\]

**Application to ln(2):**
- Original: 1 - 1/2 + 1/3 - 1/4 + ... converges as O(1/N)
- Euler transform: 1/2 + 1/8 + 1/24 + ... converges much faster

**When to use:** When a_n has "smooth" behavior making high-order differences small.

---

## III. CLOSED-FORM RECOGNITION TABLE

### 3.1 Master Lookup Table

| c_n | sum c_n x^n | Radius R | Name | Notes |
|-----|-------------|----------|------|-------|
| 1 | 1/(1-x) | 1 | Geometric | Fundamental series |
| n+1 | 1/(1-x)^2 | 1 | Geometric derivative | d/dx of geometric |
| C(n+k-1,k-1) | 1/(1-x)^k | 1 | Negative binomial | Generalized geometric |
| 1/n (n>=1) | -ln(1-x) | 1 | Logarithmic | Antiderivative of geometric |
| (-1)^{n+1}/n | ln(1+x) | 1 | Alternating log | At x=1: ln(2) |
| 1/n! | e^x | infty | Exponential | Fastest convergence |
| (-1)^n/n! | e^{-x} | infty | Negative exponential | Alternating factorials |
| x^n/n! as EGF | e^x | infty | EGF of 1-sequence | Standard EGF |
| C(alpha,n) | (1+x)^alpha | 1 | Binomial (general) | For any alpha in R |
| (-1)^n/(2n)! | cos(sqrt(x)) | infty | Cosine-related (OGF) | Careful with indexing |
| (-1)^n x^{2n}/(2n)! | cos x | infty | Cosine | Even function |
| (-1)^n x^{2n+1}/(2n+1)! | sin x | infty | Sine | Odd function |
| 1/n^s (n>=1) | Li_s(x) | 1 | Polylogarithm | Li_1(x) = -ln(1-x) |
| H_n | -ln(1-x)/(1-x) | 1 | Harmonic GF | H_n = 1+1/2+...+1/n |
| C(2n,n)/(n+1) | (1-sqrt(1-4x))/(2x) | 1/4 | Catalan | C_n = Catalan numbers |
| C(2n,n) | 1/sqrt(1-4x) | 1/4 | Central binomial | Sqrt singularity |
| C(2n,n)/4^n | 1/sqrt(1-x) | 1 | Normalized binomial | Rescaled |
| F_n | x/(1-x-x^2) | (sqrt(5)-1)/2 | Fibonacci | phi^{-1} radius |
| L_n | (2-x)/(1-x-x^2) | (sqrt(5)-1)/2 | Lucas | Related to Fibonacci |
| 1/(n+1) | (1-(1-x)^{1/1})/x | 1 | Special | Integrate geometric |
| n | x/(1-x)^2 | 1 | First moment | x d/dx of geometric |
| n^2 | x(1+x)/(1-x)^3 | 1 | Second moment | Combinatorial identity |
| B_n/n! | x/(e^x-1) | 2pi | Bernoulli EGF | B_n = Bernoulli numbers |
| E_n/n! | sech x = 2/(e^x+e^{-x}) | pi/2 | Euler EGF | E_n = Euler numbers |
| S(n,k) as row | x^k/(1-x)(1-2x)...(1-kx) | 1/k | Stirling 2nd kind | Row generating function |
| n!/n^n | (related to Lambert W) | e | Stirling-related | Uses W function |
| 1/(2n+1) | (1/2)ln((1+x)/(1-x)) | 1 | Arctanh series | Odd terms only |
| (-1)^n/(2n+1) | arctan(x) | 1 | Arctangent | Leibniz at x=1: pi/4 |

### 3.2 Binomial Coefficient Formulas

The generalized binomial coefficient for any alpha in R:
\[
\binom{\alpha}{n} = \frac{\alpha(\alpha-1)(\alpha-2)\cdots(\alpha-n+1)}{n!}
\]

Special cases:
- alpha = -1: C(-1,n) = (-1)^n → sum = 1/(1+x)
- alpha = -1/2: C(-1/2,n) = (-1)^n C(2n,n)/4^n → sum = 1/sqrt(1+x)
- alpha = 1/2: C(1/2,n) = (-1)^{n-1} C(2n,n)/(4^n(2n-1)) → sum = sqrt(1+x)

### 3.3 Recognition Algorithm

```
INPUT: Coefficient sequence c_n (first 10+ terms)

STEP 1: Check for zero pattern
    - Only even indices nonzero → substitute y = x^2, work with c_{2k}
    - Only odd indices nonzero → factor out x, substitute y = x^2

STEP 2: Compute ratio r_n = c_{n+1}/c_n
    - If r_n = r constant → geometric: c_0/(1-rx)
    - If r_n = polynomial in n → likely hypergeometric (Section 4)
    - If r_n involves factorials → likely exponential family

STEP 3: Compute second-order recurrence
    - If c_n = a*c_{n-1} + b*c_{n-2} → rational GF (Section 4.1)

STEP 4: Match against table
    - Compute first 5 terms of candidate closed forms
    - Compare with input sequence

STEP 5: Derivative/integral relationships
    - If d/dx(candidate) matches, integrate
    - If integral(candidate) matches, differentiate

OUTPUT: Closed form f(x) or "no closed form recognized"
```

---

## IV. GENERATING FUNCTION MACHINERY

### 4.1 Linear Recurrence Sequences

**Theorem:** If c_n satisfies the linear recurrence with constant coefficients:
\[
c_n = a_1 c_{n-1} + a_2 c_{n-2} + \cdots + a_k c_{n-k}
\]
for n >= k, then the generating function G(x) = sum c_n x^n is a rational function:
\[
G(x) = \frac{P(x)}{1 - a_1 x - a_2 x^2 - \cdots - a_k x^k}
\]
where P(x) is a polynomial of degree < k determined by initial conditions c_0, ..., c_{k-1}.

**Derivation for second-order recurrence:**
Let c_n = alpha c_{n-1} + beta c_{n-2} for n >= 2.

G(x) = c_0 + c_1 x + sum_{n>=2} (alpha c_{n-1} + beta c_{n-2}) x^n
     = c_0 + c_1 x + alpha x sum_{n>=2} c_{n-1} x^{n-1} + beta x^2 sum_{n>=2} c_{n-2} x^{n-2}
     = c_0 + c_1 x + alpha x (G(x) - c_0) + beta x^2 G(x)

Solving:
G(x) = (c_0 + (c_1 - alpha c_0) x) / (1 - alpha x - beta x^2)

**Example (Fibonacci):** c_n = c_{n-1} + c_{n-2}, c_0 = 0, c_1 = 1.
G(x) = x / (1 - x - x^2)
Partial fractions give the Binet formula.

### 4.2 Exponential Generating Functions (EGF)

**Definition:** The EGF of sequence (a_n) is:
\[
\hat{G}(x) = \sum_{n=0}^{\infty} a_n \frac{x^n}{n!}
\]

**When to use EGF vs OGF:**
| Property | OGF sum a_n x^n | EGF sum a_n x^n/n! |
|----------|-----------------|---------------------|
| Product rule | Convolution: c_n = sum a_k b_{n-k} | Binomial: c_n = sum C(n,k) a_k b_{n-k} |
| Natural for | Combinatorics with repetition | Labeled structures, permutations |
| Derivative | Shifts sequence left | Derivative of a_n is a_{n+1} |

**Key EGFs:**
| a_n | EGF | Notes |
|-----|-----|-------|
| 1 | e^x | Constant sequence |
| n | x e^x | Identity |
| n^2 | (x + x^2) e^x | |
| n! | 1/(1-x) | But this is OGF of 1 |
| D_n (derangements) | e^{-x}/(1-x) | Subfactorials |
| B_n (Bell numbers) | e^{e^x - 1} | Set partitions |

### 4.3 Hadamard Product

**Definition:** The Hadamard product of F(x) = sum a_n x^n and G(x) = sum b_n x^n is:
\[
(F \odot G)(x) = \sum_{n=0}^{\infty} a_n b_n x^n
\]

**Integral formula:**
\[
(F \odot G)(x) = \frac{1}{2\pi i} \oint F(t) G(x/t) \frac{dt}{t}
\]

**Application:** To compute sum a_n b_n x^n when closed forms of both F and G are known.

**Example:** F(x) = 1/(1-x) (a_n = 1), G(x) = 1/(1-x) (b_n = 1).
(F \odot G)(x) = sum x^n = 1/(1-x) = F(x).
Hadamard product of geometric with itself is geometric.

### 4.4 Extracting Coefficients

**Notation:** [x^n] F(x) denotes the coefficient of x^n in F(x).

**Key formulas:**
1. [x^n] 1/(1-x)^k = C(n+k-1, k-1)
2. [x^n] e^{ax} = a^n/n!
3. [x^n] ln(1/(1-x)) = 1/n for n >= 1
4. [x^n] (1+x)^alpha = C(alpha, n)

**Lagrange Inversion:** If F(x) = x * phi(F(x)) for some power series phi with phi(0) != 0, then:
\[
[x^n] F(x) = \frac{1}{n} [t^{n-1}] \phi(t)^n
\]

Application: Catalan numbers satisfy C(x) = x(1 + C(x))^2, giving phi(t) = (1+t)^2.

---

## V. BORDERLINE CONVERGENCE TESTS

These tests apply when the ratio test gives L = lim |a_{n+1}/a_n| = 1.

### 5.1 Raabe's Test

**Theorem (Raabe, 1832):** Let a_n > 0 and define:
\[
\rho = \lim_{n \to \infty} n \left( \frac{a_n}{a_{n+1}} - 1 \right)
\]

Then:
- If rho > 1: sum a_n converges
- If rho < 1: sum a_n diverges
- If rho = 1: test is inconclusive

**Proof idea:** If rho > 1, then eventually a_n/a_{n+1} > 1 + 1/n + epsilon/n, so comparison with sum 1/n^{1+delta} works.

**Example:** a_n = C(2n,n)/4^n.
a_n/a_{n+1} = 4(n+1)/(2n+1)(2n+2)/(2n+1) = 2(n+1)/(2n+1) = 1 + 1/(2n+1)
n(a_n/a_{n+1} - 1) = n/(2n+1) -> 1/2 < 1.
Raabe says diverges (confirmed: sum = 1/sqrt(1-1) is singular).

### 5.2 Bertrand's Test (Logarithmic Refinement)

**Theorem:** When Raabe's test gives rho = 1, define:
\[
\beta = \lim_{n \to \infty} \left( n \left( \frac{a_n}{a_{n+1}} - 1 \right) - 1 \right) \ln n
\]

Then:
- If beta > 1: sum a_n converges
- If beta < 1: sum a_n diverges

**Application:** For a_n = 1/(n ln n):
Raabe gives rho = 1. Bertrand gives beta = 1, still borderline.
By integral test: integral 1/(x ln x) dx = ln(ln x) -> infty. Diverges.

### 5.3 Gauss's Test

**Theorem (Gauss):** Suppose:
\[
\frac{a_n}{a_{n+1}} = 1 + \frac{\lambda}{n} + \frac{B_n}{n^{1+\epsilon}}
\]
where B_n is bounded and epsilon > 0. Then:
- If lambda > 1: sum a_n converges
- If lambda <= 1: sum a_n diverges

**Application to hypergeometric series:** The ratio a_n/a_{n+1} for hypergeometric series is always a rational function of n, making Gauss's test applicable.

### 5.4 Cauchy Condensation Test

**Theorem (Cauchy):** Let a_n > 0 be decreasing. Then:
\[
\sum_{n=1}^{\infty} a_n \text{ converges } \iff \sum_{k=0}^{\infty} 2^k a_{2^k} \text{ converges}
\]

**Proof idea:** Compare sum a_n to groupings: a_1 + (a_2 + a_3) + (a_4 + ... + a_7) + ...
Each group of length 2^k has terms between a_{2^k} and a_{2^{k+1}}.

**Application:** For a_n = 1/(n (ln n)^p):
2^k a_{2^k} = 2^k / (2^k (k ln 2)^p) = 1/(k ln 2)^p ~ 1/k^p
Converges iff p > 1.

### 5.5 Kummer's Test (The Master Test)

**Theorem (Kummer):** Let a_n > 0 and let p_n > 0 be an auxiliary sequence. Define:
\[
K = \lim_{n \to \infty} \left( p_n \frac{a_n}{a_{n+1}} - p_{n+1} \right)
\]

Then:
- If K > 0: sum a_n converges
- If K < 0 and sum 1/p_n diverges: sum a_n diverges

**Special cases:**
- p_n = 1: Ratio test
- p_n = n: Raabe's test
- p_n = n ln n: Bertrand's test

**Hierarchy:** Ratio test < Raabe < Bertrand < ... (each subsequent test handles more borderline cases)

---

## VI. TAIL BEHAVIOR AND CONVERGENCE RATE

### 6.1 Convergence Rate Classification

| Rate Class | Error Bound |S - S_N| | Examples |
|------------|--------------------------|---------|
| Supergeometric | <= C / N! | e^x at x=1 |
| Geometric | <= C r^N, 0 < r < 1 | Geometric series |
| Algebraic | <= C / N^p, p > 0 | sum 1/n^{p+1} |
| Logarithmic | ~ C / (ln N)^p | sum (-1)^n/(n ln n) |
| Sublogarithmic | ~ C / ln ln N | Extreme borderline cases |

### 6.2 Tail Estimates by Series Type

**Geometric series** sum_{n=0}^{infty} r^n = 1/(1-r):
\[
|S - S_N| = \frac{r^{N+1}}{1-r} \leq \frac{r^{N+1}}{1-r}
\]
Rate: Geometric with base r.

**p-series** sum 1/n^p (p > 1):
\[
|S - S_N| = \sum_{n=N+1}^{\infty} \frac{1}{n^p} \sim \frac{1}{(p-1)N^{p-1}}
\]
Rate: Algebraic, O(N^{-(p-1)}).

**Exponential series** sum x^n/n!:
\[
|S - S_N| = \sum_{n=N+1}^{\infty} \frac{x^n}{n!} \leq \frac{|x|^{N+1}}{(N+1)!} \cdot \frac{1}{1-|x|/(N+2)}
\]
Rate: Supergeometric (factorial decay dominates).

**Alternating harmonic series** sum (-1)^{n+1}/n:
\[
|S - S_N| \leq \frac{1}{N+1}
\]
Rate: Algebraic, O(1/N). This is SLOW for practical computation.

**Polylogarithm** Li_s(x) = sum x^n/n^s at |x| < 1:
Rate: Geometric modified by algebraic factor. Dominated by geometric convergence.

### 6.3 Closed-Form Series Convergence Rates

| Series | Closed Form | Rate at Edge | Interior Rate |
|--------|-------------|--------------|---------------|
| sum r^n | 1/(1-r) | N/A (diverges at |r|=1) | Geometric |
| sum x^n/n | -ln(1-x) | Algebraic O(1/N) at x=1^- | Geometric |
| sum x^n/n! | e^x | N/A (converges everywhere) | Supergeometric |
| sum (-1)^n/(2n+1) x^{2n+1} | arctan(x) | Algebraic O(1/N) at x=1 | Geometric |
| sum C(2n,n) x^n/4^n | 1/sqrt(1-x) | SINGULAR at x=1 | Geometric |
| sum x^n/n^2 | Li_2(x) | Algebraic at x=1 | Geometric |

### 6.4 Acceleration Techniques by Rate

| Current Rate | Technique | New Rate |
|--------------|-----------|----------|
| Algebraic O(1/N) | Euler transform | Geometric |
| Algebraic O(1/N^p) | Richardson extrapolation | O(1/N^{p+k}) |
| Geometric (slow) | Pade approximants | Faster geometric |
| Alternating algebraic | Aitken's delta^2 | Geometric |

---

## VII. WORKED EXAMPLES

### Example A: sum_{n=1}^{infty} (-1)^{n+1}/n = ln(2)

**Step 1: Absolute Convergence Test**
sum |a_n| = sum 1/n = harmonic series. DIVERGES.
Continue to Step 2.

**Step 2: Conditional Convergence Test**
a_n = (-1)^{n+1} * 1/n. Let b_n = 1/n.
- b_n > 0: YES
- b_n decreasing: YES (1/n > 1/(n+1))
- lim b_n = 0: YES

Leibniz criterion satisfied. **CONDITIONALLY CONVERGENT.**

**Closed Form Recognition:**
c_n = (-1)^{n+1}/n for n >= 1.
sum c_n x^n = sum (-1)^{n+1} x^n/n = -sum (-1)^n x^n/n = -(-ln(1-(-x))) = ln(1+x).
At x = 1: sum (-1)^{n+1}/n = ln(2).

**Tail Estimate:**
|ln(2) - S_N| <= 1/(N+1).
For 6 decimal accuracy: need N+1 > 2,000,000. VERY SLOW.

**Rearrangement Warning:**
Series is conditionally convergent. Rearrangements can yield any value.
The "standard" ordering (1, -1/2, 1/3, -1/4, ...) gives ln(2) = 0.693147...
Rearrangement 1 - 1/2 - 1/4 + 1/3 - 1/6 - 1/8 + 1/5 - ... = (1/2)ln(2).

**Acceleration via Euler Transform:**
First differences of a_n = 1/n: Delta a_0 = 1 - 1/2 = 1/2, Delta^2 a_0 = 1/2 - 1/6 = 1/3, ...
Euler transform converges exponentially faster.

---

### Example B: sum_{n=0}^{infty} (-1)^n/(2n+1) = pi/4 (Leibniz Formula)

**Step 1: Absolute Convergence Test**
sum |a_n| = sum 1/(2n+1).
By limit comparison with sum 1/n: lim (1/(2n+1))/(1/n) = 1/2 > 0.
Since sum 1/n diverges, sum 1/(2n+1) DIVERGES.
Continue to Step 2.

**Step 2: Conditional Convergence Test**
b_n = 1/(2n+1) is positive, decreasing, and tends to 0.
Leibniz criterion satisfied. **CONDITIONALLY CONVERGENT.**

**Closed Form Recognition:**
This is arctan(1).
sum (-1)^n x^{2n+1}/(2n+1) = arctan(x), valid for |x| <= 1.
At x = 1: arctan(1) = pi/4.

**Derivation:** d/dx arctan(x) = 1/(1+x^2) = sum (-1)^n x^{2n}.
Integrating: arctan(x) = sum (-1)^n x^{2n+1}/(2n+1) + C, where C = 0 since arctan(0) = 0.

**Tail Estimate:**
|pi/4 - S_N| <= 1/(2N+3).
For 6 decimals: need N > 500,000. SLOW.

**Acceleration:** The Machin formula pi/4 = 4 arctan(1/5) - arctan(1/239) uses smaller arguments where arctan converges geometrically.

---

### Example C: sum_{n=1}^{infty} 1/n^s (Riemann Zeta Function)

**Classification by Parameter s:**

| s value | sum |a_n| = sum 1/n^s | Classification | Closed Form |
|---------|---------------------|----------------|-------------|
| s > 1 | Converges (p-series) | Absolutely convergent | zeta(s) |
| s = 1 | Diverges (harmonic) | Divergent | N/A |
| s < 1 | Diverges | Divergent | N/A |

**Borderline Analysis at s = 1:**
Integral test: integral_1^infty 1/x dx = ln(x) |_1^infty = infty. Diverges.
Partial sums: H_N = sum_{n=1}^N 1/n ~ ln N + gamma (Euler-Mascheroni).

**Closed Forms at Even Positive Integers (Euler's Discovery):**

\[
\zeta(2) = \sum_{n=1}^{\infty} \frac{1}{n^2} = \frac{\pi^2}{6}
\]

\[
\zeta(4) = \frac{\pi^4}{90}, \quad \zeta(6) = \frac{\pi^6}{945}, \quad \zeta(2k) = \frac{(-1)^{k+1} B_{2k} (2\pi)^{2k}}{2(2k)!}
\]

where B_{2k} are Bernoulli numbers.

**Odd Positive Integers:** No known closed form. zeta(3) = Apery's constant ~ 1.2020569... (irrational, proved 1979).

**Convergence Rate:** For s > 1:
\[
|\zeta(s) - S_N| = \sum_{n=N+1}^{\infty} \frac{1}{n^s} \sim \frac{1}{(s-1)N^{s-1}}
\]
Algebraic rate. Faster for larger s.

---

### Example D: sum_{n=0}^{infty} C(2n,n) x^n / 4^n = 1/sqrt(1-x)

**Step 1: Ratio Test**
a_n = C(2n,n)/4^n.
a_{n+1}/a_n = C(2n+2,n+1)/C(2n,n) * 1/4 = (2n+2)(2n+1)/((n+1)^2 * 4) = (2n+1)/(2n+2) -> 1.
Ratio test inconclusive. R = 1.

**Step 2: Raabe's Test**
n(a_n/a_{n+1} - 1) = n(2n+2)/(2n+1) - n) = n/(2n+1) -> 1/2 < 1.
Series DIVERGES at x = 1.

**Radius of Convergence:** R = 1.
At x = 1: Series diverges (sum of 1/sqrt(n) divergence rate by Stirling).
Interior |x| < 1: Absolutely convergent (geometric dominance).

**Generating Function Derivation:**
From (1+x)^{-1/2} = sum C(-1/2, n) x^n:
C(-1/2, n) = (-1)^n C(2n,n)/4^n.
Thus (1-x)^{-1/2} = sum C(2n,n) x^n/4^n.

**Asymptotics:** By Stirling, C(2n,n) ~ 4^n / sqrt(pi n).
So a_n ~ 1/sqrt(pi n), which is why the series diverges at x = 1.

**Interior Behavior:** For |x| < 1, the series converges geometrically with effective rate |x|.

---

### Example E: sum_{n=0}^{infty} n! x^n (Divergent Everywhere Except x = 0)

**Ratio Test:**
a_n = n! x^n (for x != 0).
|a_{n+1}/a_n| = (n+1)|x| -> infty for any x != 0.
**DIVERGES** for all x != 0.

**Radius of Convergence:** R = 0.
Only converges at x = 0 (trivially, S = 1).

**Formal Power Series:** Despite divergence, sum n! x^n has meaning as a formal power series and in asymptotic contexts.

**Borel Summability:**
The Borel transform B(t) = sum_{n=0}^{infty} n! t^n / n! = sum t^n = 1/(1-t) (for |t| < 1).
The Borel sum is:
\[
\int_0^{\infty} e^{-t/x} B(t) dt = \int_0^{\infty} \frac{e^{-t/x}}{1-t} dt
\]
This integral diverges (pole at t = 1), but for x < 0 (or complex x avoiding positive reals), a regularized value exists.

**Connection to Asymptotic Series:**
sum n! x^n is the asymptotic expansion of the exponential integral Ei(-1/x) e^{-1/x} for small x > 0.

**Moral:** A series with R = 0 is not useless; it encodes asymptotic information and may be Borel-summable or provide Pade approximants.

---

## VIII. QUICK REFERENCE CARD

### Classification Flowchart

```
                    ┌───────────────────┐
                    │  sum a_n given    │
                    └─────────┬─────────┘
                              │
                    ┌─────────▼─────────┐
                    │ Does sum |a_n|    │
                    │ converge?         │
                    └─────────┬─────────┘
                        YES / \ NO
                           /   \
              ┌───────────▼┐   ┌▼───────────┐
              │ ABSOLUTELY │   │Does sum a_n│
              │ CONVERGENT │   │converge?   │
              └────────────┘   └─────┬──────┘
                                 YES / \ NO
                                    /   \
                    ┌──────────────▼┐   ┌▼──────────┐
                    │ CONDITIONALLY │   │ DIVERGENT │
                    │ CONVERGENT    │   │           │
                    └───────────────┘   └───────────┘
```

### Test Selection Guide

| Series Form | First Test | Backup Test |
|-------------|------------|-------------|
| Contains n! | Ratio | - |
| Contains r^n | Ratio or Root | Comparison |
| Contains n^p | Comparison | Integral |
| Contains ln n | Integral | Condensation |
| Ratio gives 1 | Raabe | Gauss |
| Alternating | Leibniz | Dirichlet |

### Radius Formulas

\[
R = \frac{1}{\limsup |a_n|^{1/n}} = \lim \left|\frac{a_n}{a_{n+1}}\right| \text{ (when limit exists)}
\]

---

*Document generated by The Inspector (Lambda_alt, Lambda_cmp, Lambda_closed, Lambda_asymp).*
*Part of the Sevenfold Lambda Engine, Panepistimion Council.*
