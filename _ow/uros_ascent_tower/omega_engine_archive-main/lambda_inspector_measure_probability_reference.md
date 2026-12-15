--- yaml
title: lambda_inspector_measure_probability_reference
file_name: lambda_inspector_measure_probability_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_inspector_measure_probability_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Inspector: Measure-Theoretic Probability Kernel Reference

**Lambda Kernels:** Lambda_sigma, Lambda_meas, Lambda_dct, Lambda_clt
**Role:** Establish rigorous measure-theoretic foundations for probability, integration theory, convergence modes, and limit theorems.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** Fifteenfold Lambda Engine Extension (Lambdas 11-15)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## I. MEASURE SPACES AND SIGMA-ALGEBRAS

### 1.1 Sigma-Algebra Definition

A collection F of subsets of Omega is a sigma-algebra if:
1. Omega in F
2. A in F => A^c in F
3. A_1, A_2, ... in F => union A_n in F (countable)

Consequences: empty set in F, closed under countable intersections, set differences.

### 1.2 Generated Sigma-Algebras

\[
\sigma(\mathcal{C}) = \bigcap \{ \mathcal{F} : \mathcal{F} \text{ is a sigma-algebra}, \mathcal{C} \subseteq \mathcal{F} \}
\]

Smallest sigma-algebra containing C. Always exists. sigma(sigma(C)) = sigma(C).

### 1.3 Borel Sigma-Algebra

B(R) = sigma({open intervals}) = sigma({(a,b)}) = sigma({(-infty, a]}).

Contains all open sets, closed sets, F_sigma sets, G_delta sets.

### 1.4 Measures

mu: F -> [0, infty] with:
1. mu(empty) = 0
2. Countable additivity: mu(disjoint union A_n) = sum mu(A_n)

Derived: monotonicity, subadditivity, continuity from below/above.

### 1.5 Probability Measures

P(Omega) = 1. The triple (Omega, F, P) is a probability space.

### 1.6 Lebesgue Measure

Translation invariant. lambda([a,b]) = b - a. Countable sets have measure zero.
Cantor set: uncountable but measure zero.

---

## II. MEASURABLE FUNCTIONS AND RANDOM VARIABLES

### 2.1 Measurability

f: (Omega, F) -> (Omega', F') is measurable if f^{-1}(A') in F for all A' in F'.

For f: Omega -> R, equivalent: f^{-1}((-infty, a]) in F for all a.

### 2.2 Random Variables

X: (Omega, F, P) -> (R, B(R)) measurable. Distribution: P_X(B) = P(X in B).
CDF: F_X(x) = P(X <= x). Non-decreasing, right-continuous, limits 0 and 1.

### 2.3 Operations Preserving Measurability

```
MEASURABILITY PRESERVED:
  f + g, f * g, c * f, |f|, max(f,g), min(f,g)
  f^+, f^-, f composed with Borel function
  sup_n f_n, inf_n f_n, limsup, liminf, lim (when exists)
```

**Critical:** Pointwise limit of measurable functions is measurable.

### 2.4 Simple Functions

phi = sum a_i 1_{A_i} (finite range, measurable partition).

**Approximation Theorem:** Any f >= 0 measurable is the pointwise limit of increasing simple functions. Uniform convergence if f bounded.

---

## III. INTEGRATION THEORY (LEBESGUE INTEGRAL)

### 3.1 Construction

**Stage 1 (simple):** integral phi dmu = sum a_i mu(A_i)
**Stage 2 (nonneg):** integral f dmu = sup{integral phi dmu : 0 <= phi <= f, phi simple}
**Stage 3 (general):** integral f dmu = integral f^+ dmu - integral f^- dmu (when defined)

f in L^1 iff integral |f| dmu < infty.

### 3.2 Expectation

E[X] = integral X dP.
Change of variables: E[g(X)] = integral g(x) dP_X(x).
With density: E[g(X)] = integral g(x) f_X(x) dx.

### 3.3 Properties

Linearity, monotonicity, triangle inequality (|integral f| <= integral |f|).
f >= 0 and integral f = 0 => f = 0 a.e.

### 3.4 Lebesgue vs. Riemann

If f Riemann integrable on [a,b], then Lebesgue integral agrees.
Lebesgue handles: 1_Q (not Riemann integrable), limit theorems, L^p completeness.

### 3.5 L^p Spaces

||f||_p = (integral |f|^p)^{1/p}. L^infty: ess sup |f|.
**Holder:** integral |fg| <= ||f||_p ||g||_q (1/p + 1/q = 1).
**Minkowski:** ||f+g||_p <= ||f||_p + ||g||_p.
L^p is a Banach space (complete).

---

## IV. CONVERGENCE THEOREMS - THE BIG THREE

### 4.1 Monotone Convergence Theorem (MCT)

If 0 <= f_n uparrow f a.e., then integral f_n -> integral f.
No integrability assumption needed. Always valid for nonneg increasing.

**Corollary:** integral sum g_n = sum integral g_n for g_n >= 0.

### 4.2 Fatou's Lemma

For f_n >= 0: integral liminf f_n <= liminf integral f_n.
Can be strict (e.g., f_n = 1_{[n,n+1]}: LHS = 0, RHS = 1).

### 4.3 Dominated Convergence Theorem (DCT)

If X_n -> X a.s. and |X_n| <= g with E[g] < infty, then E[X_n] -> E[X].

### 4.4 Decision Procedure

```
INPUT: Need to justify lim integral f_n = integral f

STEP 1: Are all f_n >= 0?
    YES and f_n increasing -> MCT. DONE.
    YES but not increasing -> Fatou (inequality only)

STEP 2: Does |f_n| <= g in L^1 exist?
    YES -> DCT. DONE.
    NO -> truncation, uniform integrability, or direct computation

OUTPUT: Justified interchange or identified obstruction
```

### 4.5 Why Conditions Are Necessary

**MCT without monotonicity:** f_n = 1_{[n,n+1]}, f_n -> 0 but integral f_n = 1.
**DCT without domination:** f_n = n 1_{[0,1/n]}, f_n -> 0 a.e. but integral f_n = 1.

---

## V. PRODUCT MEASURES AND FUBINI-TONELLI

### 5.1 Product Sigma-Algebra

F_1 otimes F_2 = sigma({A_1 x A_2 : A_i in F_i}).
B(R^n) = B(R) otimes ... otimes B(R).

### 5.2 Product Measure

(mu_1 x mu_2)(A_1 x A_2) = mu_1(A_1) mu_2(A_2). Unique on sigma-finite spaces.

### 5.3 Tonelli (Nonneg)

For f >= 0 measurable: integral f d(mu_1 x mu_2) = integral(integral f dmu_2) dmu_1 = integral(integral f dmu_1) dmu_2.
No integrability needed. All three equal (possibly infty).

### 5.4 Fubini (Integrable)

For f in L^1(mu_1 x mu_2): same equalities hold with all finite.
**Workflow:** Use Tonelli on |f| to check integrability, then Fubini on f.

### 5.5 When Fubini Fails

Requires sigma-finiteness. Counterexample on non-sigma-finite product: iterated integrals can differ.

### 5.6 Independence Application

X, Y independent with E[|X|], E[|Y|] < infty => E[XY] = E[X] E[Y].
Proof: P_{(X,Y)} = P_X x P_Y, apply Fubini.

---

## VI. RADON-NIKODYM AND ABSOLUTE CONTINUITY

### 6.1 Absolute Continuity

mu << nu iff nu(A) = 0 => mu(A) = 0.

### 6.2 Radon-Nikodym Theorem

If mu << nu (sigma-finite), there exists f >= 0 with mu(A) = integral_A f dnu.
f = dmu/dnu (Radon-Nikodym derivative). Unique nu-a.e.

### 6.3 Properties

Chain rule: dmu/drho = (dmu/dnu)(dnu/drho).
Inverse: dmu/dnu = (dnu/dmu)^{-1}.
Integration: integral g dmu = integral g (dmu/dnu) dnu.

### 6.4 Densities as R-N Derivatives

f_X = dP_X/dlambda (density = R-N derivative w.r.t. Lebesgue measure).

### 6.5 Lebesgue Decomposition

mu = mu_a + mu_s where mu_a << nu and mu_s perp nu. Unique.

---

## VII. CONDITIONAL EXPECTATION

### 7.1 Definition

E[X|G] is the G-measurable function satisfying:
\[
\int_A E[X|\mathcal{G}] \, dP = \int_A X \, dP \quad \text{for all } A \in \mathcal{G}
\]

Existence via Radon-Nikodym. Unique P-a.s.

### 7.2 Properties

```
LINEARITY:     E[aX + bY | G] = aE[X|G] + bE[Y|G]
POSITIVITY:    X >= 0 => E[X|G] >= 0
KNOWN FACTOR:  Y is G-meas => E[XY|G] = Y E[X|G]
TOWER:         H subset G => E[E[X|G]|H] = E[X|H]
TOTAL:         E[E[X|G]] = E[X]
INDEPENDENCE:  X indep of G => E[X|G] = E[X]
JENSEN:        phi convex => phi(E[X|G]) <= E[phi(X)|G]
```

### 7.3 Conditional on Random Variable

E[X|Y] = g(Y) for some Borel function g.

---

## VIII. MODES OF CONVERGENCE

### 8.1 Definitions

**Almost sure:** P(X_n -> X) = 1.
**In probability:** P(|X_n - X| > epsilon) -> 0 for all epsilon > 0.
**L^p:** E[|X_n - X|^p] -> 0.
**In distribution:** F_{X_n}(x) -> F_X(x) at continuity points.

### 8.2 Hierarchy

```
              a.s.
               |
               v
   L^p ----> in prob ----> in dist

NON-IMPLICATIONS:
   in prob =/=> a.s.
   in dist =/=> in prob

SPECIAL: in dist to constant => in prob to that constant
```

### 8.3 Key Counterexamples

| Claim | Counterexample |
|-------|----------------|
| in prob => a.s. | Typewriter sequence on [0,1] |
| in dist => in prob | X and -X both N(0,1) |
| L^1 => L^2 | n^{1/2} 1_{[0,1/n]}: E[|X_n|] -> 0, E[X_n^2] = 1 |

### 8.4 Key Results

**Subsequence:** X_n ->_P X iff every subseq has further subseq converging a.s.
**Dominated + in prob:** |X_n| <= Y in L^p and X_n ->_P X => X_n ->_{L^p} X.
**Scheffe's Lemma:** f_n -> f a.e. with integral f_n = integral f = 1 => integral |f_n - f| -> 0.

---

## IX. LAWS OF LARGE NUMBERS

### 9.1 Weak LLN (Khinchin)

X_i iid, E[X_1] = mu => X_bar_n ->_P mu.

### 9.2 Strong LLN (Kolmogorov)

X_i iid, E[|X_1|] < infty => X_bar_n ->_{a.s.} mu. (E[|X_1|] < infty is necessary and sufficient.)

### 9.3 Borel-Cantelli Lemmas

**First:** sum P(A_n) < infty => P(A_n i.o.) = 0.
**Second:** A_n independent, sum P(A_n) = infty => P(A_n i.o.) = 1.

### 9.4 Kolmogorov 0-1 Law

Tail sigma-algebra T = intersection sigma(X_n, X_{n+1}, ...).
X_i independent => every tail event has probability 0 or 1.

---

## X. CENTRAL LIMIT THEOREM

### 10.1 Classical CLT (Lindeberg-Levy)

X_i iid, E[X_1] = mu, Var(X_1) = sigma^2 < infty:
\[
\frac{S_n - n\mu}{\sigma\sqrt{n}} \xrightarrow{d} N(0,1)
\]

### 10.2 Berry-Esseen Bound

\[
\sup_x \left| P\left(\frac{S_n - n\mu}{\sigma\sqrt{n}} \leq x\right) - \Phi(x) \right| \leq \frac{C\rho}{\sigma^3\sqrt{n}}
\]
where rho = E[|X_1 - mu|^3], C < 0.4748. Rate: O(1/sqrt(n)).

### 10.3 Lindeberg-Feller CLT

For non-identical independent variables with Lindeberg condition:
S_n/s_n ->_d N(0,1) where s_n^2 = sum sigma_{n,k}^2.

### 10.4 Multivariate CLT

sqrt(n)(X_bar_n - mu) ->_d N_d(0, Sigma) where Sigma = Cov(X_1).

---

## XI. CHARACTERISTIC FUNCTIONS

### 11.1 Definition

phi_X(t) = E[e^{itX}]. Properties: phi(0) = 1, |phi| <= 1, uniformly continuous.

### 11.2 Standard CFs

| Distribution | phi_X(t) |
|--------------|----------|
| N(mu, sigma^2) | exp(i mu t - sigma^2 t^2/2) |
| Poisson(lambda) | exp(lambda(e^{it} - 1)) |
| Exp(lambda) | lambda/(lambda - it) |
| Bernoulli(p) | 1 - p + pe^{it} |
| Cauchy | e^{-|t|} |

### 11.3 Uniqueness

phi_X = phi_Y iff F_X = F_Y.

### 11.4 Levy Continuity Theorem

phi_{X_n}(t) -> phi(t) pointwise, phi continuous at 0 => X_n ->_d X with CF phi.

### 11.5 Inversion

If phi in L^1: f_X(x) = (1/2pi) integral e^{-itx} phi_X(t) dt.

### 11.6 Moments

phi^{(k)}(0) = i^k E[X^k] (when E[|X|^k] < infty).

---

## XII. WORKED EXAMPLES

### Example A: DCT Application

X_n = nXe^{-nX}, X ~ Exp(1). Pointwise: X_n -> 0 a.s.
Dominating function: |X_n| <= max(X,1) with E[max(X,1)] < infty.
DCT: E[X_n] -> 0. Direct verification: E[X_n] = n/(n+1)^2 -> 0.

### Example B: Fubini for E[XY]

X ~ Exp(1), Y ~ Exp(2) independent. Joint density: e^{-x} 2e^{-2y}.
By Tonelli (nonneg): integral integral xy e^{-x} 2e^{-2y} dx dy = E[X]E[Y] = 1 * 1/2 = 1/2.

### Example C: In Probability but Not A.S.

Typewriter sequence: X_n = 1_{I_n} where I_n cycles through [0,1] with shrinking intervals.
P(X_n = 1) -> 0 (conv. in prob to 0).
But for every omega, X_n(omega) = 1 infinitely often (no a.s. convergence).

### Example D: CLT with Berry-Esseen

X_i ~ Bernoulli(1/2), n = 100. mu = 1/2, sigma = 1/2, rho = 1/8.
Berry-Esseen: |P(S_{100} <= 50) - 0.5| <= 0.4748/10 = 0.04748.
Exact: P(S_{100} <= 50) approx 0.5398. Error 0.0398 < 0.04748. Bound valid.

---

## XIII. QUICK REFERENCE CARD

```
SIGMA-ALGEBRA CHECKLIST:
  [] Omega in F
  [] Closed under complement
  [] Closed under countable union

CONVERGENCE HIERARCHY:
  a.s. => in prob => in dist
  L^p => in prob => in dist
  in dist to constant => in prob

THEOREM SELECTION:
  f_n >= 0, increasing -> MCT
  f_n >= 0, any -> Fatou (inequality)
  |f_n| <= g in L^1 -> DCT
  f >= 0, product -> Tonelli
  f in L^1, product -> Fubini

KEY FORMULAS:
  E[X] = integral X dP
  E[E[X|G]] = E[X]  (tower)
  phi_X(t) = E[e^{itX}]
  CLT: (S_n - n mu)/(sigma sqrt(n)) ->_d N(0,1)
  Berry-Esseen: error <= C rho/(sigma^3 sqrt(n))

CRITICAL COUNTEREXAMPLES:
  in prob =/=> a.s.: typewriter sequence
  DCT needs domination: n 1_{[0,1/n]}
  Fubini needs sigma-finite: diagonal example
```

---

*Document generated by The Inspector (Lambda_sigma, Lambda_meas, Lambda_dct, Lambda_clt).*
*Part of the Fifteenfold Lambda Engine Extension, Panepistimion Council.*
