---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 02: Exact Rational Transition Arithmetic and Vanishing Gates"
kind: pedagogical-lesson
track: 115_relational_contracts_and_governance
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 02: Exact Rational Transition Arithmetic and Vanishing Gates

**AuthorityEffect:** None.  
**Track:** 115_relational_contracts_and_governance  
**Governing Rule:** [`.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md)

---

## 1. Pedagogical Objective

In this lesson, you will master **exact rational transition arithmetic** in $\mathbb{Q}$, stepwise GCD-reduced folding, and exact vanishing gates that eliminate IEEE 754 floating-point errors.

---

## 2. Theoretical Architecture: Why Floats Break Invariants

Standard floating-point numbers (`float64`) accumulate rounding errors during iterated state transitions:
$$0.1 + 0.2 = 0.30000000000000004 \neq 0.3$$
In discrete Hamiltonian solvers, Markov models, or cochain defect calculations, accumulating $\epsilon$-drift causes conservation laws to fail, resulting in false obstructions or invalid proofs.

### Sovereign Invariant: All Transition Amplitudes in $\mathbb{Q}$
Every transition probability, matrix coefficient, and residual mass is represented as an exact signed coprime rational fraction:
$$q = \sigma \frac{N}{D}, \quad \text{where } \sigma \in \{-1, +1\}, \; N, D \in \mathbb{N}_0, \; D > 0, \; \gcd(N, D) = 1$$

---

## 3. Stepwise GCD-Reduced Folding

When summing rational fractions, denominators can grow exponentially if not folded stepwise:
$$\frac{a_1}{b_1} + \frac{a_2}{b_2} = \frac{a_1 \cdot \frac{L}{b_1} + a_2 \cdot \frac{L}{b_2}}{L}, \quad \text{where } L = \operatorname{lcm}(b_1, b_2)$$
Each addition immediately reduces the result to canonical coprime form:
$$\gcd(|a_{\text{new}}|, b_{\text{new}}) = 1$$

### Wire and Storage Formatting
- **JSON/YAML:** Represented as coprime strings `"p/q"` (e.g. `"3/7"`, `"-1/4"`, `"0/1"`).
- **Wire Binary Tokens:** Encoded as structured binary atoms for sign, numerator, and denominator.
- **Floating point decimals are strictly prohibited** in stored state contracts.

---

## 4. Exact Vanishing Gates

In exact algebraic theories, a conservation law or zero-defect condition must be checked by exact identity:
```python
# CORRECT: Exact zero vanishing
assert residual_mass == 0, f"Expected vanishing mass, got {residual_mass}"

# DEFECT: Positive tolerance leaks non-zero defects into the kernel
if abs(residual_mass) < 1e-6:  # STRICTLY FORBIDDEN!
    ...
```

---

## 5. Check for Understanding

1. **Why are positive policy tolerances (`abs(val) < 1e-6`) forbidden in exact solvers?**  
   *Answer:* Tolerances hide structural leaks, broken symmetries, or missing boundary conditions, turning exact algebraic verification into an unreliable approximation.
2. **How are rationals represented across JSON and YAML manifests?**  
   *Answer:* As canonical coprime strings `"p/q"` where $q > 0$ and $\gcd(|p|, q) = 1$.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Supports exact arithmetic without floating point precision loss in finite discrete calculations.
2. **What it does not support:** Does not solve irrational or transcendental numbers exactly without symbolic algebra.
3. **Narrowest defensible claim:** Stepwise GCD reduction in $\mathbb{Q}$ provides exact rational arithmetic and vanishing checks without float drift.
4. **Next test needed:** Null-Totality SQL fences in Lesson 03.
