<!-- markdownlint-disable MD013 -->

# PO-000: Lean scope for the general-order short-time bound

AuthorityEffect: None. Written 2026-12-30. This is a work plan. It adds no Lean declaration and changes no claim status. Ledger rows E3-general and E4-general stay "written proof".

## Target

For a finite system with a time-independent Hamiltonian made of one- and two-site terms, full incident norm $g$, product initial state, and $F_e(t)=\rho_e(t)-\rho_a(t)\otimes\rho_b(t)$, let $m\ge1$ be the first index with $A_m=F_e^{(m)}(0)\ne0$. The written result (§5.8, Lemma 5.4 and Theorem 5.5) is
$$
\lVert F_e(t)\rVert_1\ \ge\ \frac{\lVert A_m\rVert_1}{m!}t^m-2^{m+2}(m+2)g^{m+1}t^{m+1}\qquad(t\ge0).
$$

Equivalently the remainder is $2(m+2)(2g)^{m+1}t^{m+1}$, as in ledger row E4-general.

## The proof as a chain

| Step | Written statement | Needs |
| --- | --- | --- |
| 1 | $\rho(t)=e^{-itH}\rho(0)e^{itH}$ is smooth and $\operatorname{Tr}(A\rho^{(j)}(t))=i^j\operatorname{Tr}(\operatorname{ad}_H^j(A)\rho(t))$ | matrix exponential calculus |
| 2 | $\lVert\operatorname{ad}_H^j(A_S)\rVert\le(2g)^j\,k(k+1)\cdots(k+j-1)\lVert A_S\rVert$ for $\lvert S\rvert=k$ | locality of terms, branch induction |
| 3 | $\lVert\rho_S^{(j)}(t)\rVert_1\le(2g)^j\,k(k+1)\cdots(k+j-1)$ | step 2, trace/operator duality in the attained direction, partial trace adjoint |
| 4 | $\lVert(\rho_a\otimes\rho_b)^{(j)}\rVert_1\le(2g)^j(j+1)!$ | Leibniz rule for $\otimes$, multiplicativity of the trace norm, binomial sum |
| 5 | $\lVert F_e^{(j)}(t)\rVert_1\le2^{j+1}(j+1)!\,g^j$ | steps 3 and 4, triangle inequality |
| 6 | $\lVert F_e(t)-P_{e,m}(t)\rVert_1\le2^{m+2}(m+2)g^{m+1}t^{m+1}$ | Taylor remainder in a normed space, step 5 uniform in time |
| 7 | $F_e(0)=0$ and $P_{e,m}(t)=A_mt^m/m!$ | product initial state, minimality of $m$ |
| 8 | the target | reverse triangle inequality |

Both marginals move with time. Step 4 is what makes this a bound on the complete residual and not only on the two-site state.

## What can be reused

| Existing declaration | Where | Use | Terms to match |
| --- | --- | --- | --- |
| `one_site_rising`, `two_site_rising`, `one_site_factor`, `two_site_factor` | `lean4/ShortTimeJets.lean` | constants in steps 2 and 3 for $k=1,2$ | natural numbers only; needs casts to the reals |
| `sum_of_two_equal_bounds`, `factorial_normalization`, `integral_remainder_normalization` | same | constants in steps 5 and 6 | same |
| `rowSum_le_two_g`, `rowOnSupport_le_two_incident` | `lean4/IncidentNormBridge.lean` | a model for counting terms that meet a site | natural-number strengths; step 2 needs the version for a support of any size, with real operator norms |
| `traceNorm`, `trace_operator_bound` | `Bell/QuantumTrace.lean` in ANA-011/003 | $\lvert\operatorname{Tr}(ZT)\rvert\le\lVert T\rVert\,\lVert Z\rVert_1$ for Hermitian $Z$ | spectral definition that carries a Hermitian proof; real part of the trace |
| `leftMarginal`, `rightMarginal`, `productMarginals`, `leftMarginal_density`, `leftMarginal_product` | `Bell/Separable.lean` in ANA-011/003 | the two marginals and the product retraction; step 7 | two factors; a many-site system needs a chosen split of the site set |

The two Bell modules are a different package, and the packages build separately. Reuse means copying the needed lemmas with their source recorded, or moving them to a shared module. Either is a decision for the slice that does the work.

`DoubleCommutatorEstimates.lean`, `SecondDerivBound.lean` and `DoubleCommutatorRate.lean` do not advance the general case. They treat scalar factors at first and second order and take the derivative bounds as hypotheses.

## Missing lemmas

Matrix and norm lemmas:

1. **Trace norm as a norm** on Hermitian matrices: triangle inequality, scaling, and definiteness, so that steps 5 to 8 can use it as a normed-space norm.
2. **Attained duality:** for Hermitian $Z$ there is a Hermitian $W$ with $\lVert W\rVert\le1$ and $\operatorname{Tr}(ZW)=\lVert Z\rVert_1$. The existing declaration gives only the upper direction. This one yields item 1 as a supremum of linear maps.
3. **Partial trace adjoint:** $\operatorname{Tr}(A\operatorname{Tr}_{S^c}\rho)=\operatorname{Tr}((A\otimes I)\rho)$, with $\lVert A\otimes I\rVert\le\lVert A\rVert$, for a split of a finite site set.
4. **Multiplicativity:** $\lVert X\otimes Y\rVert_1\le\lVert X\rVert_1\lVert Y\rVert_1$. The upper bound is enough.
5. **Commutator bound:** $\lVert[h,A]\rVert\le2\lVert h\rVert\lVert A\rVert$.

Locality:

6. **Disjoint supports commute,** so only terms meeting the current support survive in $[H,A]$.
7. **Support growth:** a two-site term that meets a support of size $r$ leaves a support of size at most $r+1$.
8. **Branch bound:** a finite sum of supported operators, each with its own support, with total norm $N$ and support sizes at most $r$, becomes one with total norm at most $2rgN$ and support sizes at most $r+1$. Induction on $j$ gives step 2. The induction must run over the list of branches, because the full commutator need not have a small support.

Calculus:

9. **Derivatives of the evolution:** $\frac{d}{dt}e^{-itH}\rho e^{itH}=-i[H,\rho(t)]$ and its iterate.
10. **Leibniz rule** for the bilinear map $\otimes$, and $\sum_{l}\binom jl\,l!\,(j-l)!=(j+1)!$.
11. **Taylor remainder** for a function into a finite-dimensional real normed space with a uniform bound on derivative $m+1$. The pinned Mathlib should be searched first for a mean-value form that applies. That search has not been done.

## Suggested order

Items 5 to 8 form the first slice. They are algebraic, need no time derivative and no trace norm, and contain the only induction. Items 1 to 4 are the second slice and apply to any later trace-norm result. Items 9 to 11 with the assembly are the third.

A useful intermediate theorem takes the uniform bound of step 5 as a hypothesis and proves steps 6 to 8. It would check the remainder constant for every $m$ early. It must be reported as conditional on that hypothesis.

## Boundary between kinds of evidence

| Layer | What it covers now |
| --- | --- |
| Written proof | every order $m$, all finite systems meeting the hypotheses (§5.8) |
| Finite replays | `code/tests/test_short_time_jets.py` and the exact rational jets of §6.5, on selected small systems and orders |
| Checked Lean | natural-number identities for the constants at every order. No matrix, norm, evolution, derivative or Taylor statement |
| Not covered by any layer | time-dependent Hamiltonians, unbounded terms, infinite volume, and an effective search for $m$ |

A counterexample guards one tempting shortcut. If $F_e'(0)=0$, the first-order bound gives no positive lower bound at any time, while the residual can still be nonzero at second order. The general statement therefore cannot be obtained from the checked first-order constants alone.
