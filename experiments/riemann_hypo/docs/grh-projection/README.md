# Primitive differences and the GRH square-root estimate

The question is whether the lift and recovery rules of the Minimal Symbol System can account for the factor `1/m` in the compact Dirichlet GRH estimate. The signed comparison below identifies the cost of missing dimensions. The shear example shows how an omitted direction can acquire an arbitrarily large denominator even when the full determinant stays one. An arithmetic estimate for the actual lift family remains open in these notes.

| Study | What can be checked |
| --- | --- |
| [Shared covolume](candidate-lemma.md) | Rearrange two bounds on the same family and track the sign of the missing-rank term. |
| [Quotient height](quotient-height.md) | A unimodular integral shear gives an unbounded power of five in the visible Gram determinant. A local inequality states what would suffice for the omitted directions. |
| [Auxiliary primes](auxiliary-primes.md) | A zero-density estimate restricts how many primes can satisfy a fixed-prime bound in the presence of a zero. A finite character average can be replayed coefficient by coefficient. |

The comparison uses the compact GRH source at `72fead102f66` and the repository's S(n) and MSS material at `bea9c590f5db`. Astra 6.2 max and Fugu Ultra v2.0 contributed candidate lemmas and counterexamples. The manifest pins the four upstream files used for the covolume calculation. The experiment also includes a separately scored compact edition. [Source hashes](sources.json) · [Comparison of editions](../grh-compression.md) · [S(n) and MSS sources](https://github.com/dbccpage/omega_codex/tree/bea9c590f5db92619871566a8fdab5bd5b2dd302/atlas/archive/000_genesis/002_sn_mssn)

## The covolume comparison

The square-root saving has a precise quantitative interface. Put ell=log(b), budget=f*a*ell^3, m>=sqrt(x), T=#tops and K=#thick. The two bounds on the same covolume yield

    m*remainder <= ell^2*budget.

The exact weighted prime readout is

    remainder = a*(K*(R_N(x)-R_N(x1)) + T*R_1(x1)).

Dividing by m*a*K, using f=phi(N)*T and T/K<=ell, gives a main error at most phi(N)*ell^6/m. An independent analytic window controls the remaining x1 terms. The covolume comparison must be applied to the same data after that window adjusts x1. The eventual constant absorption holds with the arithmetic parameters fixed. With ell=x^epsilon the result is eventually R_N(x)<=x^(8*epsilon-1/2). This is a one-sided estimate for the particular weighted non-split prime sum. The passage to all Dirichlet characters uses further arithmetic and analytic lemmas. [Covolume and normalization in the source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L167)

The essential amplification is that the same remainder occurs m times while the controlled cost has no extra factor m. The finite recovery rule r(u(a))=a leaves norms, denominators and index growth unconstrained. Primitive decomposition alone leaves prime identification and character weights unconstrained. A proof from primitive differences must supply these quantitative bridges.

One candidate reduces a particular proof obligation. Let d>0 be the row dimension, 0<n<=d the size of an independent family, H its common main height, R the remainder, L=ell*budget and delta the index witness. The existing comparisons imply

    d*(H-3*L) <= n*(H-m*R+L) + 2*delta.

Rearrange before bounding the missing rank to obtain

    n*m*R <= (n+3*d)*L + 2*delta - (d-n)*H.

This formulation requires a bound on the negative part of H. It avoids needing a crude bound on the absolute value of R in this last comparison. Astra gives constants sufficient to recover the original estimate on the admissible scales. The source's `abs_mainHeight_add_remainder_le` has a single caller in `New/Main.lean`. A direct bound on H could remove that use. The net source score and the reachable declaration reduction have not been measured. Other analytic lemmas still use bounds on the arithmetic weights. [Exact boundary check](receipts/astra-primitive-lemma-check.json)

A second target is a shared determinant certificate. Match the protected primitive contributions before bounding their difference. Construct specified integer minors or equivalent arithmetic objects whose valuations pay the total unmatched denominator cost across all m lifts. Bound their sizes independently. Showing that each lift's denominator divides the same integer separately is insufficient because the total charge can still grow by m. A useful certificate would control the sum over all lifts by one capacity bound. Constructing this certificate for the actual theta-lift family remains open.

A third target isolates the coverage needed by `Data.enough_forms`. For the actual translated row subspaces W_s, let P_s be their orthogonal projectors. If probability weights give sum_s mu_s*P_s >= alpha*I, then greedy addition of J subspaces leaves at most d*(1-alpha)^J missing dimensions. To replace the existing argument, establish this certificate for the actual arithmetic subspaces, with (1-alpha)^J<=4/b^2 and J*dim(Column)<=5*d*log(1+b^2). The argument uses that trace of a positive contraction is at most its rank. Establishing quantitative coverage from primitive differences is the missing theorem. [Example with small directional coverage](receipts/astra-projector-check.json)

Fugu independently derives the same cancellation formula and gives saturation examples showing that its rank and index costs are sharp under those stated assumptions. I checked 35 exact examples. It proposes a bound on Gram determinant relative to the product of vector lengths as a quantitative replacement for qualitative primitive independence. That bound is sufficient in a matched metric setup, but stronger than the source may require. Its continuation correctly withdraws a claim of minimality. It also formulates a pointwise lower bound at embeddings, whereas the source needs a lower bound on an all-conjugates upper envelope. That distinction must be repaired in any formal replacement. [Sharpness checks](receipts/fugu-sharpness-check.json)

The counterexamples narrow the claim. Primitive cycles on 16 letters, with those using only 8 letters removed, give nonnegative primitive multiplicities and

    Z(s) = (1-8*16^(-s))/(1-16*16^(-s)).

This has a zero at 3/4 and value 3/7 at 1/4, even though the primitive records admit exact recovery and a cost-preserving reversal. Its smoothed error is positive of order X^(-1/4). I executed the primitive-count and geometric-sum identities for degrees 1 through 13 using exact rational arithmetic. A separate two-dimensional example has exact recovery and full rank, while its directional projector coverage is only 1/1025. These examples concern abstract systems. They show which extra hypotheses the arithmetic bridge must establish. [Primitive-cycle checks](receipts/astra-necklace-checks.json) · [Projector checks](receipts/astra-projector-check.json)

Nemotron's first response contains a false cancellation lemma. M=0, R=1, U=-2, L=0 and all three error terms zero satisfy its assumptions while violating its conclusion. The corrected ordered-field lemma needs the lower and upper estimates in the indicated order. [Rational counterexample](../../code/python/grh_projection/check_primitive.py) · [Corrected scalar lemma](candidate-lemma.md)

The models have generated possible ways to shorten the comparison. An arithmetic instantiation, a Lean proof, and a measured reduction of the complete dependency closure are required to establish an actual compression. The existing analytic window and all-character deduction remain explicit proof obligations for any replacement route.

## Reproduce the checks

From the repository root, run the three Python 3 standard-library programs and the standalone Lean proof. Lean 4.35.0 is the toolchain used for the standalone check.

```sh
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_primitive.py
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_quotient.py
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_average.py
lean +leanprover/lean4:v4.35.0 fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean
```

The Lean module proves the full Gram determinant is one and the visible Gram determinant at step `n` is divisible by `5^(n+1)`. The Python runs check the finite examples and normalization. The height and zero-density deductions are written arguments. [Standalone Lean proof](../../../../fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean)
