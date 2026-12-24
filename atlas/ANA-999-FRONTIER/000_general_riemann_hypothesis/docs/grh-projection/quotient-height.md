# Can the omitted rows pay their own height cost?

## Result

For the intrinsic quotient with its induced metric, a uniform bound on its forward height does not follow from the visible-row certificates, small codimension, or even the existence of an integral unimodular full frame with short reference vectors. A single prime suffices to make the quotient height arbitrarily large while the full volume ratio is identically one. This tests the proposed method of separating the contributions. The examples are rational linear maps, outside the automorphic data of the compact proof.

The proof under study is [lsernau/grh-lean at 72fead10](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact). The relevant distinction in Carroll's [Proposition 7.4.7-B](https://github.com/dbccpage/omega_codex/blob/bea9c590f5db92619871566a8fdab5bd5b2dd302/atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md#L2789-L2804) is that the quantities realized together can satisfy a constraint that is lost when they are bounded separately. Its coupled example motivates the test here.

## An obstruction at one fixed prime

Use the identity as the reference lift. Fix a positive integer t, and at the embeddings over 5 take the lift whose columns are (t,1) and (−1,0). At other primes take the identity. The source space and its reference basis are fixed. Keep the first basis vector. At 5 the twisted Gram matrix is

    [ t²+1   −t ]
    [  −t     1 ].

Its determinant is one. The squared volume of the visible vector is M = t²+1. The squared volume on the one-dimensional metric quotient is its Schur complement 1 − t²/M = 1/M. Both reference squared volumes are one. Even the omitted raw vector has squared length one under either lift. At every prime the two columns of the relevant lift form an integral unimodular basis. In particular the visible family has reference V = 0 and needs no local recombination loss. Adjoining identity directions and declaring them visible gives any d ≥ 2 with k = 1. For d ≥ b²/4 this includes the stipulated codimension range.

If s is the 5-adic order of M, the quotient family has least possible bound s log 5 in the pinned definition of HeightLe. An upper certificate takes the global scalar H = 1, local allowance s log 5 at 5, and zero elsewhere. The inverse family has a certificate of cost −s log 5 by the same witness with negative allowance. The product is 1, so subadditivity and the product formula force the matching lower bound. The full volume ratio has height exactly zero.

The choices t₀ = 2 and tⱼ₊₁ = tⱼ + (tⱼ²+1) ensure 5^(j+1) divides tⱼ²+1. Indeed tⱼ stays 2 modulo 5 and M(t+M(t)) = M(t)(1+2t+M(t)), whose second factor is divisible by 5. Thus no finite B determined only by the proposed abstract budgets bounds this independent quotient contribution. V, the index loss, k, the reference frame and the full volume ratio stay fixed throughout. A separate exact check also keeps the twisted lift fixed and varies the visible line, allowing its reference V to vary.

The source defines HeightLe using a single scalar for all places. Its bounds may be negative. [Height definition and product formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L19-L66)

## A local inequality that allows cancellation

Let g₁ and gᵢ denote the nonzero Gram determinants of the visible rows under the reference and twisted lifts. The latter is indexed by the prime-adic embedding i. Let Zᵢ denote the full squared-volume ratio. Equip the quotient by the visible rows with the quotient of each pullback metric. The two Schur determinant identities, in the same extension of the visible basis, give its ratio Qᵢ = Zᵢ g₁ / gᵢ. This scalar does not depend on the extension.

The reference certificate yields |σg₁| ≤ exp(V) at every complex automorphism σ. At a prime p the visible index certificate supplies matrices for the embedding and its conjugate. Integral pairings bound the determinant of the recombined visible Gram matrix by one. Both change-of-frame determinant losses are at most eₚ in logarithms, giving log |i(gᵢ)|ₚ ≤ 2eₚ. This is the finite-place determinant calculation restricted to the visible rows. It requires the integral pairing used by the source. [All-conjugates estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L205-L225) · [Local matrices and pairing](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L133-L149) · [Integral pairing for the arithmetic rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L46-L58)

Define cᵢ = 2eₚ − log |i(gᵢ)|ₚ. A sufficient local statement, for some nonnegative βₚ, is

    log |i(Qᵢ)|ₚ ≤ cᵢ + k βₚ     for every i over p,
    ∑_{p<M} βₚ ≤ B              for all sufficiently large M.

Multiplying before taking the height gives log |i(g₁ Zᵢ)|ₚ ≤ 2eₚ + kβₚ. The single global witness H = g₁ now gives HeightLe(V+2δ+kB, Z). For B ≤ b²L/4 and k ≤ 4d/b², this proves exactly the forward bound consumed by Theorem C. In the example cᵢ equals s log 5 at 5 and absorbs the entire quotient denominator, so βₚ = 0 works. This is a sufficient test with one specified global scalar. Establishing the local inequality from an independent arithmetic input remains the problem.

The filling theorem supplies a rank estimate for translates. The fit-twist denominator estimate applies to named lift images and rank-one test spaces. The Hecke determinant transfer compares full good spaces. Their statements supply no bound on the unpaid quotient denominator for the subspace selected in the upper construction. A bound on that determinant from a tested quotient lattice, or a different selection of the visible subspace together with an appropriate local bound, would address this gap. The counterexample does not rule out such a selection. [Filling](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L16-L31) · [Fit twists](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L251-L266) · [Hecke transfer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodFormTransfer.lean#L91-L100)

## What can be proved on the arithmetic side

In the full-rank case n=d, the ratio Q is identically one. The local inequality holds with every βₚ=0 because cᵢ≥0. Consequently the visible Gram determinant alone supplies the forward bound V+2δ. The written argument uses the local pairing calculation on the given rows, with no auxiliary completion. The dimension estimate only guarantees this case when its permitted deficiency is less than one, or if full rank is proved by another argument.

There is also a numerical test for a Selmer approach at positive codimension. Distinguish k, the number of omitted rows, from K = D.k, the source rank. For each lift j, IsFitFamily supplies local numbers γₚⱼ with finite prime sums bounded by B₀ = budget/(mK). A tested determinant on a space of dimension k has a log allowance k r γₚⱼ under the appropriate DenominatorLe hypothesis, where r = D.r. If the remaining local loss after cᵢ were bounded by k r ∑ⱼ γₚⱼ for all embeddings i, its total per omitted direction would be at most

    m r B₀ = (r/K) budget.

This fits below b²L/4 for the large-x data used in the prime estimate. Indeed L=(log b) budget, r+1=K+m, r≥x⁵ and m≤2√x, so r/K≤2 eventually, while b² log b/4 grows without bound. Thus even paying this cost once at every lift would preserve the estimate. The missing assertion is that the omitted space admits those tested determinants, with the required direction of the inequality and all normalization factors accounted for. The existing DenominatorLe conclusion quantifies families of size equal to the dimension of its specified space. A bound for that dimension's determinants does not give a bound for every principal minor of smaller size. [DenominatorLe and its test hypotheses](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L46-L54) · [Use on a lift image](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean#L101-L117) · [Scales](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L88-L103)

## Verification

The [standalone Lean proof](../../../../fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean) compiled with Lean 4.35.0 and 4.34.1. The unbounded divisibility statement and unit full Gram determinant were checked, with only propext, Classical.choice and Quot.sound reported. The [rational replay](../../code/python/grh_projection/check_quotient.py) checked 12 recurrence instances and 128 fixed-lift cases using exact arithmetic. The height deductions above are written proofs. No replacement arithmetic lemma was built into the GRH project and no proof-size reduction was measured.

Fugu Ultra v2.0 reviewed the source and supplied the unimodular Gram obstruction with a constant twist across all primes. The single-prime construction, formal divisibility check and local inequality above make the cancellation explicit at each embedding.
