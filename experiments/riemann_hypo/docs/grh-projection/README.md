# Primitive differences and the GRH square-root estimate

AuthorityEffect: None.

The question is whether the lift and recovery rules of the Minimal Symbol System can account for the factor `1/m` in the compact Dirichlet GRH estimate. The signed comparison below identifies the cost of missing dimensions. The shear example shows how an omitted direction can acquire an arbitrarily large denominator even when the full determinant stays one. An arithmetic estimate for the actual lift family remains open in these notes, while the localized seesaw endgame positivity (`0 <= D.dirCost`, `0 <= D.mainHeight`) and the conditional congruence-progression bridge have now been formalized on explicit `Terms` in Core Lean `v4.33.0`.

| Study | What can be checked |
| --- | --- |
| [Shared covolume](candidate-lemma.md) | Rearrange two bounds on the same family and track the sign of the missing-rank term. |
| [Quotient height](quotient-height.md) | A unimodular integral shear gives an unbounded power of five in the visible Gram determinant. A local inequality states what would suffice for the omitted directions. |
| [Auxiliary primes](auxiliary-primes.md) | A zero-density estimate restricts how many primes can satisfy a fixed-prime bound in the presence of a zero, and a conditional global `IsPolar` bridge characterizes the direct congruence-progression mean alongside four structural obstructions. |
| [Paragraph compression & Lean package](paragraph_compression/README.md) | Hermetic Core Lean `v4.33.0` formalization (`SeesawEndgameCompression.lean`, `CongruenceProgressionCompression.lean`, `ParagraphCompressionAll.lean`), non-mutating `grh-compact` Route 1A patch audit (`49,372 -> 49,367`), and exact rational receipt [`endgame-and-congruence-checks.json`](receipts/endgame-and-congruence-checks.json). |
| [Free-model prompt DAG](paragraph_compression/FREE_MODEL_PROMPT_DAG.md) | Self-contained DAG and repo-free prompts (`N1`–`N7`) for advancing the remaining open compression and analytic bottlenecks across free frontier web models with local deterministic verification. |

The comparison uses the compact GRH source at `72fead102f66` (frozen locally at Git tree `6d1a5e54c90781060c3af73ccf28e1ff3e733569`) and the repository's S(n) and MSS material at `bea9c590f5db`. Astra 6.2 max and Fugu Ultra v2.0 contributed candidate lemmas and counterexamples. The manifest pins the four upstream files used for the covolume calculation. The experiment also includes a separately scored compact edition. [Source hashes](sources.json) · [Comparison of editions](../grh-compression.md) · [S(n) and MSS sources](https://github.com/dbccpage/omega_codex/tree/bea9c590f5db92619871566a8fdab5bd5b2dd302/atlas/archive/000_genesis/002_sn_mssn)

## The covolume comparison

The square-root saving has a precise quantitative interface. Put `ell=log(b)`, `budget=f*a*ell^3`, `m>=sqrt(x)`, `T=#tops` and `K=#thick`. The two bounds on the same covolume yield

    m*remainder <= ell^2*budget.

The exact weighted prime readout is

    remainder = a*(K*(R_N(x)-R_N(x1)) + T*R_1(x1)).

Dividing by `m*a*K`, using `f=phi(N)*T` and `T/K<=ell`, gives a main error at most `phi(N)*ell^6/m`. An independent analytic window controls the remaining `x1` terms. The covolume comparison must be applied to the same data after that window adjusts `x1`. The eventual constant absorption holds with the arithmetic parameters fixed. With `ell=x^epsilon` the result is eventually `R_N(x)<=x^(8*epsilon-1/2)`. This is a one-sided estimate for the particular weighted non-split prime sum. The passage to all Dirichlet characters uses further arithmetic and analytic lemmas. [Covolume and normalization in the source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L167)

The essential amplification is that the same remainder occurs `m` times while the controlled cost has no extra factor `m`. The finite recovery rule `r(u(a))=a` leaves norms, denominators and index growth unconstrained. Primitive decomposition alone leaves prime identification and character weights unconstrained. A derivation from primitive differences must supply these quantitative bridges on explicit terms.

One candidate reduces a particular obligation — and its localized positivity bridge is now established on `AdmissibleData` terms. Let `d>0` be the row dimension, `0<n<=d` the size of an independent family, `H` its common main height, `R` the remainder, `L=ell*budget` and `delta` the index witness. The existing comparisons give

    d*(H-3*L) <= n*(H-m*R+L) + 2*delta.

Rearrange before bounding the missing rank to obtain

    n*m*R <= (n+3*d)*L + 2*delta - (d-n)*H.

This formulation requires a lower bound on `H` (`0 <= H`) rather than a crude bound on the absolute value of `R`. In [`SeesawEndgameCompression.lean`](paragraph_compression/SeesawEndgameCompression.lean), `dirCost_nonneg` and `mainHeight_nonneg` establish `0 <= D.dirCost` and `0 <= D.mainHeight` unconditionally from `AdmissibleEndgameData` terms (`primeSum <= y * logB <= 20 * y * logB <= jetSize`), and `star_inequality_without_crude` removes `Data.abs_mainHeight_add_remainder_le` (`ShortAndEnough.lean:14`, single caller in `New/Main.lean:10`) and `have crude` (`New/Main.lean:9-12`). In the non-mutating scratch audit ([`check_endgame_and_congruence.py`](paragraph_compression/check_endgame_and_congruence.py), [`endgame-and-congruence-checks.json`](receipts/endgame-and-congruence-checks.json)), this localized Route 1A replacement lowers the 100-column contest score from `49,372` to `49,367` (`score_delta = -5`, `0` refusals, `0` flags) while keeping on-disk `lean4/grh-compact/src` frozen. By contrast, forcing full rank `n = d` (Route 1B) is structurally obstructed by an explicit `IsSpread` hyperplane saturation countermodel (`isSpread_hyperplane_countermodel`, spanning rank `d - 1 < d` whenever `eta >= 1/(2*d)`), column-translate `IndexLe` budget overflow (`full_rank_translate_index_blowup`), and the `5^(n+1)` Schur-complement denominator loss (`QuotientShear.lean`). [Exact boundary check](receipts/astra-primitive-lemma-check.json) · [Endgame & congruence receipt](receipts/endgame-and-congruence-checks.json)

A second target is a shared determinant certificate. Match the protected primitive contributions before bounding their difference. Construct specified integer minors or equivalent arithmetic objects whose valuations pay the total unmatched denominator cost across all `m` lifts. Bound their sizes independently. Showing that each lift's denominator divides the same integer separately is insufficient because the total charge can still grow by `m`. A useful certificate would control the sum over all lifts by one capacity bound. Constructing this certificate for the actual theta-lift family remains open.

A third target isolates the coverage needed by `Data.enough_forms`. For the actual translated row subspaces `W_s`, let `P_s` be their orthogonal projectors. If probability weights give `sum_s mu_s*P_s >= alpha*I`, then greedy addition of `J` subspaces leaves at most `d*(1-alpha)^J` missing dimensions. To replace the existing argument, establish this certificate for the actual arithmetic subspaces, with `(1-alpha)^J<=4/b^2` and `J*dim(Column)<=5*d*log(1+b^2)`. The argument uses that trace of a positive contraction is at most its rank. Establishing quantitative coverage from primitive differences remains an open theorem. [Example with small directional coverage](receipts/astra-projector-check.json)

Fugu independently derives the same cancellation formula and gives saturation examples showing that its rank and index costs are sharp under those stated terms. I checked 35 exact examples. It proposes a bound on Gram determinant relative to the product of vector lengths as a quantitative replacement for qualitative primitive independence. That bound is sufficient in a matched metric setup, but stronger than the source may require. Its continuation withdraws a claim of minimality. It also formulates a pointwise lower bound at embeddings, whereas the source needs a lower bound on an all-conjugates upper envelope. That distinction must be repaired in any formal replacement. [Sharpness checks](receipts/fugu-sharpness-check.json)

The counterexamples narrow the claim. Primitive cycles on 16 letters, with those using 8 letters removed, give nonnegative primitive multiplicities and

    Z(s) = (1-8*16^(-s))/(1-16*16^(-s)).

This has a zero at `3/4` and value `3/7` at `1/4`, even though the primitive records admit exact recovery and a cost-preserving reversal. Its smoothed error is positive of order `X^(-1/4)`. I executed the primitive-count and geometric-sum identities for degrees 1 through 13 using exact rational arithmetic. A separate two-dimensional example has exact recovery and full rank, while its directional projector coverage is `1/1025`. These examples concern abstract systems. They show which extra hypotheses the arithmetic bridge must establish. [Primitive-cycle checks](receipts/astra-necklace-checks.json) · [Projector checks](receipts/astra-projector-check.json)

Nemotron's first response contains a false cancellation lemma. `M=0, R=1, U=-2, L=0` and all three error terms zero satisfy its hypotheses while violating its conclusion. The corrected ordered-field lemma needs the lower and upper estimates in the indicated order. [Rational counterexample](../../code/python/grh_projection/check_primitive.py) · [Corrected scalar lemma](candidate-lemma.md)

## Five-Field Summary of Formalized Endgame & Congruence Claims

- **Statement**: Route 1A (`0 <= D.dirCost` and `0 <= D.mainHeight`) eliminates `Data.abs_mainHeight_add_remainder_le` and `have crude` in `star_inequality`; Route 1B (`n = d`) is obstructed; and on congruence progressions `p^j == 1 (mod M)` (`j` odd), global `PolarLandau.IsPolar` establishes conditional `ZeroFreeTwist`-free nonvanishing across all `M >= 1` while four structural obstructions block unconditional derivation without varying CM `K = Q(sqrt(-d))` (`d` not dividing `M`).
- **Holds On (Terms)**: `GRH.SeesawEndgame.Terms` (`AdmissibleEndgameData.supplies_terms`, `holds_on`) and `GRH.CongruenceProgression.Terms` (`DyadicMeanSpec.supplies_terms`, `holds_on`) in Core Lean `v4.33.0` (`import Init` only, foundational declarations inside `{propext, Classical.choice, Quot.sound}`).
- **Discharges / Extends**: Discharges the localized `0 <= mainHeight` obligation noted above and upgrades [`auxiliary-primes.md`](auxiliary-primes.md) to all `M >= 1` and global `IsPolar` on `Re s > 0`, while preserving frozen `lean4/grh-compact/src` (`6d1a5e54c90781060c3af73ccf28e1ff3e733569`).
- **Counterexamples / Excluded Scope**: `countermodel:` `isSpread_hyperplane_countermodel` (`eta >= 1/(2*d)`, rank `d - 1 < d`), `full_rank_translate_index_blowup`, and `QuotientShear` (`5^(n+1)`) `obstructs:` full-rank `n = d` and subspace restriction; `conductor_dvd_modulus_kills_localAsk`, `shimura_taniyama_ordinary_of_split` (slopes `{0, 1} != 1/2`), `fixed_cm_prime_congruence_obstruction`, `dyadic_sign_reversal_counterexample`, `threshold_cardinality_shortfall`, and `finite_twist_average_negative_pole` `obstructs:` unconditional `ZeroFreeTwist` removal without a varying ramified CM field or a new non-CM bound.
- **Lean / Python / Receipt Pointers**: [`paragraph_compression/SeesawEndgameCompression.lean`](paragraph_compression/SeesawEndgameCompression.lean), [`paragraph_compression/CongruenceProgressionCompression.lean`](paragraph_compression/CongruenceProgressionCompression.lean), [`paragraph_compression/ParagraphCompressionAll.lean`](paragraph_compression/ParagraphCompressionAll.lean), [`paragraph_compression/check_endgame_and_congruence.py`](paragraph_compression/check_endgame_and_congruence.py), and [`receipts/endgame-and-congruence-checks.json`](receipts/endgame-and-congruence-checks.json).

## Reproduce the checks

From the repository root, run the Python 3 standard-library verifiers and the hermetic Core Lean `v4.33.0` Lake build (`QuotientShear.lean` in `fm/lean` was originally checked under Lean `4.35.0` and its integer recurrence is also mechanized in [`DualAccountAmplification.lean`](paragraph_compression/DualAccountAmplification.lean) under Lean `v4.33.0`):

```sh
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_primitive.py
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_quotient.py
python3 -B experiments/riemann_hypo/code/python/grh_projection/check_average.py
python3 -B experiments/riemann_hypo/docs/grh-projection/paragraph_compression/check_dual_amplification.py
python3 -B experiments/riemann_hypo/docs/grh-projection/paragraph_compression/check_endgame_and_congruence.py
lake --dir experiments/riemann_hypo/docs/grh-projection/paragraph_compression build
```

The Lean `QuotientShear` module establishes that the full Gram determinant is one and the visible Gram determinant at step `n` is divisible by `5^(n+1)`. The Python runs check the finite examples, exact rational enclosures, and non-mutating `grh-compact` score audit. [Standalone Lean proof](../../../../fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean) · [Paragraph compression study](paragraph_compression/README.md)
