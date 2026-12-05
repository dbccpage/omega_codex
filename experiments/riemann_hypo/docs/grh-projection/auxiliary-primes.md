# Auxiliary-prime thinning and the projection that survives averaging

AuthorityEffect: None.

## A zero imposes a counting bound on the good primes

Fix `M=18480q`, its admissible reduced class `a=M/2-1`, and `1/2<β<1`. Let `Aβ` consist of primes `d≡a mod M` for which `R(d,M,x)≤x^(β-1)` for every sufficiently large `x`. Write `Aβ(X)` for their count. The threshold in `x` may depend on `d`.

Suppose an untwisted character modulo `M` has a zero `ρ` with `β<Re ρ<1`. Choose `β≤γ<Re ρ` and put `T=|Im ρ|`. Every `d` in `Aβ` is exceptional for at least one twisted character in `Re s≥γ, |Im s|≤T`. Indeed, if all twists are zero-free there, their orders vanish at `ρ` and at all real points between `γ` and `1`. The untwisted orders are nonnegative, and their sum at `ρ` is positive. The real residues are nonnegative in `(γ,1)` and there are no poles at real points `≥1`. The fixed-`d` prime estimate with exponent `β` also holds with exponent `γ` for `x≥1`. Landau's lemma then forces the nonzero residue at `ρ` to vanish.

In the pinned zero-density theorem take `η=(γ-1/2)/9`. Summing over the finitely many characters gives

    Aβ(X) ≪_{M,γ,T} X^(1-(γ-1/2)/18).

A dyadic decomposition bounds the reciprocal sum over the exceptional set by a tail of a convergent geometric series. This establishes the reciprocal-divergence criterion for this set of auxiliary primes. It also gives a stronger counting test: write `h` for the limsup of `log(1+Aβ(X))/log X`. If `h≥1-(β-1/2)/18` there is no zero with real part strictly above `β`. The equality case follows by choosing `γ` strictly between `β` and the hypothetical real part. More generally every such zero must satisfy `Re ρ≤1/2+18(1-h)`. The residues and the flower refer to the open strip. No estimate at the endpoint `Re ρ=β` is claimed.

For example, growth comparable to `X/(log X)²` suffices although its reciprocal-prime sum converges. This condition is required solely of primes with a fixed-`d` eventual bound. Choosing `d` anew for each observation scale does not establish it.

[Zero density for one character](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L142-L149) · [Union over characters and nonsummability in the existing proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L189-L206) · [Landau and fixed-prime use](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L23-L36)

## A direct averaging attempt

Try averaging over the entire admissible prime class, where the quadratic signs are explicitly available. For fixed `x≥1` use the reverse difference `R(d,M,x)-R(d,M,2x)` so that the unknown `d`-dependent constant cancels. Define `wₓ(n)=max(1/n-1/x,0)` and let `G(x)` be the limit of the arithmetic mean of this difference over primes `d≤Y` in the class as `Y→∞`. For `M=18480q` (and, as upgraded below, as a standalone progression functional for every modulus `M ≥ 1`) the exact expression is

    G(x) = log(2)/φ(M) - (S(2x)-S(x)),
    S(x) = ∑_{p^j ≡ 1 (mod M), j odd} log(p) wₓ(p^j).

To see this, for fixed `x` the sum has finitely many prime powers. A contributing prime `p` is odd and coprime to `M`. The exceptional choice `d=p` has limiting proportion zero. For `d≡7 mod 8`, quadratic reciprocity gives `(p/d)=(-d/p)`. Conditional on `d≡a mod M`, the prime number theorem in fixed reduced residue classes gives every nonzero residue of `d mod p` the same frequency, by CRT. The mean of `1-(p/d)^j` is therefore one for odd `j` and zero for even `j`. This uses no uniform prime number theorem as the modulus varies, and it takes the `d` limit at fixed `x`.

The `j=1` term is the weighted count of primes `p≡1 mod M`. All odd higher powers combined contribute `O(x^(-2/3) log²(2x))` to the dyadic difference, because each kernel difference is at most `1/(2x)` and the prime powers with `j≥3` have count `O(x^(1/3) log(2x))`. A fixed compatible subprogression changes the cancellation at the finitely many additional prime divisors of its modulus; their contributions are `O(log(2x)/x)` with modulus fixed.

There is an independent spectral test. Write `A(s)=∑_{p^j ≡ 1 (mod M), j odd} log(p)/p^(js)`. For `Re s>1`,

    ∫₁^∞ G(x)x^(-s) dx = log(2)/(φ(M)(s-1)) - K(s) A(s),
    K(s)=(2^(s-1)-1)/(s(s-1)).

The transform of `wₓ(n)` is `n^(-s)/(s(s-1))`, and for every modulus `M ≥ 1`, every prime power `n = p^j ≥ 2` satisfies `n/2 ≥ 1`, so both `w_{2x}(n)` and `w_x(n)` vanish identically on `(0, 1]` and `S(2x) - S(x)` is supported on `(1, ∞)` (including `n = 2` at `M = 1, 2`). Character orthogonality gives the meromorphic continuation

    A(s) = (1/φ(M)) ∑χ [-(L′/L)(s,χ) + (L′/L)(2s,χ²)].

The second term evaluates the logarithmic derivative at `2s`, with no derivative of the composition. It is analytic for `Re s>1/2`, and on the full right half-plane `Re s > 0` its rewrite through `entireL` (`E_{χ²}(2s)`) plus `-1/(2s-1)` for real characters `χ²=1` has **at most first-order poles** (residue `m/2` at any zero of `E_{χ²}(2s)` of multiplicity `m ≥ 1`, and residue `-1/2` from `-1/(2s-1)` at `s = 1/2`). The pole at `1` cancels in the transform of `G`. At a zero `ρ` in `{Re ρ > 1/2, ρ ≠ 1}` (where `Re(2ρ) > 1` so `ord_{2ρ} E_{χ²} = 0`), the residue is

    K(ρ)/φ(M) · ∑χ ordρ L(·,χ).

The multiplier is nonzero there and positive on the real interval `(1/2,1)`. Thus the mean retains every untwisted zero, including a zero belonging to just one character.

Consequently, on terms supplying `G(x)≤x^(β-1)` eventually for a fixed `β > 1/2`, the upstream global `PolarLandau.IsPolar` declaration (`0 < ρ.re`) **applies directly** to `v ↦ G(M, exp v)` without modifying `PolarLandau.lean`: all singularities on `Re s > 0` are simple poles, all real residues on `(β, ∞)` are nonnegative (`0` at `s ≥ 1`), and `IsPolar.landau` forces `r_G(ρ) = 0` for every `ρ` with `Re ρ > β` (a negative simple-pole residue at a real singularity is excluded for a nonnegative tail approached from the right). Because `K(ρ) ≠ 0` on `β < Re ρ < 1`, this yields `ord_ρ E_χ = 0` for all `χ mod M` with zero `ZeroFreeTwist.lean` imports.

This mean bound is a distinct sufficient input on explicit terms. A mean over `d` alone does not establish that many individual `d` satisfy a bound for all large `x`, and conversely, as recorded below, establishing `G(M, x) ≤ x^(β-1)` unconditionally without `K = ℚ(√-d)` (`d ∤ M`) faces four separated structural obstructions.

[Prime weights, centering, and residue](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L23-L39) · [Landau's sign hypothesis](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L85-L90)

## Formalized Conditional Bridge & Four Structural Obstructions (`CongruenceProgressionCompression.lean`)

### Five-Field Claim Block — Congruence-Progression `IsPolar` Bridge and CM Producer Obstructions

- **Statement**: For all `M ≥ 1`, parity filtering `(-L'/L)(s,χ) - (-L'/L)(2s,χ²)` plus character orthogonality isolates odd prime powers `p^j ≡ 1 (mod M)`, kernel support `n/2 ≥ 1` holds for all `n ≥ 2`, `(E'_{χ²}/E_{χ²})(2s)` has simple-pole residue `m/2` on `Re s > 0`, and under `DyadicMeanBound` terms `IsPolar.landau` excludes all strip zeros on `Re s > β` without `ZeroFreeTwist.lean`; conversely, unconditional derivation of `DyadicMeanBound` without varying ramified CM `K = ℚ(√-d)` (`d ∤ M`) is obstructed by (1) strip GRH equivalence (`offline_zero_violates_dyadicMeanBound`), (2) `1 - χ_K(p) = 0` when `cond(χ_K) ∣ M` (`conductor_dvd_modulus_kills_localAsk`) and Shimura–Taniyama ordinary slopes `{0, 1} ≠ 1/2` when `|D_v| = 1` for `F ⊆ ℚ(ζ_M)` (`shimura_taniyama_ordinary_of_split`), (3) fixed-`d0` congruence failure `¬(18480 * d0 ∣ 2 * (d0 + 1))` (`fixed_cm_prime_congruence_obstruction`), and (4) dyadic `-R(d, M, 2x)` sign reversal (`dyadic_sign_reversal_counterexample`), `Data.scale` threshold cardinality `< p - 1` (`threshold_cardinality_shortfall`), and finite-`d` unmatched negative real twist poles (`finite_twist_average_negative_pole`).
- **Holds On (Terms)**: `GRH.CongruenceProgression.Terms` (`conditionalBridgeTerms` vs `cmSupersingularProducerTerms`, `conditional_vs_cm_terms_distinct`) carried by `GRH.CongruenceProgression.DyadicMeanSpec` via `supplies_terms` and `holds_on` in Core Lean `v4.33.0` (`import Init` only, foundational declarations inside `{propext, Classical.choice, Quot.sound}`).
- **Discharges / Extends**: Extends the `M = 18480q` and restricted-half-plane remarks above to all `M ≥ 1` and global `PolarLandau.IsPolar` (`Re s > 0`), and formalizes the exact boundary separating the analytic criterion from the height-2 supersingular CM arithmetic producer in `New/`.
- **Counterexamples / Excluded Scope**: `countermodel:` (i) `n = 1` (`w_2(1) = 1/2 > 0`) `obstructs:` extending `(0, 1]` vanishing below prime powers `n ≥ 2`; (ii) even `j = 2` (`p = 23, M = 24, 23^2 ≡ 1 mod 24, 1 - χ_{-4}(23) = 2 ≠ 0`) `obstructs:` omitting oddness of `j` in `conductor_dvd_modulus_kills_localAsk`; (iii) `signReversalR` (`1/x` on odd `x`, `-2` on even `x`) and sample cardinality `m < p - 1` `obstructs:` averaging `eventually_primeError_le_rpow` over `d` without uniform two-sided bounds and `ZeroFreeTwist`.
- **Lean / Python / Receipt Pointers**: [`paragraph_compression/CongruenceProgressionCompression.lean`](paragraph_compression/CongruenceProgressionCompression.lean), [`paragraph_compression/ParagraphCompressionAll.lean`](paragraph_compression/ParagraphCompressionAll.lean), [`paragraph_compression/check_endgame_and_congruence.py`](paragraph_compression/check_endgame_and_congruence.py), [`receipts/endgame-and-congruence-checks.json`](receipts/endgame-and-congruence-checks.json), and [`paragraph_compression/FREE_MODEL_PROMPT_DAG.md`](paragraph_compression/FREE_MODEL_PROMPT_DAG.md).

## Evidence and arithmetic status

The exact check in [`check_average.py`](../../code/python/grh_projection/check_average.py) enumerates the residue classes at each contributing `p` and compares rational coefficients of `log(p)` on both sides for `M=24` and `18480`. The companion verifier [`check_endgame_and_congruence.py`](paragraph_compression/check_endgame_and_congruence.py) checks character parity orthogonality across `M ∈ {1, 3, 4, 5, 8, 12, 24}`, `n ≥ 2` kernel support and rational `K(s)` enclosures, arbitrary-multiplicity `2s` simple-pole residues, Shimura–Taniyama slope barriers, and all three mean-producer obstructions, emitting [`endgame-and-congruence-checks.json`](receipts/endgame-and-congruence-checks.json).

The existing `grh-compact` producer still calls `star_inequality` on the data for a fixed `d`, then normalizes by `m a #thick` (`ZeroFreeTwist.lean` contributes `105` of `49,372` contest score points, as `DataExist.lean` independently imports `AuxiliaryPrimes.lean`). Its construction uses thresholds depending on `M` and `d` (`log log x ≥ 10^{14} c(d)`). Obtaining an unconditional proof of `G(M, x) ≤ x^(β-1)` without `K = ℚ(√-d)` remains an open problem equivalent to Dirichlet GRH modulo `M` (tracked as Node `N3` in [`FREE_MODEL_PROMPT_DAG.md`](paragraph_compression/FREE_MODEL_PROMPT_DAG.md)).

[Use of the covolume bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L147-L190) · [Dependence of the data on d](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L47-L59) · [Paragraph compression study](paragraph_compression/README.md)
