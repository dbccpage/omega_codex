# Auxiliary-prime thinning and the projection that survives averaging

## A zero imposes a counting bound on the good primes

Fix M=18480q, its admissible reduced class a=M/2−1, and 1/2<β<1. Let Aβ consist of primes d≡a mod M for which R(d,M,x)≤x^(β−1) for every sufficiently large x. Write Aβ(X) for their count. The threshold in x may depend on d.

Suppose an untwisted character modulo M has a zero ρ with β<Re ρ<1. Choose β≤γ<Re ρ and put T=|Im ρ|. Every d in Aβ is exceptional for at least one twisted character in Re s≥γ, |Im s|≤T. Indeed, if all twists are zero-free there, their orders vanish at ρ and at all real points between γ and 1. The untwisted orders are nonnegative, and their sum at ρ is positive. The real residues are nonnegative in (γ,1) and there are no poles at real points ≥1. The fixed-d prime estimate with exponent β also holds with exponent γ for x≥1. Landau's lemma then forces the nonzero residue at ρ to vanish.

In the pinned zero-density theorem take η=(γ−1/2)/9. Summing over the finitely many characters gives

    Aβ(X) ≪_{M,γ,T} X^(1−(γ−1/2)/18).

A dyadic decomposition bounds the reciprocal sum over the exceptional set by a tail of a convergent geometric series. This proves the reciprocal-divergence criterion for this set of auxiliary primes. It also gives a stronger counting test: write h for the limsup of log(1+Aβ(X))/log X. If h≥1−(β−1/2)/18 there is no zero with real part strictly above β. The equality case follows by choosing γ strictly between β and the hypothetical real part. More generally every such zero must satisfy Re ρ≤1/2+18(1−h). The residues and the flower refer to the open strip. No estimate at the endpoint Re ρ=β is claimed.

For example, growth comparable to X/(log X)² suffices although its reciprocal-prime sum converges. This condition is only required of primes with a fixed-d eventual bound. Choosing d anew for each observation scale does not establish it.

[Zero density for one character](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L142-L149) · [Union over characters and nonsummability in the existing proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L189-L206) · [Landau and fixed-prime use](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L23-L36)

## A direct averaging attempt

Try averaging over the entire admissible prime class, where the quadratic signs are explicitly available. For fixed x≥1 use the reverse difference R(d,M,x)−R(d,M,2x) so that the unknown d-dependent constant cancels. Define wₓ(n)=max(1/n−1/x,0) and let G(x) be the limit of the arithmetic mean of this difference over primes d≤Y in the class as Y→∞. For M=18480q the exact answer is

    G(x) = log(2)/φ(M) − (S(2x)−S(x)),
    S(x) = ∑_{p^j ≡ 1 (mod M), j odd} log(p) wₓ(p^j).

To see this, for fixed x the sum has finitely many prime powers. A contributing prime p is odd and coprime to M. The exceptional choice d=p has limiting proportion zero. For d≡7 mod 8, quadratic reciprocity gives (p/d)=(−d/p). Conditional on d≡a mod M, the prime number theorem in fixed reduced residue classes gives every nonzero residue of d mod p the same frequency, by CRT. The mean of 1−(p/d)^j is therefore one for odd j and zero for even j. This uses no uniform prime number theorem as the modulus varies, and it takes the d limit at fixed x.

The j=1 term is the weighted count of primes p≡1 mod M. All odd higher powers combined contribute O(x^(−2/3) log²(2x)) to the dyadic difference, because each kernel difference is at most 1/(2x) and the prime powers with j≥3 have count O(x^(1/3) log(2x)). A fixed compatible subprogression changes the cancellation only at the finitely many additional prime divisors of its modulus; their contributions are O(log(2x)/x) with modulus fixed.

There is an independent spectral test. Write A(s)=∑_{p^j ≡ 1 (mod M), j odd} log(p)/p^(js). For Re s>1,

    ∫₁^∞ G(x)x^(−s) dx = log(2)/(φ(M)(s−1)) − K(s) A(s),
    K(s)=(2^(s−1)−1)/(s(s−1)).

The transform of wₓ(n) is n^(−s)/(s(s−1)), and S vanishes on [1,2] for these moduli. Character orthogonality gives the meromorphic continuation

    A(s) = (1/φ(M)) ∑χ [−(L′/L)(s,χ) + (L′/L)(2s,χ²)].

The second term evaluates the logarithmic derivative at 2s, with no derivative of the composition. It is analytic for Re s>1/2. The pole at 1 cancels in the transform of G. At a zero ρ in the open right half of the strip the residue is exactly

    K(ρ)/φ(M) · ∑χ ordρ L(·,χ).

The multiplier is nonzero there and positive on the real interval (1/2,1). Thus the mean retains every untwisted zero, including a zero belonging to just one character.

In fact a new arithmetic proof of G(x)≤x^(β−1) eventually, for every β>1/2, would give the desired zero exclusion directly. For a fixed β the transform is meromorphic with at most simple poles to its right, and all real residues there are nonnegative. Apply the one-sign Landau argument to the eventually nonnegative function x^(β−1)−G(x). If its abscissa of convergence exceeded β, it would have a real singularity there. Its meromorphic continuation could only have a simple pole with negative residue there, impossible for a nonnegative tail approached from the right. Hence the transform of G has no pole to the right of β. This argument is on the restricted half-plane; it does not claim that the upstream global IsPolar declaration applies verbatim.

This mean bound is a different sufficient input. A mean over d alone does not prove that many individual d satisfy a bound for all large x. The surviving progression prime term explains exactly what a further arithmetic estimate must control.

[Prime weights, centering, and residue](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L23-L39) · [Landau's sign hypothesis](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L85-L90)

## Evidence and arithmetic status

The exact check in [check_average.py](../../code/python/grh_projection/check_average.py) enumerates the residue classes at each contributing p and compares rational coefficients of log(p) on both sides for M=24 and 18480. It checks the finite orthogonality calculation. The density theorem and analytic deductions above are written arguments from the pinned declarations. No new Lean elaboration or shorter GRH proof is claimed.

The existing producer still calls star_inequality on the data for a fixed d, then normalizes by m a #thick. Its construction allows thresholds depending on M and d. Selecting fewer d at the final interface does not remove that call. I did not obtain a cheaper proof of the required arithmetic bound, either on the sparse family or on the dyadic mean.

[Use of the covolume bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L147-L190) · [Dependence of the data on d](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L47-L59)
