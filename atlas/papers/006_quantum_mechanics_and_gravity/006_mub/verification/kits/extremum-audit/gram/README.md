# The positive complement of the global wall Gram matrix

The original public arrays give a 370-dimensional complement whose exact unpivoted LDLᵀ pivots are all positive. A second proof certifies the same positive definiteness with one Frobenius-norm comparison. A separate calculation recovers the published Gershgorin floor and the unique worst row.

The inputs come from Noah Erlwein’s public reader archive. [Zenodo deposit](https://zenodo.org/records/24805044)

## Replay

Run in this directory with Python 3.11 or later. The main replay uses the standard library. It reads the original ZIP, authenticates the compressed and decompressed matrix and the PSD witness, checks every proof inequality, and compares all 370 pivot intervals to `results.json`.

```sh
python3 replay.py /path/to/reader-v15.zip
```

The optional exact coefficient expansion uses a C++17 compiler and GMP development libraries. It checks its pivot intervals against the independently computed enclosures and compares its leading rows to `expanded32.json`.

```sh
python3 replay.py /path/to/reader-v15.zip --expanded 32
```

The tested ZIP had 301,462,145 bytes and SHA-256 `5633a9d19991a6e4bf3e518e349615986ecd6529ba8723a465f5e0718be3add1`. The input hashes below agree with `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/published_ratios.py` at `c4ab577e0b439645a0b7fcb53dab04fa0c7441f6`. The original checker's version in the ZIP agrees with the pinned June checker after CRLF normalization.

| Input | Bytes | SHA-256 |
|---|---:|---|
| `global-wall-certificate-Q-exact.json.gz` | 86,613,344 | `116f8e63a0c1686f9be732f10ba45317e011030a7fc27cb5a700f77ec9a16725` |
| Decompressed `global-wall-certificate-Q-exact.json` | 193,009,560 | `c6badfeb788871465aad04dbcea99e2f91ee6bac4e9e8a9f094550ed5a49f0b7` |
| `global-wall-certificate-psd-witness.json` | 2,251,429 | `7c39bc0cecc7682c301f54f16be3339f05523ca5e24eff9af25a48525b5fdcd1` |

## Matrix and exact enclosures

Let `S = Wᵀ Q W` in the witness's original column order, indexed from zero. The matrix Q has positive common denominator q and 22,998 nonzero upper-triangular entries. Each entry of qQ is an integer combination of 1, √2, √3 and √6. The code assembles qS by two integer matrix products. It packs the four independent integer coefficients into balanced base-2⁷⁰³⁶ digits. In each component the absolute sum is bounded by the largest component of qQ times the square of the largest W-column 1-norm. The bound is strictly below half the radix and proves that decoding is exact. The assembled qS has 40,598 nonzero upper-triangular entries and a connected off-diagonal support graph.

For p = 128 and each d in {2, 3, 6}, integer square roots give

    floor(sqrt(d * 2^(2p))) ≤ 2^p sqrt(d) ≤ floor(sqrt(d * 2^(2p))) + 1.

Signed multiplication of these bounds gives rational enclosures for every field element. For each unscaled diagonal lower bound sᵢ > 0, choose hᵢ = floor(floor(log₂ sᵢ)/2) by integer comparisons. Here 29 ≤ hᵢ ≤ 33. Put T = diag(2^(-hᵢ)), A = T S T and B = 2³². The code rounds BA outward to integer endpoints. The unscaled minimum diagonal of S lies in [299999893121218395, 299999893121218396] at row 1.

## All 370 exact LDLᵀ pivots

Start with the exact A over ℚ(√2,√3). At step k, set dₖ = aₖₖ and lᵢₖ = aᵢₖ/dₖ for i > k. The next Schur complement has entries aᵢⱼ − aᵢₖ aⱼₖ/dₖ. These formulas, with unit diagonal L, give A = L D Lᵀ by induction. Positive dₖ makes each subsequent division valid. For S itself the corresponding pivot is 2^(2hₖ) dₖ.

`interval_ldlt.py` applies the same recurrence to outward rational bounds. It bounds the product using all four endpoint products. Given a strictly positive pivot interval, floor and ceiling integer division enclose the quotient. Subtraction reverses the update endpoints. Induction encloses the pivots of the *exact field* factorization. In units 1/B every lower endpoint is at least 4,470,346,764 and every upper endpoint is at most 17,090,590,991. The widest enclosure is 733/B. The numerical report records each of the 370 intervals and scaling exponents.

## One scalar proof of positive definiteness

Write A = D₀ + E with D₀ diagonal and E zero on the diagonal. Let m be the smallest diagonal lower endpoint in units 1/B and Uᵢⱼ an upper endpoint for B|Eᵢⱼ|. The computed integers satisfy

    m = 4,470,346,765
    m² = 19,984,000,199,345,965,225
    2 sum(i<j) Uᵢⱼ² = 1,958,008 < 1,400².

The factor 2 counts both symmetric entries. For any real x, Cauchy–Schwarz gives |xᵀEx| ≤ ‖E‖F ‖x‖². Consequently xᵀAx > (m − 1400) ‖x‖²/B for every nonzero x. Undoing the diagonal congruence yields the exact spectral lower bound λ_min(S) > 299,999,799,132,815,360 in the supplied W coordinates. This establishes the complement premise of the global certificate. The kernel identity QK = 0 and the independent invertibility check for [W | K] belong to the original proof.

## The published ratio

For an unscaled row i, let eᵢ = Σⱼ≠ᵢ |Sᵢⱼ|/Sᵢᵢ so that its relative margin is 1 − eᵢ. For an entry enclosed in [a,b], the bounds on its absolute value are max(0,a,−b) and max(−a,b). The verifier adds them and divides by opposing positive diagonal endpoints. This computation allows an enclosure to straddle zero.

Set G = 2⁶⁴ and let uᵢ be the ceiling of G times the resulting upper bound on eᵢ. One integer comparison gives the historical floor in every row,

    sum uᵢ² = 12839231255622853189670933458 < (G/100000)².

The largest eᵢ has index 23. Its verified lower endpoint exceeds every other deficit's upper endpoint. The row-23 relative margin is in [18446718386430328494, 18446718386430328495]/G, about 0.99999860748980305. Row 20 is the runner-up with its margin in [18446718692055904732, 18446718692055904733]/G. These separate calculations establish the published bracket (0.9999985, 0.9999987) on the authenticated arrays. Exact sign refinement on arbitrary algebraic inputs remains mathematically valid.

## Direct coefficient expansion

`bareiss.cpp` performs fraction-free elimination over ℤ[√2,√3] on the leading block of qS in the original order. Sylvester's determinant identity makes each division by the preceding leading minor exact. The program rationalizes that divisor and explicitly tests integer divisibility in each of the four coefficients. Consecutive leading minors give the actual S pivot after dividing by q. The pilot cancels the joint gcd of its denominator and four numerators, independently encloses the resulting value after diagonal scaling, and checks containment in the full-matrix interval for that column.

| Leading order | Largest coefficient in the integer determinant, bits | Largest coefficient in reduced pivot numerator, bits | Reduced pivot denominator, bits |
|---:|---:|---:|---:|
| 1 | 7,028 | 7,025 | 6,954 |
| 8 | 56,217 | 58,690 | 58,619 |
| 16 | 112,446 | 117,774 | 117,704 |
| 32 | 224,877 | 235,870 | 235,800 |

The explicit-coefficient trial ends at order 32. It measures growth for this implementation and basis. The positive-pivot certification reaches order 370 and its compact report stores rigorous endpoints for the field pivots. On the measured host the standalone replay took about 72 seconds to reconstruct the matrix, 5 seconds for the full pivot and Frobenius checks and 1 second to certify the ratios, with peak RSS of 294,688 KiB. A direct order-16 run took 2.76 seconds. Two direct order-32 runs took approximately 60 and 79 seconds, exclusive of input assembly.
