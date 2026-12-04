# Closed phase-cube coverage

The integer replay covers every dephased standard-flat ray on both parameter tiles. It uses the deposited label order. The reflected counters agree exactly with the two-region PDF. On the near-Fourier tile two independently checked enclosures of the same collar yield the following counts.

| Tile and enclosure | Strict column exclusions | Whole-cell label hits | Maximum total depth | Closed cube covered |
|---|---:|---:|---:|---:|
| Reflected, 36 Lean rectangles | 1,559,022 | 68,240 | 46 | yes |
| Near Fourier, 80-bit collar construction | 727,483 | 16,538 | 40 | yes |
| Near Fourier, 20-bit collar construction | 729,262 | 16,638 | 40 | yes |

The PDF reports 728,186 + 16,586 on the near tile. It supplies the parameter intervals and perturbation size. The integer endpoints of its near collar rectangles are unspecified. The two reruns above use identical labels, bisection order, ray tables and terminal priority. Different valid widths for the near collar rectangles alone change both counters. Each run hits every deposited label and proves its own complete cover.

## Run

The replay requires Python 3.9 or later and a C++17 compiler. From the source checkout run `python3 replay_coverage.py`. To select the inputs explicitly, use either of these commands.

```sh
python3 replay_coverage.py --repo /path/to/checkout
python3 replay_coverage.py --inputs /path/to/canonical-files
```

The three canonical basenames are `ReflectedSlices.lean`, `dita_torus_lean_slice.json` and `dita_fourier_tile.json`. The Python driver checks their SHA-256 digests against commit `68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f`. It compiles `coverage.cpp` in a temporary directory and verifies all per-column, per-label and per-depth counters against `coverage-results.json`. Two negative controls reduce the reflected depth limit and remove reflected label 1, respectively. Both must return an unresolved closed cell.

## Coordinates and collar

Write the normalized ray as (1, exp(2πiφ₁), …, exp(2πiφ₅))/√6 after dephasing. The five intervals of a label describe φ₁ through φ₅, in order, in the closed cube [0,1]⁵. A standard-flat ray unbiased to column c of H/√6 has

    |Σᵣ conjugate(Hᵣ꜀) exp(2πiφᵣ)|² = 6,     φ₀ = 0.

Only the ray's row-zero multiplier is fixed at 1. Every complex entry of H, including its first row and column, receives the independent ±3/2000 real and imaginary perturbations.

The reflected fixture uses the left active leaf of its b-coordinate split. The 36 Lean rectangles in `sliceHconj c r` contain the conjugated entries, in column-major order, at scale 2²⁰. On the near tile put j = r mod 3, k = c mod 3 and ω = exp(2πi/3). Each unperturbed entry is ωʲᵏ. In columns 3, 4 and 5 multiply it by 1, exp(2πia), or exp(2πib) according to j = 0, 1, or 2. Also negate it in rows 3, 4 and 5 of those columns. The two near enclosures use the same formula, conjugate, pad by 3/2000 in each component, and round outward.

All three sets of rectangles receive an additional independent geometric check. Every endpoint turn in the two tiles lies on the grid 1/(3·4096). Chinese remaindering writes that turn as u/4096 + v/3 modulo one. This gives its exact root of unity from a dyadic root and ωᵛ. Insert ±1 whenever the unwrapped closed angle interval contains a real or imaginary extremum, and pad the resulting bounds by 3/2000. All 144 scalar containment inequalities hold in each run. Measured in units 2⁻²⁰, the outward integer slack ranges from 0 to 6,404 for the Lean rectangles, 0 to 1 for the tighter near rectangles and 0 to 165 for the coarser ones.

## Interval arithmetic and traversal

At grid scale p, the dyadic cosine uses reflection, sign changes and the nonnegative half-angle identity cos(t/2) = √((1 + cos t)/2). Integer floor and ceiling square roots give outward endpoints at every level. Sine follows by a quarter-turn shift. A rectangular interval for a closed arc uses its two endpoints and all intervening extrema. The phase table applies p = 2²⁰ at every square root in all three runs. The coarse near collar uses the same precision to construct the matrix. The tighter collar and independent geometric check use p = 2⁸⁰.

Each node first tests whether all five closed intervals are contained in the same deposited label. Otherwise, it forms the six conjugate column sums by interval multiplication and addition. If a rectangular sum is x + iy, its lowest and highest squared norms follow from the independent minimum and maximum of |x| and |y|. A strict upper bound below 6 or a strict lower bound above 6 discharges that cell. An undecided cell splits in half along coordinate (total depth mod 5). Both children include the shared midpoint. Their interiors are disjoint and their union is the entire parent, including its boundary. Starting at the closed unit cube proves coverage by induction. The per-depth terminal histogram independently verifies total dyadic volume 1 and the binary-tree leaf/fork identity.

The native evaluator accepts integer phase numerators of absolute value at most V = 2ᵇ for b ≤ 34, and coefficient numerators of absolute value at most 2H for H = 2²⁰. A complex product component is bounded by 4HV. Six-term sums have components bounded by 24HV. Even an intermediate endpoint update bounded by 32HV fits in a signed 64-bit integer. The two-component sum of squares fits in 128 bits and is evaluated as two unsigned 64-bit limbs using standard C++17 arithmetic. Threshold comparisons use the exact integer 6(HV)². The precomputed phase grid allows twelve splits per coordinate. The first traversal uses at most ten and the near traversals use at most eight.

Finally, the widest coordinate interval in any reflected label is 15/256 turns, and the widest on the near tile is 5/128. Both are below 1/8. For two rays in the same label every phase difference therefore has cosine greater than 1/2. The real part of their unnormalized overlap exceeds 1 + 5/2, so its squared magnitude exceeds 49/4. This excludes both orthogonality and mutual unbiasedness within a label.
