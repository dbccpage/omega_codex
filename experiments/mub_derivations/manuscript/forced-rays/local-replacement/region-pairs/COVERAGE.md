# Closed phase-cube coverage

The integer replay covers every dephased standard-flat ray on both parameter tiles. It uses the deposited label order. The reflected counters agree exactly with the two-region PDF. On the near-Fourier tile two independently checked enclosures of the same collar yield the following counts.

| Tile and enclosure | Strict column exclusions | Whole-cell label hits | Maximum total depth | Closed cube covered |
|---|---:|---:|---:|---:|
| Reflected, 36 Lean rectangles | 1,559,022 | 68,240 | 46 | yes |
| Near Fourier, 80-bit collar construction | 727,483 | 16,538 | 40 | yes |
| Near Fourier, 20-bit collar construction | 729,262 | 16,638 | 40 | yes |
| Fourier center, full 1/200 component radius | 1,502,758 | 58,055 | 51 | yes |

The replay edition reports the authenticated 80-bit near-Fourier count, 727,483 excluded and 16,538 contained. The supplied historical PDF reports 728,186 and 16,586 from a construction whose integer endpoints were unspecified. The two checked constructions above use identical labels, bisection order, ray tables and terminal priority. Different valid widths for the near collar rectangles change the counts. Each run hits every deposited label and closes its own cover. [Replay edition](mub-two-region-pairs-replay.pdf) · [Historical edition](mub-two-region-pairs.pdf)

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

The original three sets of rectangles receive an additional independent geometric check. Every endpoint turn in the two tiles lies on the grid 1/(3·4096). Chinese remaindering writes that turn as u/4096 + v/3 modulo one. This gives its exact root of unity from a dyadic root and ωᵛ. Insert ±1 whenever the unwrapped closed angle interval contains a real or imaginary extremum, and pad the resulting bounds by 3/2000. All 144 scalar containment inequalities hold in each run. The additional Fourier-centered test constructs its 36 rectangles directly from the sixth roots at the center and pads by 1/200. Its independent endpoint check uses the singleton parameter set and this larger radius. Measured in units 2⁻²⁰, the outward integer slack ranges from 0 to 6,404 for the Lean rectangles, 0 to 1 for the tighter near rectangles and 0 to 165 for the coarser ones.

## Interval arithmetic and traversal

At grid scale p, the dyadic cosine uses reflection, sign changes and the nonnegative half-angle identity cos(t/2) = √((1 + cos t)/2). Integer floor and ceiling square roots give outward endpoints at every level. Sine follows by a quarter-turn shift. A rectangular interval for a closed arc uses its two endpoints and all intervening extrema. The phase table applies p = 2²⁰ at every square root in all four runs. The coarse near collar uses the same precision to construct the matrix. The tighter collar and independent geometric check use p = 2⁸⁰.

Each node first tests whether all five closed intervals are contained in the same deposited label. Otherwise, it forms the six conjugate column sums by interval multiplication and addition. If a rectangular sum is x + iy, its lowest and highest squared norms follow from the independent minimum and maximum of |x| and |y|. A strict upper bound below 6 or a strict lower bound above 6 discharges that cell. An undecided cell splits in half along coordinate (total depth mod 5). Both children include the shared midpoint. Their interiors are disjoint and their union is the entire parent, including its boundary. Starting at the closed unit cube proves coverage by induction. The per-depth terminal histogram independently verifies total dyadic volume 1 and the binary-tree leaf/fork identity.

The native evaluator accepts integer phase numerators of absolute value at most V = 2ᵇ for b ≤ 34, and coefficient numerators of absolute value at most 2H for H = 2²⁰. A complex product component is bounded by 4HV. Six-term sums have components bounded by 24HV. Even an intermediate endpoint update bounded by 32HV fits in a signed 64-bit integer. The two-component sum of squares fits in 128 bits and is evaluated as two unsigned 64-bit limbs using standard C++17 arithmetic. Threshold comparisons use the exact integer 6(HV)². The precomputed phase grid allows twelve splits per coordinate. The first traversal uses at most ten and the near traversals use at most eight.

Finally, the widest coordinate interval in any reflected label is 15/256 turns, and the widest on the near tile is 5/128. Both are below 1/8. For two rays in the same label every phase difference therefore has cosine greater than 1/2. The real part of their unnormalized overlap exceeds 1 + 5/2, so its squared magnitude exceeds 49/4. This excludes both orthogonality and mutual unbiasedness within a label.


## Projecting out the fifth ray phase

For a choice of matrix and four base phases write $A_c=\sum_{r=0}^4\overline{H_{rc}}z_r$, $b_c=\overline{H_{5c}}$ and $z=x+iy=z_5$. The column condition is $|A_c+b_c z|^2=6$. Since $|z|=1$, this becomes a real line $p_c x+q_c y=t_c$, where $p_c=2\Re(\overline{A_c}b_c)$, $q_c=-2\Im(\overline{A_c}b_c)$, $t_c=6-|A_c|^2-|b_c|^2$. Put $D=p_c^2+q_c^2$. When $D>0$ the line meets the unit circle in the two branches

$$
(x,y)=\frac{t_c(p_c,q_c)\pm\sqrt{D-t_c^2}\,(-q_c,p_c)}{D}.
$$

A negative discriminant excludes the entire circle. At zero both signs give the tangent point. An interval denominator reaching zero is skipped, and the cell stays open if the remaining tests cannot decide. All six lines must admit the same fifth phasor. For example, at the Fourier center the ray $(1,1,1,1,-1,z)/\sqrt6$ with $\Re z=-2/3$, $|z|=1$, meets the first column condition since $|3+z|^2=6$. Its column 3 sum has $|3-z|^2=14$. Checking the first hypersurface alone would retain this ray.

For each closed cell in the first four phases the checker retains every label containing that entire base cell. Their fifth intervals form a finite union. Within each of the four fixed quadrants it sorts these intervals and tests the closures of all complementary gaps. Endpoints are retained, including both turn representations of the seam. Sine and cosine are monotone in each quadrant, so each gap has a sound endpoint rectangle. Before applying the branch formula it intersects with every usable two-column Cramer bound, with individual line bounds and with the unit-circle constraint. Direct checks of $|A_c+b_c z|^2$ also apply. The branch test can close a gap only when **both signs for a single chosen column** are impossible throughout it. Any possible fifth phase then belongs to a registered label that covers the first four coordinates. If a gap remains undecided the verifier bisects a base coordinate. No fifth-coordinate bisection occurs. Coverage follows by closed binary splitting from the entire four-cube. [C++ verifier](fiber_coverage.cpp) · [Inputs, controls and run command](replay_fibers.py) · [Depth counts](fiber-results.json)

| Original collar | Empty base cells | Other covered base cells | Total terminals | Maximum depth | Five-dimensional terminals on the same input |
|---|---:|---:|---:|---:|---:|
| Reflected | 754,825 | 62,854 | 817,679 | 42 | 1,627,262 |
| Near Fourier | 283,244 | 12,086 | 295,330 | 34 | 744,021 |

Each depth histogram sums to dyadic volume exactly one. The second category permits an empty fibre and certifies coverage of every surviving phase. Removing a reflected label or capping the projected depth at 36 leaves an unresolved closed cell. The 1/200 centered result uses the separate five-dimensional certificate. A four-dimensional trial at maximum depth 48 left a cell unresolved for that larger box. The integer comparisons in projected cells do more work per cell.

The projected verifier uses fixed scale $U=2^{20}$ and integer floor/ceiling arithmetic. Matrix components have absolute value at most 2 and phasor components at most 1. Each partial sum component is bounded by 18, so $|p|,|q|\le144$ and $|t|\le650$ in physical units. Products for a two-line numerator are bounded by $2\cdot144\cdot650$, and the branch numerator by $144(650+204)$. Rounding the indicated interval endpoints leaves every integer intermediate below $2^{19}U^2<2^{63}$. Each quotient is intersected with $[-1,1]$ before use in another product. The square-root routine uses integer Newton iteration from an upper bound. The depth cap bounds the total number of leaves by $2^{48}$.

Two alternating-order runs timed only the compiled, single-process C++ executables on identical prepared inputs (C++17, `-O3`). On the reflected tile the five-dimensional traversal took 0.204–0.215 s and the four-dimensional method 8.780–8.811 s. Near Fourier the times were 0.105–0.111 s and 2.951–3.053 s. Preparation and compilation were outside these timings. The projected method reduced the number of terminal cells and increased elapsed time on this machine.
