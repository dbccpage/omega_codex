# DER-16218: Classification of separable readouts at every sign matrix of order at least two

- **Statement** A nonzero, nonnegative zero-normalized integer readout with rational multiplier p/q exists exactly at sign-orthogonal matrices. For every keeping readout p=Nq and the sectors agree on one positive semidefinite quadratic form. The two Sylvester examples also pass direct kernel reduction. The Rust census checks every column dot of all 16 sign matrices of order 2 and all 512 of order 3, finding 8 and 0 orthogonal, checks on each orthogonal matrix that the image dot equals n times the dot for every pair of vectors with coordinates in {-1, 0, 1} and that the squared first coordinate keeps weight at multiplier (n, 1) on every state with coordinates in {-1, 0, 1} times {-1, 0, 1}, exhibits one non-orthogonal sign matrix with a wrong column dot and one state in that box where this readout fails without ruling out every other readout, checks the inequalities 0 ≤ a, 0 ≤ c, and d*d ≤ 4*a*c together with the quadratic form at (1, 0), (0, 1), and (d, -2*a) for each of the 125 coefficient triples in {-2, -1, 0, 1, 2}, and recomputes every column dot of lowThreeSigns 4 and lowThreeSigns 8, both orthogonal, while leaving every readout, every n ≥ 2, and every integer state in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the classification on every sign matrix of order at least two. This note records the finite census. It does not replace `classification` or `exists_iff_orthogonal`. It does not claim every readout, every order, or every integer state.
- **Counterexamples / Excluded Scope** countermodel: the order-1 matrix \((1)\), whose only column dot is \(1\). obstructs: reading order 1 as a census row, or dropping the hypothesis \(n \ge 2\). countermodel: a matrix entry \(0\), and a matrix entry \(2\). obstructs: reading a matrix that is not a sign matrix as a sign row. countermodel: the all-ones matrix of order 2. Columns 0 and 1 have dot \(2\), not \(0\). At the state \(((1,0),(1,0))\) the squared first coordinate has image sum \(8\) and state sum \(2\), so the multiplier \((p,q)=(2,1)\) fails \(1\cdot 8 = 2\cdot 2\). obstructs: reading that matrix as orthogonal, and reading this readout as weight-keeping there. It does not obstruct every other readout. countermodel: all 512 sign matrices of order 3, none of them orthogonal. obstructs: reading a sign-orthogonal matrix as present at every order \(n \ge 2\). countermodel: coefficients \((a,d,c)=(0,-2,0)\). The form is \(0\) at \((1,0)\), \((0,1)\), and \((d,-2a)\), while \(d\cdot d=4>0=4\cdot a\cdot c\). Twelve coefficient triples are nonnegative at those three points and fail the inequalities. obstructs: reading the three evaluations as the PSD inequalities, or as nonnegativity on every integer pair. countermodel: the 65536 sign matrices of order 4, and the sign class of order 8. obstructs: reading `lowThreeSigns` at 4 and at 8 as an exhaustive sign census. countermodel: a readout other than the square of the first coordinate, a state outside the box, or an order other than 2 and 3 except the two Sylvester matrices. obstructs: reading the census as `classification` or as `exists_iff_orthogonal`.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/SignMatrixClassification.lean) · [imported interface](../../../lean4/WitnessedDifference/MixingClassification.lean) · [Rust census](../../../code/rust/math/information_theory/succession/sign_matrix_classification.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/SignMatrixClassification.json)

## Source, assumptions, result, checks, unresolved

The source is `fm/lean/Math/WitnessedDifference/SignMatrixClassification.lean`, which imports `WitnessedDifference.MixingClassification`. The receipt allows only `propext` and `Quot.sound`. The census assumes the integer operations written in those files: a point is a pair of integers, and the quadratic form is \(a x^2 + d xy + c y^2\). The intended result is the finite census in the statement, not a second proof of the classification. The check is the Rust test target above. Unresolved here, and left in Lean: `classification` and `exists_iff_orthogonal` for every \(n \ge 2\) and every nonnegative readout, and nonnegativity of the quadratic form on every integer pair.

## Census

A sign matrix of order \(n\) has every entry in \(\{1,-1\}\). It is orthogonal when each column dot equals \(n\) on the diagonal and \(0\) off it. The image of a vector \(v\) is \((Tv)_i = \sum_j t_{ij} v_j\). On an orthogonal matrix the Lean identity `orthogonal_dot` says

\[
(Tu)\cdot(Tv) = n\,(u\cdot v)
\]

for every integer vector. The census checks that identity only for coordinates in \(\{-1,0,1\}\), and only at orders 2 and 3.

The readout in the census is one sector function, \(u_i(z)=z_1^2\), the same in every sector. That is the form `qf 1 0 0`. Weight keeping at the multiplier pair \((p,q)\) is

\[
q\sum_i u_i((Tx)_i) = p\sum_i u_i(x_i).
\]

On an orthogonal matrix the census uses \((p,q)=(n,1)\), and only on states whose \(n\) coordinates lie in \(\{-1,0,1\}\times\{-1,0,1\}\). The second coordinate is read and does not enter this readout. `classification` is the statement for every nonnegative readout and every integer state. This census does not list those readouts.

Order 2 has \(2^4=16\) sign matrices and \(16\cdot 4=64\) column dots. Eight are orthogonal. Each contributes \(3^2\cdot 3^2=81\) image-dot pairs and \(9^2=81\) states, so the box checks are \(8\cdot 81=648\) pairs and \(648\) states. The raw second-coordinate digits on that box sum to \(1296\).

Order 3 has \(2^9=512\) sign matrices and \(512\cdot 9=4608\) column dots. None are orthogonal, so the image-dot and weight checks at order 3 are empty. A sign vector of odd length has odd column dots, and the census records the count by checking the dots rather than by that parity argument. Order 1 is not a row. An entry other than \(1\) or \(-1\) is not a sign row.

The all-ones matrix of order 2 is a sign matrix and is not orthogonal. Columns 0 and 1 have dot \(2\). At the state \(((1,0),(1,0))\) the first coordinates are \((1,1)\), the image first coordinates are \((2,2)\), and the two sums of squares are \(8\) and \(2\). The multiplier \((2,1)\) fails because \(1\cdot 8\neq 2\cdot 2\). The same readout can fail while some other readout still keeps weight. The witness does not rule that out.

The PSD inequalities are \(0\le a\), \(0\le c\), and \(d^2\le 4ac\). The census evaluates them on the \(5^3=125\) triples with each coefficient in \(\{-2,-1,0,1,2\}\). Twenty-five triples meet all three. On each triple the form is evaluated only at \((1,0)\), \((0,1)\), and \((d,-2a)\), which is \(375\) values. Every triple that meets the inequalities is nonnegative at those three points. Twelve triples are nonnegative there and still fail the inequalities. One of them is \((a,d,c)=(0,-2,0)\): each sample is \(0\), and \(4>0\). Nonnegativity on every integer pair stays in Lean.

`lowThreeSigns` at orders 4 and 8 is the one matrix whose entry \((i,j)\) is \(1\) when the low three bits of \(i\) bitwise-and \(j\) have even parity, and \(-1\) otherwise. The census recomputes all \(16\) column dots at order 4 and all \(64\) at order 8. Both matrices are orthogonal. It does not enumerate the \(65536\) sign matrices of order 4, or the sign class of order 8.

The receipt `SignMatrixClassification.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim at every readout, every \(n\ge 2\), and every integer state remains the Lean proof.

## Atlas summary

Source: [der_16218_sign_matrix_classification.md](atlas_summaries/der_16218_sign_matrix_classification.md).

The Lean module `WitnessedDifference.SignMatrixClassification` is unchanged, and so is `WitnessedDifference.MixingClassification`. A coordinate is a pair of integers. The multiplier is the pair `(p, q)`. The receipt allows only `propext` and `Quot.sound`. This census does not list every readout, every order `n ≥ 2`, or every integer state.

The Rust census is `code/rust/math/information_theory/succession/sign_matrix_classification.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Entries, dots, and the multiplier stay integers. No floating value is formed.

- Task: count orthogonal sign matrices of orders 2 and 3 by every column dot; on each orthogonal matrix, check image dots for every pair of vectors with coordinates in `{-1, 0, 1}`, and check that the squared first coordinate keeps weight at `(n, 1)` on every state in that box; exhibit one non-orthogonal sign matrix where a column dot and this readout fail; check the three PSD inequalities and evaluate the quadratic form at three points for each coefficient triple in `{-2, -1, 0, 1, 2}`; recompute every column dot of `lowThreeSigns` at 4 and at 8. Comparison class: all 16 sign matrices of order 2 and all 512 of order 3. The two Sylvester matrices are not that class. Order 1 is not a row. An entry other than `1` or `-1` is not a sign row. Cost: 528 sign matrices, 4672 column dots, 648 image-dot pairs, 648 weight states, 125 coefficient triples, 375 quadratic values, and 80 Sylvester column dots. Twelve triples are nonnegative at the three sample points and fail the inequalities. The exhibited gap is `(a, d, c) = (0, -2, 0)`.

On this class, 8 of the 16 order-2 sign matrices are orthogonal and none of the 512 order-3 sign matrices are orthogonal. The all-ones matrix of order 2 has column dot `2` on columns 0 and 1. At the state `((1, 0), (1, 0))` the squared-first readout gives `1 * 8` against `2 * 2`. That failure does not rule out every other readout. Both Sylvester matrices are orthogonal. The checks do not scan the sign class of order 4 or 8.

The dossier is `dag/derivations/08_spine/der_16218_sign_matrix_classification.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/SignMatrixClassification.json`. `classification`, `exists_iff_orthogonal`, and nonnegativity of `qf` on every integer pair stay the Lean proof.
