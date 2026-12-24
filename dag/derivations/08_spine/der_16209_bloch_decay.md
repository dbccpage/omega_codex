# DER-16209: Rational rotations, depolarization and the Pauli square

- **Statement** For rational orthogonal frames the squared Bloch distance scales by the square of the product of the per-step attenuation factors, and the traceless Bloch matrix squares to the squared vector length times the identity. Under 0 <= p <= p_i <= 1, attenuation is bounded by (1-p)^t and by the reciprocal of 1+t*p. The Rust census checks the identity and the three single-axis sign flips, entries in {-1, 0, 1}, every vector with coordinates in {-1, 0, 1}, factors in {0, 1/2, 1}, and histories of length 0 through 2 drawn from those frames and factors (108 turn rows, 8748 one-step rows, and 114453 history rows), the Pauli square on those 27 vectors, and for each p in {0, 1/2, 1} and each t from 0 through 8 the bound (1-p)^t <= 1/(1+t*p) together with the attenuation bound on the 251 histories whose factors lie between that p and 1; that census does not claim every rational frame or every attenuation.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-61 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `turn_length`, `step_dist`, `history_dist`, `pauli_square`, `attenuation_bound`, or `decay_le_inv`. It does not claim every rational frame or every attenuation.
- **Counterexamples / Excluded Scope** countermodel: a quarter turn in the xy-plane, or any frame other than the identity and the three single-axis sign flips. obstructs: reading the census as every rational frame. countermodel: coordinate 2, or coordinate 1/2. obstructs: reading the census as every rational vector. countermodel: factor 1/3. obstructs: reading the census as every attenuation. countermodel: a history of length 3 or greater. obstructs: reading the census as every history. countermodel: exponent 9, or rate 1/4. obstructs: reading the scalar bound as checked at every exponent and every rate. countermodel: a history whose factor is 0, read at rate 1/2. obstructs: reading a factor below the rate as a row of that bound.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/BlochDecay.lean) · [Rust census](../../../code/rust/math/information_theory/succession/bloch_decay.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/BlochDecay.json)

## Census

A vector is a triple \((x,y,z)\) of reduced rationals. The dot product, the sum, the difference, and the scale are the coordinate operations. A frame \((a,b,c)\) meets

\[
a\cdot a=b\cdot b=c\cdot c=1,\qquad a\cdot b=a\cdot c=b\cdot c=0.
\]

The turn and the step are

\[
Rv=x\,a+y\,b+z\,c,\qquad (1-p)Rv.
\]

Squared distance is \((u-v)\cdot(u-v)\). On a list of steps the attenuation is the product of the factors \(1-p_i\), and the empty product is \(1\). The Bloch matrix uses the Gaussian pair \((s,t)\) for \(s+ti\):

\[
\begin{pmatrix}
(z,0) & (x,-y) \\
(x,y) & (-z,0)
\end{pmatrix}.
\]

Its square is \((v\cdot v)I\).

The census frames are the identity and the three maps that send one basis vector to its negative and leave the other two fixed. Each entry lies in \(\{-1,0,1\}\). There are \(4\) frames. The vectors are the \(3^3=27\) triples with coordinates in \(\{-1,0,1\}\). The factors are \(0\), \(1/2\), and \(1\). A step is one frame paired with one factor, so there are \(12\) steps. The histories of length \(0\), \(1\), and \(2\) number

\[
1+12+12^2=157.
\]

The rows are

\[
4\cdot 27=108
\]

turn rows,

\[
4\cdot 3\cdot 27\cdot 27=8748
\]

one-step rows, and

\[
157\cdot 27\cdot 27=114453
\]

history rows. The Pauli check uses the \(27\) vectors and \(4\) index pairs, \(108\) entries. The decay check uses \(3\) rates and exponents \(0\) through \(8\), \(27\) rows. For the attenuation bound the admissible factor counts are \(3\), \(2\), and \(1\):

\[
(1+12+144)+(1+8+64)+(1+4+16)=157+73+21=251.
\]

A quarter turn with columns \((0,-1,0)\), \((1,0,0)\), and \((0,0,1)\) is orthonormal and has entries in \(\{-1,0,1\}\), and it is not one of the four frames. A sign flip of both \(x\) and \(y\) is a proper rotation and is not one of the four frames. Coordinate \(2\), coordinate \(1/2\), factor \(1/3\), history length \(3\), exponent \(9\), and rate \(1/4\) are not rows. The reduced pair \(2/2\) is the coordinate \(1\), not a second coordinate.

On the identity, with vectors \((1,0,0)\) and \((0,1,0)\) and factor \(1/2\), the squared distance is \(2\) and the one-step squared distance is \(1/2\). Following that step by the \(x\)-axis sign flip at factor \(1\) gives attenuation \(0\) and two zero images. At \(p=1/2\) and \(t=2\), \((1/2)^2=1/4\le 1/2=1/(1+2\cdot 1/2)\).

The receipt `BlochDecay.json` records Lean 4.33.0. It allows `propext` and `Quot.sound` on `turn_length`, `step_dist`, `history_dist`, `pauli_square`, `attenuation_bound`, and `decay_le_inv`. This note does not add a theorem. The claim on every rational frame and every attenuation remains the Lean proof.

## Atlas summary

Source: [der_16209_bloch_decay.md](atlas_summaries/der_16209_bloch_decay.md).

The Lean module `WitnessedDifference.BlochDecay` is unchanged. A frame is three rational vectors, orthonormal under the dot product. `turn_length` says the turn preserves squared length. `step_dist` says scaling the turn by \(1-p\) multiplies squared distance by \((1-p)^2\). `history_dist` says a finite history multiplies squared distance by the square of the attenuation product. `pauli_square` says the traceless Bloch matrix squares to \((v\cdot v)I\). `attenuation_bound` says that if \(p\le p_i\le 1\), the product of the factors \(1-p_i\) is at most \((1-p)^t\). `decay_le_inv` says \(0\le p\le 1\) gives \((1-p)^t\le 1/(1+tp)\). The receipt allows only `propext` and `Quot.sound`.

The Rust census is `code/rust/math/information_theory/succession/bloch_decay.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Coordinates, factors, powers, and reciprocals stay reduced rational pairs. No floating value is formed. No second matrix is stored.

- Task: check turn length. Comparison class: the identity and the three single-axis sign flips, entries in \(\{-1,0,1\}\), and every vector with coordinates in \(\{-1,0,1\}\). That is \(108\) rows. Cost: one squared-length comparison on each row. A quarter-turn frame is not a row. A coordinate \(2\) is not a coordinate of a row.
- Task: check one-step distance. Comparison class: those four frames, factors in \(\{0,1/2,1\}\), and every ordered pair of those vectors. That is \(8748\) rows. Cost: one squared-distance comparison on each row. A factor \(1/3\) is not a factor of a row.
- Task: check history distance. Comparison class: histories of length \(0\) through \(2\) drawn from those frames and factors (\(157\) histories) and every ordered pair of those vectors. That is \(114453\) rows. Cost: one squared-distance comparison on each row. A history of length \(3\) is not a row.
- Task: check the Pauli square. Comparison class: those \(27\) vectors, four index pairs on each (\(108\) entries). Cost: four Gaussian entry equalities on each vector.
- Task: check \((1-p)^t\le 1/(1+tp)\). Comparison class: \(p\) in \(\{0,1/2,1\}\) and \(t\) from \(0\) through \(8\) (\(27\) rows). Cost: one power and one reciprocal comparison on each row. Exponent \(9\) is not a row. Rate \(1/4\) is not a row.
- Task: check the history attenuation bound when every factor lies between \(p\) and \(1\). Comparison class: for each such \(p\), the histories of length \(0\) through \(2\) on the four frames and the census factors in that interval (\(157+73+21=251\) rows). Cost: one attenuation comparison on each row. A factor \(0\) is not an attenuation row at \(p=1/2\).

One history inside the class, not a census of every rational frame: the identity, vectors \((1,0,0)\) and \((0,1,0)\), then the factor \(1/2\) followed by an \(x\)-axis sign flip at factor \(1\). The one-step squared distance is \(1/2\), equal to \((1/2)^2\cdot 2\). The two-step attenuation is \(0\), and both images are the zero vector. The identities at every rational frame and every attenuation remain the Lean proof.

The dossier is `dag/derivations/08_spine/der_16209_bloch_decay.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/BlochDecay.json`. The claim for every rational frame and every attenuation stays the Lean proof.
