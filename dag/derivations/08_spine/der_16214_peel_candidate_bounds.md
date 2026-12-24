# DER-16214: Binary null-subspace points, bounded contraction rows and branch budgets

- **Statement** In binary coordinates adapted to a null subspace of codimension k, a (k+1)-window avoiding the radical supplies a nonradical null-subspace point. Every contraction there factors through two k-bit row coordinates. A nonzero symmetric bilinear form vanishing on K x K has a nonzero row annihilating K. The product bounds include 9, 945, 893025 and 7059362625. The Rust census checks each bit width from 0 through 4 (31 vectors and 341 pairs) for the zero laws and the encode-unpack inverse, checks branch indices 1 through 4 against 9, 945, 893025 and 7059362625, checks all 7 linear windows and all 5 trilinear forms among 514 Boolean cubes on the coordinate pairs (0, 0), (0, 1) and (1, 0), checks all 1023 admissible count lists at j = 0, and at j = 1 checks only the 111 lists of length 0 through 2; the census does not claim every codimension or every list.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-9000 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `null_point`, `low_rank`, `contraction_rows`, `first_budgets`, or `tree_bound`. It does not claim every codimension. It does not claim every count list.
- **Counterexamples / Excluded Scope** countermodel: the coordinate pair \((1,1)\). obstructs: reading the census as every codimension. countermodel: bit width \(5\). obstructs: reading the zero and encode laws as every width. countermodel: branch index \(5\). obstructs: reading the four products as every depth. countermodel: the trilinear form on \((1,0)\) with value true at \((e,e,e)\). obstructs: reading `low_rank` as applying where the contraction does not vanish on \(K \times K\). countermodel: a \(j=1\) list of length \(3\), for instance \((9,9,9)\). obstructs: reading the census as every admissible list. countermodel: a \(j=0\) list of length \(10\). obstructs: reading a list past the arity bound as a row.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/PeelCandidateBounds.lean) · [Rust census](../../../code/rust/math/information_theory/succession/peel_candidate_bounds.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/PeelCandidateBounds.json)

## Census

The branch recurrence is \(b_0=1\) and

\[
b_{j+1}=b_j\cdot(2^{j+2}-1)\cdot(2^{2(j+1)}-1).
\]

The four census rows are

\[
\begin{align*}
b_1 &= 1\cdot 3\cdot 3 = 9,\\
b_2 &= 9\cdot 7\cdot 15 = 945,\\
b_3 &= 945\cdot 15\cdot 63 = 893025,\\
b_4 &= 893025\cdot 31\cdot 255 = 7059362625.
\end{align*}
\]

Each product is a `u128` value. A branch index of \(5\) is not a row.

A width-\(n\) vector is an integer below \(2^n\), for \(n\in\{0,1,2,3,4\}\). There are \(\sum_{n=0}^{4} 2^n=31\) vectors and \(\sum_{n=0}^{4} 4^n=341\) ordered pairs. On each pair, `plus` with zero is the identity from either side, and `plus` is zero exactly when the two vectors are equal. `unpack` then `encode` returns the integer, which is the inverse below \(2^n\). The same widths have \(\sum_{n=0}^{4} 2^n=31\) additive truth tables, and each agrees with the dot product against its coefficient vector. A fifth bit is not a row.

The coordinate pairs are \((h,k)\in\{(0,0),(0,1),(1,0)\}\). A linear window is a linear map \(\mathrm{Bits}(k+1)\to \mathrm{Bits}\, h\times\mathrm{Bits}\, k\). There are

\[
2^{(h+k)(k+1)}\in\{1,4,2\}
\]

such maps, \(7\) in all, and \(1+8+2=11\) basis images. Each map sends some nonzero vector into \(K\), the set of points whose second coordinate is zero. One map inside the class: on \((0,1)\), both basis images are the nonzero coordinate. The sum of those two domain bits is nonzero and lands at zero, hence in \(K\). The pair \((1,1)\) is not a row.

A Boolean cube on a pair has \(N=2^{h+k}\) points and \(N^3\) bits. The cubes are \(2+256+256=514\), and they store \(2+2048+2048=4098\) bits. Exactly \(1+2+2=5\) of them are trilinear: invariant under the two adjacent swaps, and additive in the last slot. Of those, \(1+2+1=4\) vanish on \(K\times K\times K\). Each contraction of a null form by a point of \(K\) is bilinear, vanishes on \(K\times K\), and equals the two-coordinate readout

\[
b(x,y)=\mathrm{dot}(c,y_2)\oplus b(0_h,x_2;y),
\]

where \(c\) is the coefficient vector of \(z\mapsto b(x_1,0_k;0_h,z)\). That is \(5\) contraction rows. The remaining trilinear form lives on \((1,0)\) and is true only at \((e,e,e)\). It does not vanish on \(K\). Contraction by the nonzero point of \(K\) is true at \((e,e)\), so the \(K\times K\) hypothesis of `low_rank` fails, and the contraction has \(2\) rows while \(2^{2\cdot 0}=1\).

At \(j=0\), an admissible list has length at most \((2^2-1)(2^2-1)=9\) and entries in \(\{0,1\}\). There are \(\sum_{L=0}^{9} 2^L=1023\) such lists, and \(8194\) entries. Each sum is at most \(9=b_1\). At \(j=1\), admissible lists may have length up to \((2^3-1)(2^4-1)=105\) and entries at most \(b_1=9\). The census keeps only lengths \(0\), \(1\), and \(2\): \(1+10+100=111\) lists and \(210\) entries. Each of those sums is at most \(18\), which is at most \(b_2=945\). A list \((9,9,9)\) at \(j=1\) is admissible and its sum is \(27\le 945\), and it is not a census row. A length-\(10\) list at \(j=0\) is not admissible.

The entry-slot cost is \(341+11+4098+8404\). The receipt `PeelCandidateBounds.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim on every codimension and the claim on every count list remain the Lean proof.

## Atlas summary

Source: [der_16214_peel_candidate_bounds.md](atlas_summaries/der_16214_peel_candidate_bounds.md).

The Lean module `Computation.PeelCandidateBounds` is unchanged. In binary coordinates adapted to a null subspace of codimension \(k\), a \((k+1)\)-window avoiding the radical supplies a nonradical null-subspace point. Every contraction there factors through two \(k\)-bit row coordinates. A nonzero symmetric bilinear form vanishing on \(K \times K\) has a nonzero row annihilating \(K\). The product bounds include \(9\), \(945\), \(893025\), and \(7059362625\). The receipt allows only `propext` and `Quot.sound`. This census does not claim every codimension or every count list.

The Rust census is `code/rust/math/information_theory/succession/peel_candidate_bounds.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Widths, branch products, and list entries stay integers, and the products are `u128` values. No floating value is formed.

- Task: check the zero laws and the encode-unpack inverse, the four branch products, every linear window, every trilinear Boolean cube on the listed pairs, and the listed count lists. Comparison class: bit widths \(0\) through \(4\) (\(31\) vectors and \(341\) pairs); branch indices \(1\) through \(4\); coordinate pairs \((0,0)\), \((0,1)\), and \((1,0)\) only; \(7\) linear windows and \(514\) Boolean cubes on those pairs, of which \(5\) cubes are trilinear; every admissible count list at \(j=0\) (\(1023\) lists); and at \(j=1\) only lengths \(0\) through \(2\) (\(111\) lists). Cost: \(341\) vector pairs, \(11\) basis images, \(4098\) cube bits, and \(8404\) list entries. A fifth bit is not a row. A pair \((1,1)\) is not a row. A branch index of \(5\) is not a row. A \(j=1\) list of length \(3\) is not a row.

On the widths, `plus` with zero is the identity from either side, `plus` is zero exactly on equals, and `encode` and `unpack` are inverses below \(2^n\). The \(31\) additive truth tables match the coefficient readout used by the row code. The branch values are \(9\), \(945\), \(893025\), and \(7059362625\). Each of the \(7\) windows sends some nonzero vector into \(K\). Four of the five trilinear forms vanish on \(K\), and each contraction of those forms by a point of \(K\) reconstructs through two \(k\)-bit coordinates. The other form, on \((1,0)\), does not vanish on \(K \times K\) after contraction by the nonzero point of \(K\), and that contraction has two rows while \(2^{2\cdot 0}=1\). Every admissible list at \(j=0\) and every listed list at \(j=1\) has sum at most the next branch product.

One window inside the class, not a census of every codimension: on \((0,1)\), send both basis vectors of the \(2\)-bit window to the nonzero coordinate. Their sum is the nonzero domain vector whose image is zero, hence in \(K\).

The dossier is `dag/derivations/08_spine/der_16214_peel_candidate_bounds.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/PeelCandidateBounds.json`. The claim for every codimension, and the claim for every count list, stay the Lean proof.
