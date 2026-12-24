# DER-16213: Lossless disjoint recodings and singleton calibration

- **Statement** A finite integer matrix preserves disjointness exactly when its rows have at most one nonzero entry. Such a map is lossless exactly when each column is nonzero. Common weighted singleton calibration suffices for a common scale on all inputs. Eight fixed pairs obstruct the ordinary ordered-pair mixing bijection. The Rust census checks each of the 107 matrices with row count and column count from 0 through 2 and entries in {-1, 0, 1}: preservation holds on the 47 sparse matrices and fails on the other 60 by two standard basis vectors, and on each sparse matrix losslessness on entries in {-1, 0, 1} holds exactly when every column is nonzero (21 hold, 26 fail); each fixed count from 0 through 8 has square different from 8; the census does not claim every integer matrix or every natural number, and calibrated_scale stays in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-10302 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `preserves_iff_sparse`, `lossless_iff_columns`, `calibrated_scale`, or `pair_fixed_point_obstruction`. It does not claim every integer matrix. It does not claim every natural number.
- **Counterexamples / Excluded Scope** countermodel: a third row. obstructs: reading the census as every integer matrix. countermodel: a third column. obstructs: reading every column count as a row. countermodel: an entry of 2. obstructs: reading every integer entry as a row. countermodel: a fixed count of 9. obstructs: reading the obstruction check as every natural number. countermodel: the weighted scale `calibrated_scale`. obstructs: reading the census as that identity.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/DisjointMatrix.lean) · [Rust census](../../../code/rust/math/information_theory/succession/disjoint_matrix.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/DisjointMatrix.json)

## Census

A census matrix has \(r\) rows and \(c\) columns, with \(r,c\in\{0,1,2\}\), and each entry in \(\{-1,0,1\}\). The shapes are \(3\cdot 3=9\). The matrices are

\[
\sum_{r=0}^{2}\sum_{c=0}^{2} 3^{rc}=107.
\]

A row is sparse when it is zero or has one nonzero entry. There are \(1+2c\) such rows. The sparse matrices are

\[
\sum_{r=0}^{2}\sum_{c=0}^{2}(1+2c)^{r}=47.
\]

The other \(60\) matrices have a row with two nonzero entries. On that row, let the nonzero columns be \(i\) and \(j\). The standard basis vectors \(e_i\) and \(e_j\) are disjoint. Their images are the corresponding columns, and both are nonzero at that row, so the images are not disjoint. Preservation on inputs with entries in \(\{-1,0,1\}\) holds on the \(47\) sparse matrices and fails on these \(60\).

On a sparse matrix the column condition is exact for those same inputs. Every column is nonzero on \(21\) matrices:

\[
\begin{align*}
c=0 &\colon 1+1+1=3,\\
c=1 &\colon (3^{r}-1)_{r=0}^{2}=0+2+8=10,\\
c=2 &\colon (5^{r}-2\cdot 3^{r}+1)_{r=0}^{2}=0+0+8=8.
\end{align*}
\]

The other \(26\) sparse matrices have a zero column. That column's basis vector and the zero vector have the same image and are not equal, so the map is not lossless. On the \(21\) matrices with every column nonzero, equal images of census inputs imply equal inputs.

The fixed-count obstruction is the Lean inequality \(n\cdot n\neq 2(0\cdot 0+2\cdot 2)\). The right-hand side is \(8\). The census rows are \(n\in\{0,1,2,3,4,5,6,7,8\}\), and

\[
n^{2}\in\{0,1,4,9,16,25,36,49,64\}.
\]

None of these nine squares is \(8\). Each row costs one multiplication. A fixed count of \(9\) gives \(81\neq 8\) and is not a row.

The entry-slot cost is \(\sum 3^{rc}\cdot rc=363\). One matrix has at most \(2\cdot 2=4\) slots.

One matrix inside the class: \(\begin{pmatrix}1&1\\1&-1\end{pmatrix}\). It is not sparse. The inputs \((1,0)\) and \((0,1)\) are disjoint, and the images are \((1,1)\) and \((1,-1)\). The sparse matrix \(\begin{pmatrix}1&0\\0&-1\end{pmatrix}\) has both columns nonzero, and the image of \((x,y)\) is \((x,-y)\). The sparse matrix \(\begin{pmatrix}1&0\\-1&0\end{pmatrix}\) misses the second column: \((0,1)\) and \((0,0)\) have the same image.

A third row is not a row. A third column is not a row. An entry of \(2\) is not a row. No row evaluates `calibrated_scale`.

The receipt `DisjointMatrix.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim on every integer matrix, the claim on every natural number, and the common scale remain the Lean proof.

## Atlas summary

Source: [der_16213_disjoint_matrix.md](atlas_summaries/der_16213_disjoint_matrix.md).

The Lean module `WitnessedDifference.DisjointMatrix` is unchanged. A finite integer matrix preserves disjointness exactly when each row has at most one nonzero entry. On that sparse class, the map is lossless exactly when every column is nonzero. `calibrated_scale` gives one common scale from common weighted singleton calibration, and it stays in Lean. `pair_fixed_point_obstruction` says no natural number squares to \(2(0\cdot 0+2\cdot 2)=8\). The receipt allows only `propext` and `Quot.sound`. This census does not claim every integer matrix or every natural number.

The Rust census is `code/rust/math/information_theory/succession/disjoint_matrix.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Entries and dimensions stay integers. No floating value is formed.

- Task: check preservation against sparsity, the column condition against losslessness, and the fixed-count obstruction. Comparison class: row counts \(0\) through \(2\), column counts \(0\) through \(2\), entries in \(\{-1,0,1\}\). That is \(\sum_{r=0}^{2}\sum_{c=0}^{2} 3^{rc}=107\) matrices. Inputs used for the finite lossless and preservation checks have the same entries. Fixed counts run from \(0\) through \(8\), nine rows. Cost: each matrix contributes \(rc\le 4\) entry slots, and the class has \(363\) of them; each fixed row is one product compared with \(8\). A third row is not a row. A third column is not a row. An entry of \(2\) is not a row. A fixed count of \(9\) is not a row.

On this class, \(47\) matrices are sparse and \(60\) are not. Preservation holds on the sparse matrices. On each of the other \(60\), the two standard basis vectors at a row's two nonzero columns are disjoint, and their images are not. Among the sparse matrices, every column is nonzero on \(21\) and some column is zero on \(26\). Losslessness on the census inputs holds on exactly those \(21\). A zero column sends its basis vector and the zero vector to the same image. For each fixed count from \(0\) through \(8\), the square is one of \(0,1,4,9,16,25,36,49,64\), never \(8\).

One matrix inside the class, not a census of every integer matrix: \(\begin{pmatrix}1&1\\1&-1\end{pmatrix}\). The inputs \((1,0)\) and \((0,1)\) are disjoint, and the images \((1,1)\) and \((1,-1)\) are not. The sparse matrix \(\begin{pmatrix}1&0\\0&-1\end{pmatrix}\) keeps both columns nonzero. The sparse matrix \(\begin{pmatrix}1&0\\-1&0\end{pmatrix}\) misses the second column.

The dossier is `dag/derivations/08_spine/der_16213_disjoint_matrix.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/DisjointMatrix.json`. The claim for every integer matrix, the claim for every natural number, and the common scale stay the Lean proof.
