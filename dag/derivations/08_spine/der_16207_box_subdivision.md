# DER-16207: Dyadic refinement of a finite three-dimensional box

- **Statement** Each level-(n+1) cell has a unique parent and octant, and the summed geometric volume of the eight children equals the parent volume. The Rust census checks every parent cell at levels 0 through 3 and every octant (4680 pairs) and every cell at levels 1 through 4 (4680 cells): each pair satisfies locate(child(parent, octant)) = (parent, octant) and each cell equals child(locate(cell)), and for exponents 0 through 12 it checks 8 * 8^n = 8^(n+1); that census does not claim every level.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-10706 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `locate_child`, `child_locate`, or `volume_conservation`. It does not supply a smooth metric.
- **Counterexamples / Excluded Scope** countermodel: parent level 4 or greater. obstructs: reading the cell census as every level. countermodel: volume exponent 13 or greater. obstructs: reading the power check as every exponent. countermodel: a coordinate equal to \(2^n\). obstructs: reading an index outside the level-n grid as a cell. countermodel: an octant coordinate equal to 2. obstructs: reading a bit outside \{0, 1\} as an octant. countermodel: a limit of these refinements toward a smooth metric. obstructs: reading the integer volume identity as that limit.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/BoxSubdivision.lean) · [Rust census](../../../code/rust/src/spine/succession/box_subdivision.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/BoxSubdivision.json)

## Census

A cell at level \(n\) is a triple \((x,y,z)\) of integers with \(0\le x,y,z<2^n\). An octant is a triple \((a,b,c)\) with each coordinate in \(\{0,1\}\).

\[
\mathrm{split}(i,b)=2i+b,
\qquad
\mathrm{parent}(j)=\lfloor j/2\rfloor,
\qquad
\mathrm{side}(j)=j\bmod 2.
\]

\[
\mathrm{child}(p,b)
=(\mathrm{split}(p_x,a),\mathrm{split}(p_y,b),\mathrm{split}(p_z,c)),
\]

\[
\mathrm{locate}(q)
=\bigl((\mathrm{parent}(q_x),\mathrm{parent}(q_y),\mathrm{parent}(q_z)),
(\mathrm{side}(q_x),\mathrm{side}(q_y),\mathrm{side}(q_z))\bigr).
\]

The two round trips are

\[
\mathrm{locate}(\mathrm{child}(p,b))=(p,b),
\qquad
\mathrm{child}(\mathrm{locate}(q))=q.
\]

The volume denominator is the integer \(8^n\). One cell at level \(n\) is one part in \(8^n\) of the unit cube, so each of the eight children is one part in \(8^{n+1}\). Their denominators match when

\[
8\cdot 8^n=8^{n+1}.
\]

The parent counts are \((2^n)^3=8^n\):

\[
n=0:\ 1,\qquad n=1:\ 8,\qquad n=2:\ 64,\qquad n=3:\ 512.
\]

The total is \(1+8+64+512=585\). Each parent has eight octants, so the pairs are

\[
n=0:\ 8,\qquad n=1:\ 64,\qquad n=2:\ 512,\qquad n=3:\ 4096.
\]

The total is \(8+64+512+4096=4680\). The cells at level \(n+1\) are \((2^{n+1})^3=8^{n+1}\), the same four counts, so the cell check is also \(4680\) rows. Levels \(1\) through \(4\) are those rows. Parent level \(4\) is not a row.

The volume check does not enumerate those cells. It checks the integer power identity at each exponent from \(0\) through \(12\):

\[
8^0=1,\qquad 8^{12}=68719476736,\qquad 8\cdot 8^{12}=8^{13}=549755813888.
\]

That is \(13\) exponents. Exponent \(13\) is not a row.

On the pair inside the class with parent \((1,0,1)\) at level \(1\) and octant \((1,1,0)\), the child is \((3,1,2)\). Quotient and remainder by \(2\) return the same parent and octant.

The receipt `BoxSubdivision.json` records Lean 4.33.0. It allows `propext` and `Quot.sound` on `locate_child` and `child_locate`, and `propext` on `volume_conservation`. This note does not add a theorem. The claim on every level remains the Lean proof.
