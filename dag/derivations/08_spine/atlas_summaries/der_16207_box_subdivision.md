# DER-16207: Rust census of dyadic box subdivision

The Lean module `WitnessedDifference.BoxSubdivision` is unchanged. A cell at level \(n\) is a triple of coordinates in \(\mathrm{Fin}(2^n)\). An octant is a triple in \(\mathrm{Fin}\,2\). On one axis, \(\mathrm{split}(i,b)=2i+b\), the parent coordinate is the integer quotient by \(2\), and the octant bit is the remainder modulo \(2\). `locate_child` says `locate(child(parent, octant)) = (parent, octant)`. `child_locate` says `child(locate(cell)) = cell`. `volume_conservation` says \(8\cdot 8^n=8^{n+1}\), where the volume denominator is \(8^n\). The receipt allows only `propext` and `Quot.sound`.

The Rust census is `code/rust/math/information_theory/succession/box_subdivision.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Coordinates, quotients, remainders, and powers stay integers. No floating value is formed. No second grid is stored.

- Task: check the two round trips. Comparison class: parent levels \(n\) from \(0\) through \(3\); every coordinate triple strictly below \(2^n\); every octant in \(\{0,1\}^3\). That is \(585\) parents (\(1+8+64+512\)) and \(4680\) pairs (\(8+64+512+4096\)). The cells at levels \(1\) through \(4\) are the same count, \(4680\). Cost: one child and one locate on each pair, and one locate and one child on each of those cells. Parent level \(4\) is not a row. A coordinate equal to \(2^n\) is not a cell at level \(n\). An octant coordinate \(2\) is not an octant.
- Task: check \(8\cdot 8^n=8^{n+1}\). Comparison class: exponents \(n\) from \(0\) through \(12\) (\(13\) exponents). Cost: one power \(8^n\), one multiplication by \(8\), one power \(8^{n+1}\), and one equality on each exponent. Exponent \(13\) is not a row.

One pair inside the class, not a census of every level: the level-\(1\) parent \((1,0,1)\) and the octant \((1,1,0)\) have child \((3,1,2)\), and locate returns that same parent and octant. At exponent \(12\), \(8^{12}=68719476736\) and \(8\cdot 8^{12}=8^{13}\). The round trip at every level, and the volume identity at every exponent, remain the Lean proof.

The dossier is `dag/derivations/08_spine/der_16207_box_subdivision.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/BoxSubdivision.json`. The claim for every level stays the Lean proof.
