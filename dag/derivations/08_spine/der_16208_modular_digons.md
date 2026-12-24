# DER-16208: Graph colouring and cut thresholds on finite two-complexes

- **Statement** For every p at least two, a graph with m edges gives m(p-1) digons. On the residue face checker their cost is m(p-2) plus the monochromatic-edge count. At p=2 it is the complement of cut size. The rational dual certificate is in DER-12910. The Rust census checks moduli 2 through 4, vertex counts 0 through 3, every edge list of length 0 through 2 whose endpoints are strictly below that vertex count, and every assignment of that length with each label strictly below the modulus (9648 rows): each such row has face count m(p-1) and unsatisfied-face count m(p-2) plus the monochromatic-edge count, and at p=2 the unsatisfied-face count plus the cut size equals m; that census does not claim every graph or every modulus.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-58 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `digon_cost`, `complex_cost`, `reduction_size`, `colouring_reduction`, or `binary_cut_cost`. It does not close the rational dual certificate in DER-12910.
- **Counterexamples / Excluded Scope** countermodel: modulus 1, or modulus 5 or greater. obstructs: reading the census as every modulus. countermodel: vertex count 4 or greater. obstructs: reading the census as every graph. countermodel: an edge list of length 3 or greater. obstructs: reading the census as every edge list. countermodel: an endpoint equal to the vertex count. obstructs: reading an index outside the vertex set as an endpoint. countermodel: a label equal to the modulus, or an assignment whose length is not the vertex count. obstructs: reading that assignment as a row. countermodel: the rational dual certificate. obstructs: reading this census as a close of DER-12910.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/ModularDigons.lean) · [Rust census](../../../code/rust/math/information_theory/succession/modular_digons.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/ModularDigons.json)

## Census

An edge is an ordered pair \((u,v)\) of vertex indices. On a row both indices are strictly below the vertex count \(n\), so loops are included. An edge list of length \(m\) is an ordered \(m\)-tuple of such pairs. An assignment is a list of \(n\) labels, each strictly below the modulus \(p\).

For each edge the digons are one face per target \(r\) with \(1\le r\le p-1\):

\[
\bigl([(u,1),\ (v,p-1)],\ r\bigr).
\]

The residue and the two counts are

\[
\mathrm{lhs}(u,v)=(\mathrm{label}(u)+(p-1)\,\mathrm{label}(v))\bmod p,
\]

\[
\mathrm{faces}(m)=m(p-1),
\qquad
\mathrm{unsat}(m)=m(p-2)+\bigl|\{e:\mathrm{label}(e_1)=\mathrm{label}(e_2)\}\bigr|.
\]

At \(p=2\) the cut predicate is \(\mathrm{label}(i)=1\), and

\[
\mathrm{unsat}(m)+\mathrm{cut}(m)=m.
\]

The ordered pairs at vertex count \(n\) number \(n^2\). The lists of length \(0\), \(1\), and \(2\) number \(1+(n^2)+(n^2)^2\):

\[
n=0:\ 1,\qquad n=1:\ 3,\qquad n=2:\ 21,\qquad n=3:\ 91.
\]

Assignments number \(p^n\). The rows are

\[
\sum_{p=2}^{4}\sum_{n=0}^{3}\bigl(1+(n^2)+(n^2)^2\bigr)\,p^n=9648.
\]

By modulus: \(p=2\) has \(819\) rows, \(p=3\) has \(2656\), and \(p=4\) has \(6173\). By vertex count, across those moduli: \(n=0\) has \(3\), \(n=1\) has \(27\), \(n=2\) has \(609\), and \(n=3\) has \(9009\). The cut check uses the \(819\) rows at \(p=2\). Modulus \(5\), vertex count \(4\), and edge-list length \(3\) are not rows.

On the row with modulus \(3\), edge \((0,1)\), and assignment \((0,1)\), the residue is \(2\). One of the two targets is missed, the edge is not monochromatic, and \(m(p-2)\) is \(1\).

On the row with modulus \(2\), edges \((0,1)\) and \((0,0)\), and assignment \((0,1)\), the loop is monochromatic and the other edge is cut. The unsatisfied-face count is \(1\) and the cut size is \(1\), which sum to \(2\).

The receipt `ModularDigons.json` records Lean 4.33.0. It allows `propext` and `Quot.sound` on `diff_zero`, `mismatch_interval`, `digon_cost`, `complex_cost`, `reduction_size`, `colouring_reduction`, and `binary_cut_cost`. This note does not add a theorem. The claim on every graph and every modulus remains the Lean proof. DER-12910 is not closed.

## Atlas summary

Source: [der_16208_modular_digons.md](atlas_summaries/der_16208_modular_digons.md).

The Lean module `Computation.ModularDigons` is unchanged. For a modulus \(p\ge 2\) and an edge \(uv\), the construction attaches \(p-1\) digons, one for each target \(1,\ldots,p-1\), along \(u\) followed by the reverse of \(v\). The residue of an assignment on that face is \((\mathrm{label}(u)+(p-1)\mathrm{label}(v))\bmod p\). A face is unsatisfied when the residue misses the target. `reduction_size` says a list of \(m\) edges gives \(m(p-1)\) digons. `complex_cost` says the unsatisfied-face count is \(m(p-2)\) plus the number of monochromatic edges. `binary_cut_cost` says that at \(p=2\) the unsatisfied-face count plus the cut size equals \(m\), where an edge is cut when the endpoints differ on \(\mathrm{label}=1\). The receipt allows only `propext` and `Quot.sound`. The rational dual certificate stays in DER-12910.

The Rust census is `code/rust/math/information_theory/succession/modular_digons.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Moduli, endpoints, labels, residues, and counts stay integers. No floating value is formed. No second complex is stored.

- Task: check the face count and the unsatisfied-face cost. Comparison class: moduli \(p\) from \(2\) through \(4\); vertex counts \(n\) from \(0\) through \(3\); every edge list of length \(0\) through \(2\) whose endpoints are strictly below \(n\); every assignment of length \(n\) with each label strictly below \(p\). That is \(9648\) rows (\(819+2656+6173\)). Cost: one face count, one unsatisfied-face count, one monochromatic count, and the two equalities on each row. Modulus \(5\) is not a row. Vertex count \(4\) is not a row. An edge list of length \(3\) is not a row.
- Task: at \(p=2\), check that the unsatisfied-face count plus the cut size equals \(m\). Comparison class: the \(819\) rows of the class with modulus \(2\). Cost: one cut count and one sum on each of those rows. The mathematical cost is the unsatisfied-face count.

One row inside the class, not a census of every graph: modulus \(3\), edge \((0,1)\), assignment \((0,1)\). The residue is \(2\), so one of the two digons is unsatisfied, and \(m(p-2)\) plus the monochromatic count is \(1\). At modulus \(2\), edges \((0,1)\) and \((0,0)\) with assignment \((0,1)\) have one unsatisfied face and cut size \(1\), which sum to \(m\). The identities at every modulus and every graph remain the Lean proof. This census does not close DER-12910.

The dossier is `dag/derivations/08_spine/der_16208_modular_digons.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/ModularDigons.json`. The claim for every graph and every modulus stays the Lean proof.
