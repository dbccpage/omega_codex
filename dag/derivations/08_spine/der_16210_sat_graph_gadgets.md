# DER-16210: CNF and the clocked tableau reduce to 3-colouring and MAX-CUT

- **Statement** A CNF instance reduces to one not-all-equal triple per clause and literal occurrence. Exactly 15 graph edges per triple suffice for 3-colouring and six edges per triple for MAX-CUT with threshold five per triple. Both equivalences compose with DER-16200. The Rust census, on atoms {0, 1}, checks each formula of 0 through 2 clauses whose clauses have 0 through 2 literals (463 formulas), where the colour-block edge count is 15 times the triple count and the cut-block edge count is 6 times the triple count, and checks every ordered triple of those four literals under every Boolean assignment of the two atoms (256 rows), where the cut score is at most 5 and equals 5 exactly when the good/NAE condition holds; that census does not claim every CNF, leaves the general 3-colouring bijection in Lean, and does not re-check the DER-16200 composition for every machine.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-53 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `output_size`, `block_cut`, `nae_to_colour`, `sat_to_three_colour`, `sat_to_maxcut`, or `machine_to_graphs`. It does not claim every CNF.
- **Counterexamples / Excluded Scope** countermodel: a formula of three clauses. obstructs: reading the census as every CNF. countermodel: a clause of three literals. obstructs: reading every clause length as a row. countermodel: atom 2. obstructs: reading the carrier as every set of atoms. countermodel: a literal function that identifies a literal with its opposite. obstructs: reading the cut rows as every literal function in `block_cut`. countermodel: a proper 3-colouring that is not an edge count. obstructs: reading the edge count as the colouring bijection. countermodel: an arbitrary machine and clock in `machine_to_graphs`. obstructs: reading the census as the DER-16200 composition for every machine.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/SATGraphGadgets.lean) · [Rust census](../../../code/rust/math/information_theory/succession/sat_graph_gadgets.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/SATGraphGadgets.json)

## Census

Atoms are \(\{0,1\}\). A literal is a pair \((i,s)\) with sign \(s\in\{\bot,\top\}\). There are four literals. A clause of length \(k\le 2\) is an ordered list, so the clause shapes are

\[
\sum_{k=0}^{2} 4^{k}=1+4+16=21.
\]

A formula of length \(n\le 2\) is an ordered list of those clauses, so the formulas are

\[
\sum_{n=0}^{2} 21^{n}=1+21+441=463.
\]

For a clause \(c\), the chain places one triple on each literal occurrence, and the clause itself adds the triple \((\mathrm{flag}(c),\bot,\bot)\). The triple count of a formula \(f\) is therefore

\[
|f|+\sum_{c\in f}|c|.
\]

Across the \(463\) formulas that count is \(2451\). Each triple contributes the fifteen edges of `colourBlock` and the six edges of `cutBlock`, and the lists are not deduplicated. The colour-edge count is \(15\cdot 2451=36765\). The cut-edge count is \(6\cdot 2451=14706\).

The cut block of a triple \((x,y,z)\) is the three opposite pairs and the triangle \((x,y),(y,z),(z,x)\). Under an atom assignment \(a\), the value of a literal is \(a(i)\) when the sign is positive and the opposite bit when the sign is negative. The score is the number of block edges whose endpoints differ. `good` holds when a literal and its opposite differ. `nae` holds when the three values are not all equal. The checked equivalence is

\[
\mathrm{score}\le 5\qquad\text{and}\qquad\mathrm{score}=5\iff \mathrm{good}(x)\land\mathrm{good}(y)\land\mathrm{good}(z)\land\mathrm{nae}.
\]

The cut rows are the \(4^{3}=64\) ordered triples under the \(2^{2}=4\) assignments, hence \(256\) rows. On this class `good` holds on every row: `val` always flips the opposite sign. Exactly two of the four literals are true under any one assignment, so the monochrome triples number \(2\cdot 2^{3}=16\) per assignment and \(64\) in all. Those rows score \(3\). The other \(192\) rows score \(5\).

A formula of three clauses still meets the edge identity and is not a row. A clause of three literals is not a row. Atom \(2\) is not an atom of a row. A literal function outside `val` is not a cut row, so this census does not witness `block_cut` for every function on literals. No row searches for a proper 3-colouring, and no row runs `machine_to_graphs`.

One formula inside the class: the clause \((0,\top),(0,\bot)\) followed by the empty clause. The triple count is \(2+2+0=4\), with \(60\) colour edges and \(24\) cut edges. Under \(0\mapsto\top\) and \(1\mapsto\bot\), the triple on \((0,\top)\) three times scores \(3\), and \((0,\top),(0,\bot),(1,\top)\) scores \(5\).

The receipt `SATGraphGadgets.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim on every CNF, the colouring bijection, and every machine remains the Lean proof.

## Atlas summary

Source: [der_16210_sat_graph_gadgets.md](atlas_summaries/der_16210_sat_graph_gadgets.md).

The Lean module `Computation.SATGraphGadgets` is unchanged. A literal is an atom paired with a sign. `clauses` places one not-all-equal triple on each clause and one triple on each literal occurrence. `output_size` says the colour blocks of a triple list have `15` edges per triple and the cut blocks have `6` edges per triple. `block_cut` says the cut score of one triple is at most `5`, and equals `5` exactly when each literal disagrees with its opposite and the three literal values are not all equal. The receipt allows only `propext` and `Quot.sound`. The general 3-colouring bijection stays `nae_to_colour`. The composition with DER-16200 stays `machine_to_graphs`. This census does not replay that composition for every machine.

The Rust census is `code/rust/math/information_theory/succession/sat_graph_gadgets.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Atoms, signs, edge counts, and cut scores stay integers. No floating value is formed. No second colouring search is stored.

- Task: check the gadget sizes. Comparison class: atoms \(\{0,1\}\), the four literals, and every formula of length \(0\) through \(2\) whose clauses have length \(0\) through \(2\). That is \(463\) formulas, carrying \(2451\) triples, \(36765\) colour edges, and \(14706\) cut edges. Cost: one triple count and the two edge counts on each formula. A formula of three clauses is not a row. A clause of three literals is not a clause of a row.
- Task: check the cut threshold. Comparison class: every ordered triple of those four literals and every Boolean assignment of the two atoms. That is \(256\) rows. Cost: one cut score on each row, compared with \(5\) and with the good/NAE condition. A literal function that sends a literal and its opposite to the same bit is not a row.

On this class every atom assignment separates a literal from its opposite, so `good` holds on all \(256\) rows. The score is \(5\) on \(192\) rows and \(3\) on the other \(64\). One formula inside the class, not a census of every CNF: the clause \((0,\top),(0,\bot)\) followed by the empty clause. It has four triples, \(60\) colour edges, and \(24\) cut edges. Under the assignment \((0\mapsto \top, 1\mapsto \bot)\), the monochrome triple on \((0,\top)\) scores \(3\), and the triple \((0,\top),(0,\bot),(1,\top)\) scores \(5\).

The dossier is `dag/derivations/08_spine/der_16210_sat_graph_gadgets.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/SATGraphGadgets.json`. The claim for every CNF, the colouring bijection, and every machine stays the Lean proof.
