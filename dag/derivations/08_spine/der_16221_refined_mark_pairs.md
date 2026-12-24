# DER-16221: Natural pair bijection for mixing with recorded mark origins

- **Statement** Refine each mixed mark by its previous slot and axis. Compatible ordered pairs in the output split equivariantly into two copies of the input pairs, with both inverse equations. Cross-source pairs cancel in sign-opposite pairs. Forgetting origins recovers the cardinality obstruction for ordinary pairs. The Rust census checks `copy_compatible` on every pair of the 24 names with label in \(\{0,1\}\), slot and axis booleans, and history in \(\{[],[\mathsf{false}],[\mathsf{true}]\}\), and on every pair of output bits (2304 rows), with the name map the identity; checks that the compatible ordered pairs are exactly the 48 pairs that agree on slot, axis, and history, including the 24 diagonal pairs and both orders of the remaining pairs, and that the 264 ordered pairs with equal labels but unequal slot, axis, or history stay incompatible; checks that `split` and `join` are inverses on each of the 96 compatible mixed pairs and on both copies of each of the 48 compatible input pairs; checks that the identity renaming and the renaming that swaps labels 0 and 1 and preserves slot, axis, and history satisfy `split_natural` on every mixed compatible pair (192 rows), while a map that flips the slot fails `sameSlot` on all 24 names and is not used as a renaming; checks `cross_cancels` for every output bit, every ordered pair of distinct source bits, and every \(a\) and \(b\) in \(\{-2,-1,0,1,2\}\) (100 rows) and `same_source_survives` for every output bit, every source bit, and those \(a\) and \(b\) (100 rows); records that for output false, both sources false, and \(a=b=1\) the cross sum is 2; and checks `chart_size`, which does not read names, on every pair of points with coordinates in \(\{-2,-1,0,1,2\}\) (625 rows), while a history of length 2 is not a row, a coordinate of 3 is not a row, and every carrier, every renaming, and every integer pair stay in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the pair bijection on every carrier. This note records the finite census. It does not replace `copy_compatible`, `split_join`, `join_split`, `split_natural`, `cross_cancels`, `same_source_survives`, or `chart_size`. It does not re-count the fixed points of an ordinary pair carrier.
- **Counterexamples / Excluded Scope** countermodel: two names with the same label and different slots. They are not compatible. obstructs: reading compatibility from the label. countermodel: the map that flips the slot and preserves label, axis, and history. `sameSlot` fails on all 24 names. obstructs: treating that map as a renaming, or reading `split_natural` for it. countermodel: output false, both sources false, and \(a=b=1\). The cross sum is 2, not 0. obstructs: reading `cross_cancels` when the source bits are equal. countermodel: a history of length 2. It is not a carrier row. obstructs: reading the 24 names as every history. countermodel: the coordinate 3. It is not a chart row. obstructs: reading `chart_size` as every integer pair. countermodel: an arbitrary carrier, an arbitrary renaming, and an integer pair outside the window. The census does not construct them. obstructs: reading the census as those quantified statements.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/RefinedMarkPairs.lean) · [Rust census](../../../code/rust/math/information_theory/succession/refined_mark_pairs.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/RefinedMarkPairs.json) · [readout note](obligation_derivations/readout.md)

## Source, assumptions, result, checks, unresolved

The source is `fm/lean/Math/WitnessedDifference/RefinedMarkPairs.lean`. The receipt allows only `propext` and `Quot.sound`. The census assumes the operations written in that file and exact integer arithmetic. The intended result is the finite census in the statement, not a second proof for every carrier. The check is the Rust test target above. Unresolved here, and left in Lean: every carrier, every renaming, and every integer pair. The ordinary-pair fixed-point count stays in the readout note.

## Census

A name is \((\ell,s,\alpha,h)\). The carrier uses one occurrence for each

\[
\ell\in\{0,1\},\quad s,\alpha\in\{\mathsf{false},\mathsf{true}\},\quad h\in\{[],[\mathsf{false}],[\mathsf{true}]\}.
\]

That product is \(2\cdot 2\cdot 2\cdot 3=24\). The name map sends each occurrence to itself. A history of length 2 is not one of these rows.

\[
\mathrm{copy}(o,a)=(\ell_a,\ o,\ \alpha_a,\ s_a :: h_a),
\]

\[
\mathrm{compatible}(a,b)\iff s_a=s_b\land\alpha_a=\alpha_b\land h_a=h_b.
\]

The label is not read. The Lean biconditional is

\[
\mathrm{compatible}(\mathrm{copy}(o,a),\mathrm{copy}(o',b))\iff o=o'\land\mathrm{compatible}(a,b).
\]

The census checks it on all \(24\cdot 24\cdot 4=2304\) rows. The ordered pairs that agree on slot, axis, and history are the compatible pairs. There are \(12\) such groups and \(2\cdot 2\) ordered label pairs in each group, hence \(48\) compatible ordered pairs: \(24\) on the diagonal and \(24\) off the diagonal, both orders. Among the \(2\cdot 12\cdot 12=288\) ordered pairs with equal labels, only the \(24\) diagonal pairs agree, so the other \(264\) stay incompatible.

A mixed occurrence is an output bit paired with an input occurrence. A mixed pair is compatible exactly when the two output bits agree and the input pair is compatible, hence \(2\cdot 48=96\) mixed compatible pairs. `split` keeps the input indices and sends output false to the left copy and output true to the right copy. `join` is the opposite. On both copies of each of the \(48\) input pairs, `split` after `join` returns the sum. On each of the \(96\) mixed pairs, `join` after `split` returns the pair.

The identity renaming and the label swap \(0\leftrightarrow 1\) preserve slot, axis, and history on all \(24\) names. That is \(48\) renaming-occurrence rows. Each satisfies `split_natural` on all \(96\) mixed compatible pairs, hence \(192\) rows. The map that flips the slot lands on another of the \(24\) names and fails `sameSlot` on every name. It is not a renaming, and the census runs no `split_natural` row for it.

The coefficient is the integer

\[
c(o,s)=\begin{cases}-1& \text{if }o\land s,\\ 1& \text{otherwise.}\end{cases}
\]

For \(s\neq t\) and \(a,b\in\{-2,-1,0,1,2\}\),

\[
(c(o,s)\,a)\,(c(o,t)\,b)+(c(\neg o,s)\,a)\,(c(\neg o,t)\,b)=0.
\]

That is \(2\cdot 2\cdot 25=100\) rows. For either source bit,

\[
(c(o,s)\,a)\,(c(o,s)\,b)=ab,
\]

another \(100\) rows. The distinct-source term is required. At output false, both sources false, and \(a=b=1\), both coefficients are \(1\), and the sum is \(2\).

Independently of the names, write \(|(m,n)|^2=m^2+n^2\). For points with coordinates in \(\{-2,-1,0,1,2\}\),

\[
|x+y|^2+|x-y|^2=2(|x|^2+|y|^2).
\]

There are \(5\cdot 5=25\) points and \(625\) pairs. The coordinate \(3\) is not a row. The identity does not read names. Every carrier, every renaming, and every integer pair remain outside the census.

The receipt `RefinedMarkPairs.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16221_refined_mark_pairs.md](atlas_summaries/der_16221_refined_mark_pairs.md).

The Lean module `WitnessedDifference.RefinedMarkPairs` is unchanged. A name has a label, a slot, an axis, and a history list. `copy` sets the slot to the output bit and pushes the old slot onto the history. `compatible` means equal slot, equal axis, and equal history. The label is not read. The receipt allows only `propext` and `Quot.sound`. This census does not build a second carrier. The coefficient is an integer, not a float.

The Rust census is `code/rust/math/information_theory/succession/refined_mark_pairs.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: the carrier has one occurrence for each name with label in \(\{0,1\}\), slot and axis booleans, and history in \(\{[],[\mathsf{false}],[\mathsf{true}]\}\). That is 24 names. The name map is the identity. Check `copy_compatible` on every pair of these names and every pair of output bits. Check that the compatible ordered pairs are exactly the pairs that agree on slot, axis, and history, including both orders and the diagonal, and that equal labels do not make an incompatible pair compatible. Check that `split` and `join` are inverses on every compatible mixed pair and on both copies of every compatible input pair. The renaming that swaps labels 0 and 1 and preserves slot, axis, and history, and the identity renaming, must satisfy `split_natural` on every mixed compatible pair. A map that flips the slot fails `sameSlot`; do not treat it as a renaming. For \(a\) and \(b\) each in \(\{-2,-1,0,1,2\}\), check `cross_cancels` on every output bit and every pair of distinct source bits, and check `same_source_survives` on every output bit and every source bit. Record that for output false, both sources false, and \(a=b=1\), the cross sum is 2. For coordinates in \(\{-2,-1,0,1,2\}\), check `chart_size` on every pair of points. Comparison class: those 24 names, the two output bits, the two source bits, and the integers \(-2\) through \(2\) as coefficients and as coordinates. A history of length 2 is not a carrier row. A coordinate of 3 is not a chart row. The slot-flip map is not a renaming. Cost: 24 names, 2304 `copy_compatible` rows, 48 compatible ordered pairs (24 diagonal and 24 off-diagonal, both orders), 264 equal-label incompatible pairs, 96 mixed compatible pairs, 96 `split_join` rows, 96 `join_split` rows, 48 renaming-occurrence rows, 192 `split_natural` rows, 24 slot-flip `sameSlot` failures, 0 `split_natural` rows on that map, 100 `cross_cancels` rows, 100 `same_source_survives` rows, 1 equal-source sum equal to 2, 625 `chart_size` rows, 0 history-length-2 carrier rows, and 0 coordinate-3 rows.

On this class the copy, inverse, and naturality identities hold, distinct source bits cancel, and a repeated source bit preserves the product \(ab\). The recorded equal-source sum is 2, not 0. `chart_size` holds on the 625 point pairs and does not read names. The census does not list every carrier, every renaming, or every integer pair.

The dossier is `dag/derivations/08_spine/der_16221_refined_mark_pairs.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/RefinedMarkPairs.json`. Every carrier, every renaming, and every integer pair stay the Lean proof.
