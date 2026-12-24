# DER-16205: Finite rational fibre minimax and a dual obstruction to exactness

- **Statement** The sharp uniform error budget on a finite report table is the largest half-width, attained by fibre midpoints. A positive feasible dual value rules out an exact repair for all finite rational input matrices. The Rust census checks report tables of length 0 through 3 whose entries are the seven reduced weights with numerator from -2 through 2 and denominator 1 or 2 (400 tables): the empty table has radius 0, and on each table the centre is the midpoint of the least and greatest entry, the radius is half that width, the centre fits, and when the width is positive no smaller nonnegative budget fits; that census does not decide the claim for every report table and does not instantiate the positive dual obstruction.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-8109 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `positive_obstructs`, `centre_fits`, `radius_lower`, or `finite_fibre_minimax`.
- **Counterexamples / Excluded Scope** countermodel: a report table of length 4 or greater. obstructs: reading the census as every report table. countermodel: a rational pair other than the seven reduced weights -2/1, -1/1, -1/2, 0/1, 1/2, 1/1, and 2/1, including the unreduced spelling 2/2. obstructs: reading the census as every rational entry. countermodel: the budget equal to the radius on a positive-width table. obstructs: reading "no smaller" as "the radius itself fails". countermodel: a family of two or more report tables other than the one named pair below. obstructs: reading the census as every finite family in `finite_fibre_minimax`. countermodel: a rational matrix. obstructs: reading this census as a witness for `positive_obstructs`. The imported fixture `rp2_torsion_q_vs_z_gap` has dual value 0 and is not that witness.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/FibreRadius.lean) · [Rust census](../../../code/rust/math/information_theory/succession/fibre_radius.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/FibreRadius.json)

## Census

Let a nonempty table have least entry \(\mathrm{lo}\) and greatest entry \(\mathrm{hi}\). The Lean centre and radius are

\[
\mathrm{radius} = \frac{\mathrm{hi} - \mathrm{lo}}{2}, \qquad \mathrm{centre} = \mathrm{lo} + \frac{\mathrm{hi} - \mathrm{lo}}{2}.
\]

The empty table has centre \(0\) and radius \(0\). An entry \(t\) fits when \(\mathrm{centre} \le t + \mathrm{radius}\) and \(t \le \mathrm{centre} + \mathrm{radius}\).

The seven reduced weights give

\[
\sum_{k=0}^{3} 7^k = 400
\]

tables. The entry count is

\[
1 \cdot 7 + 2 \cdot 49 + 3 \cdot 343 = 1134.
\]

Radius \(0\) occurs on the empty table, the \(7\) tables of length \(1\), and the \(7\) constant tables of each length \(2\) and \(3\): \(22\) tables. The other \(378\) tables have positive width: \(42\) of length \(2\) and \(336\) of length \(3\). On each of the \(399\) nonempty tables the width equals twice the radius. On each of the \(400\) tables the centre fits.

On a positive-width table the two extremes are entries, and \(\mathrm{hi} - \mathrm{lo} = 2 \cdot \mathrm{radius}\). A centre \(z\) and a nonnegative budget \(r\) that fit those extremes would satisfy \(z \le \mathrm{lo} + r\) and \(\mathrm{hi} \le z + r\), hence \(\mathrm{hi} - \mathrm{lo} \le 2r\). Every strictly smaller nonnegative budget is therefore impossible. The census checks the equality once per positive-width table. It does not enumerate those budgets. Budget \(0\) is compared directly: \(\mathrm{hi} > \mathrm{lo}\), so the extreme-covering interval is empty. At the radius itself the two bounds meet at the centre.

The table \(1/2\), \(1\) has width \(1/2\), radius \(1/4\), and centre \(3/4\). The centre \(3/4\) is not one of the seven weights. The table \(-2/1\), \(2/1\) has radius \(2/1\) and centre \(0\). The budget \(3/2\) is not one of the seven weights, and it leaves those extremes uncovered. That is one budget, not every budget.

One pair, not a census of families: the radii of \(-2/1\), \(2/1\) and of \(1/2\), \(1\) are \(2/1\) and \(1/4\). The larger fits both midpoints. The smaller does not fit the first table.

The receipt `FibreRadius.json` records Lean 4.33.0 and allows `propext` and `Quot.sound` on `positive_obstructs`, `lower_le`, `le_higher`, `extremes`, `centre_fits`, `radius_lower`, `largest_le`, `le_largest`, and `finite_fibre_minimax`. This note does not add a theorem. The claim on every report table, and the positive dual obstruction on every finite rational matrix, remain the Lean proof.

## Atlas summary

Source: [der_16205_fibre_radius.md](atlas_summaries/der_16205_fibre_radius.md).

The Lean module `WitnessedDifference.FibreRadius` is unchanged. `centre` is the midpoint of the least and greatest entry, and the empty table is `0`. `radius` is half that width, and the empty table is `0`. `centre_fits` says this centre meets `fits`: every entry `t` satisfies `centre ≤ t + radius` and `t ≤ centre + radius`. `radius_lower` says that a nonnegative budget which fits some centre is at least this radius. `finite_fibre_minimax` says the least nonnegative budget that fits every report in a finite family is the largest of those radii, attained by taking the midpoint on each report. The receipt allows only `propext` and `Quot.sound`.

`positive_obstructs` has no numeric matrix in the Lean file. The imported fixture `rp2_torsion_q_vs_z_gap` uses the dual witness that is constantly `0`, so its dual value is `0`. It does not witness a positive obstruction. The Rust census does not rebuild that fixture and does not claim the obstruction for every rational matrix. The obstruction stays the Lean theorem.

The Rust census is `code/rust/math/information_theory/succession/fibre_radius.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. It uses reduced rational pairs. No floating quotient is built.

- Task: check the centre and the radius on a finite set of report tables. Comparison class: ordered lists of length `0` through `3` whose entries are the seven reduced weights `-2/1`, `-1/1`, `-1/2`, `0/1`, `1/2`, `1/1`, and `2/1`. That is `400` tables. Cost: one least-and-greatest pass over the `1134` entries, then one midpoint and one half-width per table. The empty table has centre `0` and radius `0`. A constant table has radius `0` and centre equal to that constant. There are `22` tables of radius `0` and `378` of positive width. Length `4` is not a row. The unreduced spelling `2/2` is not a row. Denominator `3` is not a row. Numerator `3` is not a row.
- Task: check that the centre fits. Comparison class: the same `400` tables. Cost: one fit comparison per entry (`1134` comparisons). Each comparison is `centre ≤ t + radius` and `t ≤ centre + radius`. All `400` centres fit. A centre may leave the weight table: the midpoint of `1/2` and `1` is `3/4`, and the radius is `1/4`. Neither `3/4` nor `1/4` is one of the seven weights.
- Task: check that a positive width blocks every smaller nonnegative budget. Comparison class: the `378` positive-width tables in the same list bound. Cost: one comparison of the width with twice the radius on each of those tables, plus the budget-`0` extreme gap on each of them. The width equals twice the radius, and at that radius the two extreme-covering bounds meet at the centre. A nonnegative budget fits some centre only if twice the budget is at least the width, because the least and greatest entries both have to lie within the budget of that centre. The equality therefore rules out every strictly smaller nonnegative budget. Those budgets are not enumerated. On the table `-2/1`, `2/1` the radius is `2/1`, and the budget `3/2` leaves the extremes uncovered. The budget `3/2` is one witness, not a census of every budget.

One pair of tables, not a census of every report family: `-2/1`, `2/1` has radius `2/1`, and `1/2`, `1/1` has radius `1/4`. The larger radius fits both midpoints. The smaller radius does not fit the first table. `finite_fibre_minimax` for every finite family stays the Lean proof.

The dossier is `dag/derivations/08_spine/der_16205_fibre_radius.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/FibreRadius.json`. The claim for every report table, and the positive dual obstruction for every finite rational matrix, remain the Lean proof.
