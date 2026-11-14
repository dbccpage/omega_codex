# DER-339 · Least observation cost for a hidden-chord repair

Fix a visible record and mask of [DER-338](hidden_chord_square.md) for which
both hidden completions have a repair. Give reading the chord and reading
each of the two full face parities independent natural-number prices. Reads
leave the state unchanged. Compare all finite deterministic adaptive read
trees whose leaf edits are minimum for each completion reaching that leaf.
The cost of a tree is the larger of the two sums of read prices.

The minimum worst-case cost is the cheapest of the three prices. Disjoint
successful edits require every correct tree to read at its root, so each
completion pays at least the cheapest price. Each of the three reads
separates the two completions, so any cheapest read followed by a minimum
edit attains the bound. If both minimum edits cost one in the read-price
unit, the least worst-case total is the cheapest read price plus one.
The optimum agrees with the generic adaptive optimum of [DER-340](priced_observation.md).

- [DAG JSON, node DER-339](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md).
- Lean [`PricedHiddenChordSquare`](../../../lean4/WitnessedDifference/PricedHiddenChordSquare.lean) proves `cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`, and `equal_unit_total_optimum`. Its [receipt](../../../lean4/WitnessedDifference/PricedHiddenChordSquare.verification.json) records `propext` and `Quot.sound` for all nine theorems.
- Rust [`test_editable_chord_square`](../../../code/rust/checks/checks_g08/tests/test_editable_chord_square.rs) compares the optimum and all tied cheapest first reads to direct vertex-label and policy search in 10,584 cases, covering 392 feasible pairs at 27 positive price triples. The [Lean census](../../../lean4/PricedHiddenChordSquareCensus.lean) is compared with the Rust search on one equal-minimum fixture at all 27 triples.
- [Archived Atlas source](../../finite_obstruction_calculus/local_green_global_red/priced_hidden_chord_square.md).
