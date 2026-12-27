# One Way of Seeing: Counting Sweets Into Jars

> After this page you can picture why counting alone does not give a rule for combining amounts, what two admitted laws repair that, and why the repository keeps those two laws labelled as admissions.

## The toy
Take two jars, labelled A and B, and some sweets. A "sorting" says how many sweets are in each jar. Write it as a pair, so (1, 0) means one sweet in A and none in B. The "cost" of a sorting is the plain count of sweets. To mix two sortings, add jar by jar. To compare two sortings, make the sum (u + v) and the difference (u minus v).

Two warnings about where the toy stops. First, the mathematics allows negative amounts, so "one in A and minus one in B" is a legal sorting, though sweets cannot be negative. Think of it as an IOU. Second, the toy has no square root of two in it. That appears at the end of the page and the sweets cannot show it.

## Play with it
1. Let u be one sweet in A, so (1, 0). Let v be one sweet in B, so (0, 1). Count: u costs 1, v costs 1.
2. Mix them: u + v is (1, 1), cost 2. Take the difference: u minus v is (1, minus 1), cost 2.
3. Square each cost and add: 4 plus 4 is 8. Now compare with twice the sum of the squared costs of u and v: 2 times (1 plus 1) is 4. They disagree by 4. Counting does not conserve this quantity.
4. Try a different reading of the same sortings. Instead of counting, add up the squares of the amounts in each jar. Mix: (1, 1) gives 2. Difference: (1, minus 1) gives 2. Total 4, and twice the sum for u and v is 2 times (1 plus 1), which is 4. They agree.
5. Test whether u "depends on" v. Add any multiple of (1, minus 1) to (1, 0). The count never drops below 1. Now go the other way: add minus one times (1, 0) to (1, minus 1). You get (0, minus 1), and the count falls from 2 to 1. The dependence runs one way only.
6. Now the failure the page is named for. In the Lean file `ReadoutPlurality`, one chosen sorting (with amounts of the form a + b times the square root of two) is read two ways: by squaring each amount, and by squaring its Galois conjugate (the same amount with the sign of b flipped). Both readings are nonnegative, both conserve the comparison total, and both normalise. Yet they give the two jars weights (137, 48) and (137, minus 48), which put the jars in opposite order. The sweets cannot show this; take it from the file. Nothing in the jars says which reading is "the" reading.

## What you just noticed
Counting gives a cost, but combining two sortings changes the total cost by an amount that depends on which pair you picked. The project calls this the **counting-cost seam**. It names a **sector** for each jar and a **staging** for each sorting. The **capacity** of a staging is its cost multiplied by its own full-cost reading, which for counting is cost times cost. The reading that fails in step 3 is the plain count. The reading that passes in step 4 is the sum of squares.

Step 5 shows **one-way independence**: u is independent of v, but v is not independent of u.

Step 6 is **readout plurality**: several rules for turning a sorting into weights pass every check the project has written down, and disagree.

## What the project actually establishes
Statuses are as recorded in the DAG and the Lean files. The same seam was formalized twice: in `WitnessedDifference` (DER-76 to DER-82) and in `OmegaCodex` (DER-83 to DER-85). The README says the second sits beside the first.

| Plain statement | Status | Where |
| --- | --- | --- |
| On a declared sector list, a cost that adds over disjoint supports, scales with nonnegative numbers and ignores sign equals the counting cost (`counting_cost_forced`) | PROVED | `WitnessedDifference/CountingCost.lean`, `OmegaCodex/Core.lean` |
| Counting capacity fails conservation, with defect +4 (`counting_defect_two_sector`, `comparison_changes_total`) | PROVED | `WitnessedDifference/CountingFailure.lean`, `OmegaCodex/Core.lean` |
| Probe independence is one way (`independent_of_probe`, `independence_not_symmetric`) | COUNTERMODEL | `WitnessedDifference/CountingFailure.lean` |
| The quartic readout is not conserved; the conjugate readout reverses the sector order (`quartic_rival_not_conserved`, `conjugate_readout_reverses_order`) | COUNTERMODEL | `OmegaCodex/Bridge.lean` |
| Counting-preserving integer maps on two sectors are signed permutations (`counting_symmetries_are_signed_permutations`) | PROVED, with additivity as a hypothesis | `OmegaCodex/Core.lean` |
| Move 1, reciprocity: if u is independent of v then v is independent of u | ADMITTED, OWE-14 | `dag/derivation_dag.json` |
| Move 2, capacity conservation under comparison | ADMITTED, OWE-15 | `dag/derivation_dag.json` |
| A fixed scalar action for the square root of two | ADMITTED, OWE-16 | `dag/derivation_dag.json` |
| A readout multiplied by the square root of two scales by 2 (`Sqrt2Homogeneous`) | ADMITTED for an abstract readout, OWE-17 | `OmegaCodex/Bridge.lean` |
| Given Move 2, Move 1 follows (`law_implies_reciprocity`, `reciprocity_of_law`), and a polarized pairing is symmetric and additive (`polar_additive`, `pol_symm`) | PROVED, conditional on the law | `TwoMoves.lean`, `OmegaCodex/Recovery.lean` |
| Under the law, the square of a four-number readout sum is at most 8 (`chsh_sq_le_eight_of_law`) | PROVED, conditional on the law | `OmegaCodex/Recovery.lean` |
| The sum-of-squares capacity satisfies the law (`quadCapacity_conserves`) | PROVED | `OmegaCodex/Bridge.lean` |
| Reciprocity implies Move 2 for three or more sectors | OWED; the glossary records it as supplied and formalized nowhere | `docs/one_way_of_seeing/02_glossary.md` |

Normalising a comparison needs a scalar that squares to 2. No integer does (`int_two_mul_sq_ne_sq`, cited in the glossary), so the carrier declares pair scalars a + b times the square root of two, and `sqrt2_squares_to_two` in `OmegaCodex/Bridge.lean` checks the pair for the square root of two multiplies to 2.

## What this does not say
- Move 1 and Move 2 are not derived. They are admissions with prices. Nothing here claims counting "recovers" anything without them.
- The admissions are not named as Lean theorems. In `TwoMoves.lean` and `Recovery.lean` they are propositions (`Reciprocity`, `CapacityConservation`). The names `reciprocity_admission` and `capacity_conservation_admission` that the README gives for them did not appear in a search of `lean4/` (historical path, retired/not in current tree).
- Some lemma names use a label from physics literature (the bound on a four-number sum). The statements proved are integer inequalities. No physical claim is made on this page.
- The bound "at most 8" is a bound on a sum of four numbers under the law. It is not a statement about any experiment.
- The phase records in `docs/one_way_of_seeing/` describe "planned" and "scheduled" steps as of their writing. The receipts and the DAG are the current record.
- The sorting toy shows a failure of counting under comparison. It does not show that a sum-of-squares reading is forced.

## Try this next
Add a third jar and see whether you can still find a pair of sortings whose comparison changes the cost by a pair-dependent amount. For a harder variant, use the amounts 3 and 4 in two jars: the Lean file `ReadoutPlurality` records that the sum-of-squares total is conserved (50 against 50) and the fourth-power total is not (1348 against 2402, in its scaling).

## Words used here
- **Sector**: one of the declared places, like a jar, where an amount is recorded.
- **Staging**: a sorting, a list of amounts, one per sector.
- **Counting cost**: the sum of absolute amounts, with optional declared weights.
- **Capacity**: cost times the cost read back in full.
- **Comparison**: from two stagings, form their sum and their difference.
- **Reciprocity**: if u is independent of v, then v is independent of u.
- **Readout**: a rule that turns a staging into weights on the sectors.
- **Admission**: an assumption taken on purpose, with a stated price.

## Where this lives
- [One Way of Seeing README](../../../../dag/derivations/08_spine/one_way_of_seeing/README.md)
- [Glossary](../../../../dag/derivations/08_spine/one_way_of_seeing/02_glossary.md)
- [Master chain](../../../../dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md)
- CountingCost (`../../../../lean4/WitnessedDifference/CountingCost.lean`, historical path, not in current tree)
- CountingFailure (`../../../../lean4/WitnessedDifference/CountingFailure.lean`, historical path, not in current tree)
- ReadoutPlurality (`../../../../lean4/WitnessedDifference/ReadoutPlurality.lean`, historical path, not in current tree)
- BookkeepingObstruction (`../../../../lean4/WitnessedDifference/BookkeepingObstruction.lean`, historical path, not in current tree)
- TwoMoves (`../../../../lean4/WitnessedDifference/TwoMoves.lean`, historical path, not in current tree)
- OmegaCodex Core (`../../../../lean4/OmegaCodex/Core.lean`, historical path, not in current tree), Recovery (`../../../../lean4/OmegaCodex/Recovery.lean`, historical path, not in current tree), Bridge (`../../../../lean4/OmegaCodex/Bridge.lean`, historical path, not in current tree)
- [DAG](../../../../dag/derivation_dag.json)
- [Previous page](07_witnessed_difference.md)
