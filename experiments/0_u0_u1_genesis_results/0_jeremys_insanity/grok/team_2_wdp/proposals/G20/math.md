# G20 — kill. Statement, hypotheses, countermodel

Do not convert this kill into a positive cost theorem. In particular, do not conclude that the cost is 0 or that the cost is 2.

## Statement killed

A finite separation of two points establishes a cost floor of 2.

## What is on the page

`SeedCut V` at `fm/lean/WitnessedDifference/WdpBatch6.lean:284-289` is

\[
(\mathrm{rel}, \mathrm{left}, \mathrm{right}, \mathrm{witnessed}, \mathrm{irreflexive}).
\]

`carrier_cut_challenge_floor_iff` at lines 294–310, for `obs : I → V → B`, is the equivalence of

1. a `SeedCut V` such that every related pair is separated by some observation, and
2. the existence of \(i, x, y\) with \(\mathrm{obs}\, i\, x \ne \mathrm{obs}\, i\, y\).

No hypothesis and no conclusion mentions a cost.

## Exhibit

Take a two-point carrier and one observation that separates the two points. The right-hand side of the equivalence is inhabited. The cut constructed in the proof at lines 301–308 uses inequality of that observation as `rel`. The resulting record has the five fields above and no cost field.

Python stores that cut of two points and asserts that the record has no cost field. Separating the points is the whole positive content of the exhibit. Asserting a numeric cost, including 0, would add the field the kill removes.

## Countermodel

The card sentence at `tfq_0566_wdp_bridge_o01_carrier_cut_genesis.md:44`, "an irreflexive cut between two distinct presentations requires an admission cost of at least 2", is the failed reading. The same card at line 55 says no recorded theorem has a cost in it.

The obstruction is the type. A floor of 2 would be a lower bound for a cost measure on a comparison class. `SeedCut` does not carry a cost measure. The two-point witness satisfies the separation side of the equivalence and still has nowhere to put the numeral 2 as a cost. Using 2 as the number of points does not repair that. Cardinality of the carrier was not the measure named by the killed sentence.

The same obstruction blocks a "repair" that sets the cost to 0 so that the floor fails numerically. That repair invents a cost field, which the opened structure does not have.
