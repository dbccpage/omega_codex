# G11 — statement

Carrier: `Int`, with its order and its addition.

For all `c0, c1, eps, y : Int`,

- `classify(c0, c1, eps, y) = DECIDE_0` if and only if `y ≤ c0 + eps` and `y < c1 - eps`;
- `classify(c0, c1, eps, y) = DECIDE_1` if and only if `c1 - eps ≤ y` and `c0 + eps < y`;
- otherwise `classify(c0, c1, eps, y) = ABSTAIN_NO_RULE`.

The two positive clauses are disjoint: `y < c1 - eps` and `c1 - eps ≤ y` cannot hold together.

## Hypotheses

None beyond the four integers and the two conjunctions. In particular the statement does not assume `c0 < c1`, `eps ≥ 0`, or `c0 + 2*eps < c1`.

## Countermodel

Stronger reading, taken from the comment at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 51–55: a reading outside the declared bands abstains.

Take `c0 = 0`, `c1 = 4`, `eps = 1`, `y = -5`.

Then `c0 + eps = 1` and `c1 - eps = 3`. Both `-5 ≤ 1` and `-5 < 3` hold, so the first clause returns `DECIDE_0`.

The same `y` lies outside both noise intervals `[c0 - eps, c0 + eps] = [-1, 1]` and `[c1 - eps, c1 + eps] = [3, 5]`. The stronger reading says this point abstains. The branches say it is `DECIDE_0`.

## What the countermodel obstructs

It obstructs the inference from "the point is outside both thickened centers" to `ABSTAIN_NO_RULE`. Exterior position is not a Term of the abstain clause. Abstain is only the failure of both conjunctions.
