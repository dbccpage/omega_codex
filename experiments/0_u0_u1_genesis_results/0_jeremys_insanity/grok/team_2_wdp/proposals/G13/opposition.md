# Opposition to G13

Reader 2. The overlap theorem is `thickened_affine_boundary_abstains` at `fm/lean/WitnessedDifference/WdpBatch6.lean:86-92`. It abstains when `c1 - eps ≤ y` and `y ≤ c0 + eps`. It does not assume separation. The attack is on anyone who moves that abstain onto the far exterior, or who retypes the interval as a rational-carrier theorem.

## Separation empties the overlap, and the far exterior stays decided

Assume `c0 + eps < c1 - eps`, which is the same separation as `c0 + 2*eps < c1`. The closed interval \([c_1-\varepsilon,\, c_0+\varepsilon]\) is then empty. No integer `y` satisfies both bounds, so the overlap theorem has no witness. Vacuous abstention on an empty interval is not a populated abstain set, and it is not abstention on a ray.

Concrete integers: `c0 = 0`, `c1 = 6`, `eps = 1`. Then `c0 + eps = 1` and `c1 - eps = 5`. The overlap demand `5 ≤ y ≤ 1` has no solution. The far point `y = -20` is not in that empty interval. It meets `y ≤ 1` and `y < 5`, so `classifyThickenedAffine` returns `DECIDE_0`. The gap point `y = 3` fails both decision branches, because `3 ≤ 1` is false and `5 ≤ 3` is false, so the verdict is `ABSTAIN_NO_RULE`. That gap point lies in \((1,5)\). It is not a point of the overlap hypothesis, and it is not far.

A reading that says "under separation, abstain on the far exterior" swaps the empty overlap for the rays the `if` decides. G13 breaks if it makes that swap. It stands if the abstain hypothesis remains `c1 - eps ≤ y ≤ c0 + eps`, and if it says that this interval is empty when `c0 + eps < c1 - eps`.

## Int order is not a Rat theorem

The bounds in the theorem are `Int` inequalities. Emptiness is emptiness in `Int`. The Rat twins use the same two comparisons on `Rat`, and Rust uses them on `Rat`. Those are other files. The active card's "rational threshold centers" wording does not retype lines 86–88.

Calling the overlap abstain a rational-carrier theorem fails in both regimes. Under separation there is no Int point in the interval to transport onto `Rat`. Off separation, a rational point of the interval need not be an integer point. Either way, the cited statement is the Int theorem. G13 falls if its carrier is changed to `Rat` in order to match the card's adjective.
