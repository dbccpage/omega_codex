# Opposition to G14

Reader 2. The covering theorem is not a classifier. The two readings that break G11–G13 break G14 as well if they are imported, and a restored ceiling breaks it on its own.

## Far-exterior abstention does not attach

`thickened_affine_dyadic_covering_bound` at `fm/lean/WitnessedDifference/WdpBatch6.lean:126-129` concludes

\[
L \le (N : \mathrm{Int}) \cdot (2 \cdot \mathrm{eps})
\]

from `cellWidth ≤ 2*eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`. There is no `y`, no `DECIDE_0`, and no `ABSTAIN_NO_RULE`. A reading that abstains on the far exterior under `c0 + 2*eps < c1` is a reading of the classifier at lines 56–62, not of this bound.

Under that separation hypothesis the classifier decides the outer rays. Grafting abstention on those rays onto the cover bound does two false things at once: it misstates the `if`, and it adds a verdict the covering conclusion does not have. G14 breaks if its statement mentions abstention. The bound is an inequality under the three hypotheses above.

## The cast to Int is not a rational carrier

`N` is a `Nat`. `cellWidth`, `eps`, and `L` are `Int`. The product is integer multiplication after the cast `(N : Int)`. The Rat twins agree on the shape of the inequality. Rust on `Rat` computes no ceiling. Agreement is not a change of carrier.

The card `tfq_0581_wdp_affine_thickening_conjecture.md:44` still says "rational threshold centers" in the sentence that now also states this inequality. That adjective belongs to the other carrier. Calling `thickened_affine_dyadic_covering_bound` a rational-carrier theorem retargets the cited module onto `fm/lean/Archive/WdpBatch6.lean` or onto the archive Rat file. G14 falls if the packet does that. It stands if the conclusion stays the Int inequality and the citation stays the Int file.

## Ceiling

The killed cover shape is \(2 + \lceil (c_1-c_0)/\varepsilon \rceil\). No copy of the theorem states it. Restoring that ceiling, even while correctly refusing far-exterior abstention and correctly keeping the Int carrier, still breaks G14. The proved conclusion has no ceiling function.
