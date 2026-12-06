# Opposition to G12

Reader 2. Two readings break the soundness packet. Both are rejected by `thickened_affine_cell_soundness` at `fm/lean/WitnessedDifference/WdpBatch6.lean:67-81`.

## The neighborhood is not an abstain region for the far exterior

The theorem assumes `c0 + 2*eps < c1` and `-eps ≤ e ≤ eps`. It concludes that `c0 + e` is `DECIDE_0` and `c1 + e` is `DECIDE_1`. A hostile reading uses the narrow hypothesis as if it were the whole decision rule: anything that is not a noisy sample of a center, in particular a far exterior point, abstains.

That reading is false under the same separation hypothesis. Keep `c0 = 0`, `c1 = 10`, `eps = 2`, so `0 + 4 < 10`. The point `y = -50` is not of the form `c0 + e` for `|e| ≤ 2`. The definition at lines 56–62 still classifies it. `-50 ≤ 2` and `-50 < 8`, so the verdict is `DECIDE_0`. The point `y = 50` is `DECIDE_1` because `8 ≤ 50` and `2 < 50`. Silence in G12 about these points is not an abstain theorem. The `if` already decides them.

G12 may state only the two noisy samples. It may not add a third conclusion that the complement abstains. Under separation the complement of the two centers includes decided rays and an open gap. Collapsing that complement to `ABSTAIN_NO_RULE` erases the rays.

## The Int theorem is not the Rat twin

The cited binders are `c0 c1 eps e : Int` at line 67. The Rat twin states the same shape at `fm/lean/Archive/WdpBatch6.lean:77-80`, with carrier `Rat`. Rust evaluates the same two branches on `Rat` and computes no ceiling. A packet that calls the Int soundness theorem a rational-carrier theorem has swapped the file.

The absolute-value hypothesis on Int is the pair `-eps ≤ e` and `e ≤ eps`. It is not a Rat absolute value, and it does not admit `e = 1/2` unless that value is rejected for being off the carrier. Branch agreement does not license the swap.

G12 stands only as the Int statement: separation plus a bounded integer error puts `c0 + e` on `DECIDE_0` and `c1 + e` on `DECIDE_1`. It falls if the far exterior is declared an abstain set, or if the cited carrier becomes `Rat`.
