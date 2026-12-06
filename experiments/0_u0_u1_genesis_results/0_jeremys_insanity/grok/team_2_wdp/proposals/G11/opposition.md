# Opposition to G11

Reader 2. The attack is on two readings of the Int classifier. If G11 adopts either reading, the packet breaks. The brief's own sentence does not adopt them.

## Far exterior under separation

`classifyThickenedAffine` at `fm/lean/WitnessedDifference/WdpBatch6.lean:56-62` returns `DECIDE_0` when `y ≤ c0 + eps` and `y < c1 - eps`, returns `DECIDE_1` on the dual branch, and abstains only on the remainder. The docstring at lines 51–55 says abstain "on the overlap or outside the declared bands." That sentence is not the `if`.

Take the separation hypothesis `c0 + 2*eps < c1`, with `c0 = 0`, `c1 = 5`, `eps = 1`. Then `0 + 2 < 5`. The far point `y = -100` satisfies `-100 ≤ 1` and `-100 < 4`, so the first branch fires and the verdict is `DECIDE_0`. The far right point `y = 100` fails the first branch and satisfies `4 ≤ 100` and `1 < 100`, so the verdict is `DECIDE_1`. Abstain is not available on either ray.

A packet that treats "otherwise abstain" as abstention on the far exterior, once `c0 + 2*eps < c1` is assumed, contradicts the branch. Under that hypothesis `c0 + eps < c1 - eps`, so `y ≤ c0 + eps` already implies `y < c1 - eps`. The left ray, including its far end, is decided. The same redundancy decides the right ray. The abstain set that remains is the open gap, which is bounded.

G11 survives this attack only when both conjuncts stay in the definition and the far ray is not moved into `ABSTAIN_NO_RULE`.

## Int is not a rational carrier

The cited classifier quantifies over `Int` at line 56. The twin at `fm/lean/Archive/WdpBatch6.lean:66` quantifies over `Rat`. The archive copy at `atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean:58` also quantifies over `Rat`. Rust `classify_thickened_affine` at `code/rust/wdp/discrete_gauge_and_topology.rs:28` takes `Rat`. The branches match. The carriers are not the same theorem.

A half-integer reading is not an input to the Int function. The active card `tfq_0581_wdp_affine_thickening_conjecture.md:44` says "rational threshold centers." That phrase names the Rat and Rust carrier. Copying it onto G11 so that the Int `if` becomes a rational-carrier theorem retargets the cited module. Agreement of branches is not that retarget.

G11 breaks if its statement, its Lean, or its Python is typed at `Rat` while still citing the Int definition. It stands if `DECIDE_0`, `DECIDE_1`, and `ABSTAIN_NO_RULE` stay the three Int branches above, with the far exterior decided under separation.
