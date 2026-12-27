# What does it cost to tell two data apart?

Write **0** and **1** on a sheet. The task is to make one question answer differently for them and keep every standing requirement separated. Here the only standing requirement is the pair on the sheet. Choose a form with one slot, then record `mark(1)`. Ask “is `mark(□)` recorded?” The answers are **no** for 0 and **yes** for 1.

Now make a form with two slots and record `mark(1,1)`. Asking about `mark(□,□)` works too. Predict the bill under each price before reading the last two columns.

| Reading L, pair (0,1) | Items added | Sum of new-form arities |
| --- | ---: | ---: |
| Open a unary form, record it on (1) | 2 | 1 |
| Open a binary form, record it on (1,1) | 2 | 2 |
| Open a form of positive arity *k*, record it on *k* copies of 1 | 2 | *k* |

The two bills apply to the same task and comparison class. Start with the stated data, empty form, instance and rule lists, and the one required pair. Compare **all finite sequences** built from four items: add a datum, add a positive-arity form, record an instance, or add a uniform rule. A candidate must apply successfully, separate the target and preserve separation of every standing requirement. A question is a well-formed form context with at least one hole. All holes receive the same trial datum.

**Count just the items.** Every row is a least-cost solution for Reading L. With at most one item the empty stores cannot provide a distinguishing instance. Every positive integer gives a two-item solution, and a renaming that preserves arity cannot identify the results for distinct integers.

**Count items first, then new-form arity.** The lowest bill for this task is (2,1). Every valid sequence pays at least 2 items **and** at least 1 arity unit, even if it is longer. A successful sequence spending zero arity can add data, but it cannot open a form or write the first instance. A unary mark attains both bounds. Every output at (2,1) is isomorphic to the unary mark on 0. The mark on 1 is the same class under the swap of 0 and 1. The lists of instructions still differ.

## Move the target

Reading F starts with **0, 1, 2** on the sheet. Its sole standing requirement and supplied target are **(1,2)**. Keep the same four items and the same two prices. Try all three placements of a single unary mark.

| Mark placed on | Answer for 1 | Answer for 2 | Meets the requirement? |
| ---: | --- | --- | --- |
| 0 | no | no | no |
| 1 | yes | no | yes |
| 2 | no | yes | yes |

The two successful placements exchange by swapping 1 and 2 while fixing 0. The isomorphism must carry forms, arities, instances, uniform rules and the unordered requirement pairs. With items priced first and arity second, Lean classifies **every** valid F response at (2,1) in this one output class. Item count alone also attains its floor of 2 here. For example, a binary mark on (1,1) separates 1 and 2 with the same item count and a different arity. The price is doing real work in **both** readings.

The classroom check tries all unary and binary one-form, one-instance placements on each sheet. It enumerates the well-formed hole questions, then renames data only when the demanded pair is preserved. In that finite exercise L has 6 successful placements in 3 classes and F has 10 in 5. The Lean minimum proof quantifies over arbitrary list lengths and arities.

## Who picked the pair?

`Progress` gives a fresh unary response to any supplied, distinct, in-range pair in a well-formed regime whose old requirements are already separated. A richer regime can make a cheaper response possible. `RuleBridge` proves that deleting all uniform-rule items from a valid response containing one gives another valid response for the same task, with fewer items and the same arity bill.

`Rounds` counts a different object. In a successful closed run, each round imposes a fresh ordered-as-written pair with smaller endpoint first, and its response adds no datum. On *n* data, the initial requirements plus completed rounds fit among *n(n−1)/2* pairs if the initial requirements are distinct and in range. Three data allow at most three such pairs starting with no requirements. The bound gives capacity. Supplying a target, choosing prices and enacting a response remain additional work.

Lean proofs (`../../../../lean4/OmegaCodexEschaton/ResponsePrices.lean`, historical path, not in current tree) · Compiler receipt (`primitives__omega_codex_eschaton__verification__response_prices.json`, historical path, not in current tree) · Prior lesson on supplying a demand (`primitives__omega_codex_eschaton__supply_and_demand.md`, historical path, not in current tree)
