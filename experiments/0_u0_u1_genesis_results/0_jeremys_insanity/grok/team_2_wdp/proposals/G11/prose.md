# G11 — two branches, otherwise abstain

AuthorityEffect: None. This note checks one `Int` classifier. It does not edit a DAG row, and it does not supply Terms to any other packet.

The parties share the carrier `Int` and the function `classifyThickenedAffine` in `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 56–62, which this reader opened. A reading `y` is `DECIDE_0` only when both `y ≤ c0 + eps` and `y < c1 - eps` hold. It is `DECIDE_1` only when both `c1 - eps ≤ y` and `c0 + eps < y` hold. Every other quadruple `(c0, c1, eps, y)` is `ABSTAIN_NO_RULE`. Those two conjunctions are the Terms. No separation, no sign on `eps`, and no bound on `y` is required for the definition itself.

The branches cannot both succeed. The first asks `y < c1 - eps` and the second asks `c1 - eps ≤ y`. The order of the `if` does not hide a second verdict.

What the parties can check is that shared branch table, including the strict side of each conjunction. `DECIDE_0` is closed on the side `c0 + eps` and open on the side `c1 - eps`. `DECIDE_1` is closed on `c1 - eps` and open on `c0 + eps`.

What the check does not support:

- The comment at lines 51–55, which says the function abstains on the overlap or outside the declared bands. The `if` does not say that. A far-left reading can take the first branch.
- Reading `DECIDE_0` as the single test `y ≤ c0 + eps`. The second conjunct is part of the definition. It is redundant only after a later separation Term is supplied, which is not this packet.
- A rational carrier. The opened function is on `Int`. The phrase "rational threshold centers" on the active card is a different carrier and is not this definition.
- A ceiling on a cover, a hash of a receipt, a field count, or institutional standing. None of those is an argument of this function.

The active card `dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md`, line 45, states the one-sided rule only under `c0 + ε < c1 - ε`. That sentence is the separated case. It is not a rewrite of lines 56–62.
