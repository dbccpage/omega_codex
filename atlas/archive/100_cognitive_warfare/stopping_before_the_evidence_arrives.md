# Stopping before the evidence arrives

Two unsuccessful probes can look the same to a reviewer for very different reasons. A valuable result may need one more paid step, or there may be no result to recover. We give the exact minimax regret of this decision in a two-step review. The best deterministic rule loses two units against the informed comparison. A private randomized stopping schedule reduces the worst expected loss to eight ninths of a unit. No frequency estimate for productive cases enters the calculation.

## The decision and its comparator

Each probe costs one. The first positive result pays three and ends the task. The case fixes its first positive at step one, at step two, or beyond the two-step horizon. Before success all responses are identical. The actor may stop for zero further cost at either boundary. The comparator knows the case and earns respectively two, one or zero units of net value. Regret is this net value minus the actor's net value on the same case. A deterministic rule can be represented by the maximum number of failures it is willing to encounter, since the all-failure path is the only path with a subsequent choice.

| Maximum probes | Positive at one | Positive at two | Neither |
|---:|---:|---:|---:|
| 0 | 2 | 1 | 0 |
| 1 | 0 | 2 | 1 |
| 2 | 0 | 0 | 2 |

The entries are regrets. In particular a one-probe actor facing a second-step gain pays one and receives nothing. The comparator receives one, so the loss is two. Every row has maximum two. The claim about deterministic policies depends on what is observed before each choice. Giving an early signal that distinguishes the last two columns creates a different decision problem.

## A stopping lottery and a matching lower bound

Let the actor choose the three rows with probabilities 4/9, 2/9 and 3/9. Multiplying each column by these weights gives expected regret 8/9 on each fixed case. Conversely weight the three cases by 3/9, 2/9 and 4/9. Each deterministic row then has average regret 8/9. Every mixture of rows has that same average under these case weights and therefore has at least one column costing at least 8/9. The two equalities establish the exact unrestricted optimum. A search over a finite grid of probabilities alone would establish only the best grid point. These matching mixtures are the primal and dual certificates of a finite zero-sum game. [Von Neumann on games of strategy](https://doi.org/10.1007/BF01448847)

Any policy with private coins can be sampled on the all-failure path before the horizon, yielding a mixture of the three thresholds.

This lower bound uses cases fixed independently of the private draw. If a case setter sees the sampled threshold first, it can pick a column worth two for every realized row. The best worst-case expected regret then returns to two. The difference between these prices measures what the review schedule reveals about itself. It does not imply that randomizing an actual research review will improve its outcomes.

## The complete finite-horizon schedule

The same terms admit an exact family of prices. Take H ≥ 1 probes and a reward V ≥ max(2,H). A case sets its first success at one of the H dates or beyond the horizon. Write u = (V − 1)/V. The minimax expected regret is **H uᴴ**. To implement an optimal threshold T, place mass (V − H)/V at H. For t from 0 through H − 1 set the cumulative probability Pr(T ≤ t) = (H/V)u^(H−1−t). These numbers increase to H/V, so together with the final mass they specify a probability law. For H = 2 and V = 3 this recovers the three weights above.

Here is the upper certificate. Against a first success at d, a threshold t below d incurs regret V − d + t. A threshold reaching d incurs zero. Moving the success from d to d + 1 changes expected regret by (V − 1)Pr(T = d) − Pr(T < d), which vanishes for 1 ≤ d < H by the stated cumulative probabilities. Moving from a success at H to no success changes expected regret by V Pr(T = H) − (V − H), also zero. At d = 1 the regret is (V − 1)Pr(T = 0) = H uᴴ.

For the lower certificate, put probability u^(d−1)/V on each success date d and uᴴ on no success. Adding one probe to a deterministic threshold saves V − 1 on the newly reached date and costs one on every later date or no success. The two weighted changes cancel by construction. Every threshold therefore earns the same expected regret as always continuing, namely H uᴴ. Some fixed case must cost each policy at least that amount. This establishes the price for arbitrary H on the given reward terms and identifies how much of the guarantee survives a private draw becoming public. The latter price is min(H, V − 1): every threshold below H can miss a gain on its very next step at cost V − 1, and always continuing can spend H for no return. The zero-threshold and full-horizon policies achieve the two bounds respectively.

The situated-inquiry manuscript counts prematurely stopped sequences for a particular window rule. Here the objective, informed comparator and order of information are explicit, allowing a matching lower bound over all policies in the two-step model. The check reconstructs payoffs from rewards and costs and verifies both certificates by integer arithmetic. The enumeration checks the general certificates for horizons one through eight and integer rewards through twelve. A reviewer who receives an informative interim signal or pays for false acceptance faces a different game. [Situated inquiry](../../sources/cognitive_warfare/110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md) · [Finite checks](../../../code/rust/src/cognitive_warfare/tests/actor_records.rs)
