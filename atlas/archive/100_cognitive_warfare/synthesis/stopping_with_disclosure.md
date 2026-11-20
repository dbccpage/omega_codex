# Stopping after an uninformative or revealing failure

## Abstract

A reviewer can pay one unit per probe to recover a reward V before a deadline H. A case setter fixes the first successful date, and the reviewer competes with a comparator who knows that date. When failures look alike and V ≥ max(2,H), the minimax additive regret is H(1 − 1/V)ᴴ. The payoff table is the same as discrete ski rental on a restricted set of seasons. We then give a two-probe model in which the first failure sometimes reveals whether the second probe will succeed. For reward three and disclosure probability q, the exact value falls from 8/9 to 2/3. It reaches 2/3 already at q = 3/4. The remaining cost arises from having to decide whether to make the first probe before any signal can arrive.

## The baseline and its ski-rental representation

The deadline H is a positive integer. The case setter chooses the first success d in {1,…,H} or chooses no success, denoted by ∞. The choice precedes the reviewer's private randomization. A successful probe pays V and ends the review. Every probe, including the successful one, costs one. Stopping requires no payment. At finite d the informed comparator takes V − d, and on the empty case it takes zero. Throughout the baseline assume V ≥ max(2,H). **Regret** is the comparator's net reward minus the reviewer's net reward on that same case. The reviewer minimizes the largest case-wise expectation, averaging over private randomness.

Until success, every observation is identical. Fixing the private coins therefore fixes a maximum number t of probes on the all-failure path. Conversely any distribution on t = 0,…,H is implementable. When d ≤ t the regret is zero. When t < d ≤ H the regret is V − d + t. On the empty case the regret is t.

For the corresponding rental problem, charge one per day and V to buy. The policy rents for t days and buys if the season continues. Allow short seasons of length d = 1,…,H and one indefinitely long season. On a short season the oracle pays d. Renting through d costs d, while buying after t < d costs t + V. On the long season the oracle buys at once and the policy pays t + V. Subtraction gives the same entries case by case. Waiting beyond day H to buy has no advantage on these seasons. Cornell's 2006 exercise already asks about minimax regret and the benefit of randomization in ski rental. The commonly studied competitive ratio uses a different numerical loss. [Cornell, exercise 10(c,f)](https://www.cs.cornell.edu/courses/cs576/2006fa/576hw2.pdf) · [Dinitz et al., *Controlling Tail Risk in Online Ski-Rental*](https://arxiv.org/abs/2308.05067)

**Baseline value.** Set u = 1 − 1/V. A private threshold T with cumulative probabilities Pr(T ≤ t) = (H/V)u<sup>H−1−t</sup> for 0 ≤ t < H and remaining mass 1 − H/V at H attains H uᴴ. To prove it, move the success from d to d + 1. The expected regret changes by (V − 1)Pr(T = d) − Pr(T < d), which vanishes for 1 ≤ d < H by the cumulative formula. Moving the last success to ∞ changes the expectation by V Pr(T = H) − (V − H), also zero. At d = 1 the regret is (V − 1)Pr(T = 0) = H uᴴ. For a matching lower bound put mass u<sup>d−1</sup>/V on each success date and uᴴ on ∞. Increasing t by one saves V − 1 when the new probe succeeds and costs one on each later case. Under these masses the expected changes cancel. Every threshold therefore has the same average as t = H, namely H uᴴ. Every mixture has some case with at least that regret.

For H = 2, V = 3 the regret vectors in order (first date, second date, empty) are (2,1,0), (0,2,1) and (0,0,2) for t = 0,1,2. Every deterministic choice has worst regret two. Mixing the thresholds with weights (4,2,3)/9 gives 8/9 in every case. Case weights (3,2,4)/9 give the matching lower bound. A setter who sees the private choice can select the largest entry of its realized row, restoring the price of two.

## What a failed probe can disclose

Keep H = 2 and V = 3. Only the observation after a failed first probe changes. With probability q, a trusted reader reveals which of the two remaining cases holds, either “success on the next probe” or “empty”. Otherwise it returns a blank. The probability q is public and the same on both cases. The reader draws independently of the reviewer's coins. The setter fixes the case before either draw. The reader issues nothing before the first probe. The objective still maximizes over cases, now averaging the payoff over both sources of randomness. A disclosure is assumed correct whenever it occurs.

**Theorem.** For 0 ≤ q ≤ 3/4 the exact minimax regret is (8 − 4q)/(9 − 2q). For 3/4 ≤ q ≤ 1 it is 2/3.

| Probability of disclosure after failure | Probability of starting an optimal review | Probability of continuing given a blank in that policy | Worst expected regret |
|---:|---:|---:|---:|
| 0 | 5/9 | 3/5 | 8/9 |
| 1/2 | 5/8 | 2/5 | 3/4 |
| 3/4 | 2/3 | 0 | 2/3 |
| 1 | 2/3 | Blank cannot occur | 2/3 |

**Proof.** When a reply predicts second-date success, continuing gains two additional net units. When it discloses the empty case, continuing loses one. Taking those two actions dominates any alternative at the corresponding information sets. Let p be the probability of starting. Put s = 1 − q and let x be the joint probability of starting, receiving a blank and continuing, conditional on either specified late case. A blank looks identical in both cases, so the same x applies to both. Exactly the pairs 0 ≤ p ≤ 1 and 0 ≤ x ≤ ps are feasible. When ps > 0, implement the pair by continuing on a blank with probability x/(ps).

The three expected regrets are

| Fixed case | Expected regret | Accounting |
|---|---|---|
| First-date success | 2(1 − p) | Passing up the first probe forfeits two units. |
| Second-date success | 1 + (2s − 1)p − 2x | Never starting loses one. Starting and then stopping on a blank loses two. |
| Empty | p + x | Every start pays for the first probe. Continuing on a blank pays for one more. |

If q ≤ 3/4, choose p = 5/(9 − 2q) and x = (3 − 4q)/(9 − 2q). These satisfy the feasibility inequalities and make all three regrets equal to (8 − 4q)/(9 − 2q). For a lower bound, weight the cases by (3 − 2q, 2, 4)/(9 − 2q). In their weighted regret the coefficients of both p and x vanish. The constant is precisely the proposed value, so even a privately randomized policy has a case at least that costly.

If q ≥ 3/4, take p = 2/3 and x = 0. The first and empty regrets equal 2/3. The second is (5 − 4q)/3, at most 2/3. For every policy the larger of the first and empty regrets is at least max(2(1 − p), p), which is at least 2/3. At the boundary both constructions agree. This proves the value over all policies, including randomized choices after a blank.

## What the threshold means

At q = 1/2 a reviewer who receives a blank should still sometimes investigate. At q = 3/4 it can stop on every blank. For more frequent disclosures the bottleneck is the first decision. Two cases already enforce the floor: a reviewer who rarely starts misses early successes, and one who always starts pays even on empty files. A revealing instrument available *before* the first decision would change that lower bound. An adversary able to suppress the signal selectively on second-date successes would change the calculation as well. Neither modification can be evaluated by assigning the old parameter q to the new instrument.

Rent-or-buy with expert predictions and ski rental with a randomly timed signal are established subjects. Here the signal has a truthful content, arrives at one fixed decision boundary, and may be blank. The comparator and loss specify an additive, two-date game. The calculation establishes an exact result for these terms. Priority of either closed form remains open. A general H-date disclosure model would need to specify which future alternatives each signal can distinguish and at which decisions it becomes available. [Gollapudi and Panigrahi, *Online Algorithms for Rent-Or-Buy with Expert Advice*](https://proceedings.mlr.press/v97/gollapudi19a.html) · [Cardas, Perotin and Simon, *Ski Rental with Uniform Stochastic Signals*](https://arxiv.org/abs/2610.26214)

## Origin and finite checks

The baseline and its certificates come from the earlier stopping paper at Omega Codex revision `3007c12e592711caed4d98ea4362b483dd818e7a`. This note identifies the ski-rental correspondence and derives the two-date disclosure extension. The supplementary finite check constructs regrets from realized rewards and probe costs, including all eight ways a deterministic entrant can react to the three signals. It checks the upper and lower bounds with integer arithmetic at 21 rational values of q including the threshold. The proof covers every real q in the unit interval. [Earlier manuscript](../stopping_before_the_evidence_arrives.md) · [Baseline arithmetic](../../../../code/rust/src/cognitive_warfare/tests/actor_records.rs) · [Disclosure check](../../../../code/rust/src/cognitive_warfare/tests/paper_synthesis.rs)
