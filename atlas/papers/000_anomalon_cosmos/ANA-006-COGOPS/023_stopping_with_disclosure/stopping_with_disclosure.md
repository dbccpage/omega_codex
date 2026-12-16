# Stopping after an uninformative or revealing failure

## Abstract

A reviewer pays one unit per probe and earns V on the first success. When failures look alike and V ≥ max(2,H), earlier work gives minimax additive regret H(1 − 1/V)ᴴ for a deadline of H probes. Two probes and reward three give 8/9. We identify its payoff table with restricted discrete ski rental, where additive regret and the benefit of randomization already have precedents. We then solve a two-probe game for every real reward V ≥ 2. After an unsuccessful first probe, a truthful signal arrives with the same probability q in either remaining case. The exact regret reaches its floor (V − 1)/V when q reaches 1 − 1/(V − 1)². For reward three, that happens at q = 3/4. At that point uncertainty about whether to start accounts for the entire worst-case loss. Priority of the disclosure formula remains open.

## The baseline and its ski-rental representation

The deadline H is a positive integer. The case setter chooses the first success d in {1,…,H} or chooses no success, denoted by ∞. The choice precedes the reviewer's private randomization. A successful probe pays V and ends the review. Every probe, including the successful one, costs one. Stopping requires no payment. At finite d the informed comparator takes V − d, and on the empty case it takes zero. Throughout the baseline assume V ≥ max(2,H). **Regret** is the comparator's net reward minus the reviewer's net reward on that same case. The reviewer minimizes the largest case-wise expectation, averaging over private randomness.

Until success, every observation is identical. Fixing the private coins therefore fixes a maximum number t of probes on the all-failure path. Conversely any distribution on t = 0,…,H is implementable. When d ≤ t the regret is zero. When t < d ≤ H the regret is V − d + t. On the empty case the regret is t.

For the corresponding rental problem, charge one per day and V to buy. The policy rents for t days and buys if the season continues. Allow short seasons of length d = 1,…,H and one indefinitely long season. On a short season the oracle pays d. Renting through d costs d, while buying after t < d costs t + V. On the long season the oracle buys at once and the policy pays t + V. Subtraction gives the same entries case by case. Waiting beyond day H to buy has no advantage on these seasons. Cornell's 2006 exercise already asks about minimax regret and the benefit of randomization in ski rental. The commonly studied competitive ratio uses a different numerical loss. [Cornell, exercise 10(c,f)](https://www.cs.cornell.edu/courses/cs576/2006fa/576hw2.pdf) · [Dinitz et al., *Controlling Tail Risk in Online Ski-Rental*](https://arxiv.org/abs/2308.05067)

**Baseline value.** Set u = 1 − 1/V. A private threshold T with cumulative probabilities Pr(T ≤ t) = (H/V)u<sup>H−1−t</sup> for 0 ≤ t < H and remaining mass 1 − H/V at H attains H uᴴ. To prove it, move the success from d to d + 1. The expected regret changes by (V − 1)Pr(T = d) − Pr(T < d), which vanishes for 1 ≤ d < H by the cumulative formula. Moving the last success to ∞ changes the expectation by V Pr(T = H) − (V − H), also zero. At d = 1 the regret is (V − 1)Pr(T = 0) = H uᴴ. For a matching lower bound put mass u<sup>d−1</sup>/V on each success date and uᴴ on ∞. Increasing t by one saves V − 1 when the new probe succeeds and costs one on each later case. Under these masses the expected changes cancel. Every threshold therefore has the same average as t = H, namely H uᴴ. Every mixture has some case with at least that regret.

For H = 2, V = 3 the regret vectors in order (first date, second date, empty) are (2,1,0), (0,2,1) and (0,0,2) for t = 0,1,2. Every deterministic choice has worst regret two. Mixing the thresholds with weights (4,2,3)/9 gives 8/9 in every case. Case weights (3,2,4)/9 give the matching lower bound. A setter who sees the private choice can select the largest entry of its realized row, restoring the price of two.

## What a failed probe can disclose

There are now two probes. Nature fixes first-date success, second-date success, or an empty case. Starting costs one even if both probes fail. After an unsuccessful first probe, a reader can truthfully report the remaining case or return a blank. The reviewer minimizes the largest case-wise expected regret, averaging over the reader's disclosure and the reviewer's private randomization.

**Theorem (two probes with equal disclosure rates).** Let V ≥ 2 be real and a = V − 1. In each of the two late cases the reader discloses the true case with the same probability q ∈ [0,1], independently of the reviewer's coins. The case is fixed before either draw and the first probe precedes the signal. Put q∗ = 1 − 1/a² and L = (a + 1)² − aq. For q ≤ q∗ the minimax additive regret is **a²(2 − q)/L**. For q ≥ q∗ it is **a/(a + 1)**. The expressions agree at q∗. At V = 2 the floor applies throughout.

For V = 3 the value below the breakpoint is (8 − 4q)/(9 − 2q). An optimal policy for this reward is given below.

| Probability of disclosure after failure | Probability of starting an optimal review | Probability of continuing given a blank in that policy | Worst expected regret |
|---:|---:|---:|---:|
| 0 | 5/9 | 3/5 | 8/9 |
| 1/2 | 5/8 | 2/5 | 3/4 |
| 3/4 | 2/3 | 0 | 2/3 |
| 1 | 2/3 | Blank cannot occur | 2/3 |

**Proof.** After a truthful second-date disclosure, the second probe yields an additional net payoff of a. After an empty disclosure it loses one. We may optimize over policies that act on both messages accordingly. Write p for the probability of starting and s = 1 − q. Conditional on either late case, let x be the probability of starting, receiving a blank and continuing. The blank probability s is equal in both cases, and the reader draws independently of the reviewer's coins. On the identical blank history the actor thus has the same joint continuation probability x in both cases. The feasible pairs satisfy 0 ≤ p ≤ 1 and 0 ≤ x ≤ ps. When ps > 0, continue on a blank with probability x/(ps).

| Fixed case | Expected regret | Accounting |
|---|---|---|
| First-date success | a(1 − p) | Declining to start forfeits a. |
| Second-date success | (a − 1)(1 − p) + a(ps − x) | Declining forfeits a − 1. Starting and stopping on a blank loses a against the informed comparator. |
| Empty | p + x | The first probe costs p in expectation and the second costs x. |

For q ≤ q∗, take p = (a² + 1)/L and x = (a²s − 1)/L. The breakpoint is precisely where x reaches zero. These probabilities are feasible since L − (a² + 1) = a(2 − q) and ps − x = (s + 1)/L. Substitution makes every case regret a²(2 − q)/L. For a lower bound, weight first-date success, second-date success and empty by (a + 1 − aq, a, a²)/L. These nonnegative weights sum to one. In the weighted regret both the p and x coefficients cancel. At p = x = 0 the constant evaluates to a²(2 − q)/L. Every policy therefore has some case at least this costly.

For q ≥ q∗, start with probability p = a/(a + 1) and stop on a blank, so x = 0. The first and empty regrets equal a/(a + 1). The second-date regret exceeds that value by (a²s − 1)/(a + 1), which is nonpositive here. Conversely, for every policy the larger of the first and empty regrets is at least max(a(1 − p), p). Its minimum over p is a/(a + 1). This proves the plateau and its lower bound.

## What the threshold means

For V = 3 and q = 1/2, an optimal reviewer continues on a blank with probability 2/5. At q = 3/4 it can stop on every blank. The first and empty cases then determine the price. A reviewer who rarely starts misses early successes, and one who always starts pays even on empty files.

Change only the signal law. Let second-date success always produce a blank and the empty case always disclose. The disclosure rate averaged equally over these two cases is 1/2. Now a blank identifies second-date success. Starting with probability 2/3 and continuing exactly on a blank produces regrets (2/3, 1/3, 2/3). The first and empty cases still force at least 2/3, giving the exact value. The symmetric half-disclosure experiment costs 3/4. An average across cases therefore does not specify the information carried by silence.

Rent-or-buy with expert predictions and stochastic signals are established subjects. Cardas, Perotin and Simon obtain competitive ratios when information comes from a signal's arrival time. Here a message at a fixed decision boundary identifies a remaining case or is blank, and the loss is additive regret. A general H-date extension would have to specify which future alternatives each signal distinguishes and when it becomes available. [Gollapudi and Panigrahi, *Online Algorithms for Rent-Or-Buy with Expert Advice*](https://proceedings.mlr.press/v97/gollapudi19a.html) · [Cardas, Perotin and Simon, *Ski Rental with Uniform Stochastic Signals*](https://arxiv.org/abs/2610.26214)

## Origin and finite checks

The baseline and its certificates come from the earlier Omega paper at revision `3007c12e592711caed4d98ea4362b483dd818e7a`. The general reward formula was proposed during review of the reward-three disclosure calculation. The proof covers every real V ≥ 2 and q ∈ [0,1]. A finite check reconstructs the regret of every deterministic policy from its realized probe costs and reward. It tests the upper and lower certificates at rewards 2 through 13 and rates 0, 0.01, …, 1, as well as at each reward's exact breakpoint. It also checks the unequal-rate example. [Earlier manuscript](../013_stopping_before_the_evidence_arrives/stopping_before_the_evidence_arrives.md) · [Baseline arithmetic](../../../../code/rust/cognitive_warfare/tests/actor_records.rs) · [Disclosure check](../../../../code/rust/cognitive_warfare/tests/paper_synthesis.rs)
