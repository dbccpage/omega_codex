# 04 · One repair for every completion

<!-- markdownlint-configure-file { "MD013": false } -->

Three teams give you lists of acceptable edits. All send the same report, “minimum cost 1.” They all price edits $a,b,c$ at 1. Cover the last row, agree with the first two teams, then uncover it.

| Completion | Feasible minimum edits |
| --- | --- |
| $x$ | $a,b$ |
| $y$ | $b,c$ |
| $z$ | $a,c$ |

Every pair can agree. The first two agree on $b$, the last two on $c$, and the first and last on $a$. The three together cannot.

**Statement.** A deterministic minimum-edit policy based on a report exists exactly when every attained report has a common optimal edit across all its completions.

**Holds on.** A finite set $X$ of feasible completions, a report $q:X\to R$, and a finite ordered menu $E$ of edits. For $x\in X$, let $O(x)\subseteq E$ be its nonempty set of optimal feasible edits. The policy must output one edit for each attained report, and it must work at every completion making that report. Each completion's optimum uses its supplied feasibility and cost.

**Extends.** The [hidden-chord pair in chapter 01](01_one_report_two_futures.md) already shows equal cost with disjoint optimal edits. The criterion here covers arbitrary finite report fibers. The three-team fixture shows why pairwise agreement on edits is insufficient once a fiber has more than two completions. The broader authorization question has its own terms. [DER-338](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) · [Authorization programme](../authorization_incompleteness/README.md)

**Counterexample.** The three rows give pairwise intersections with empty triple intersection. Also, two completions can have *different* lists and still use a single policy: give $x,y$ the same report and prescribe $b$. Identical lists are stronger than the policy asks for.

**Proof and receipt.** If a policy `d` works and $r$ is attained, then $d(r)\in O(x)$ for every $x$ with $q(x)=r$. This puts $d(r)$ in their intersection. Conversely, choose the least edit in that intersection for each attained $r$. It is feasible and optimal for every completion in the fiber, and the fixed order makes the choice deterministic. The displayed three-team case needs at least two different report values because a constant report fails on its only fiber. One added bit suffices: mark $z$ separately and choose $b$ on the unmarked fiber and $a$ on the marked one. The task is a one-shot optimum, the comparison class is deterministic policies with a single finite tag on this constant report, and cost is the number of additional tag values beyond the one available initially. The exact minimum is one additional value. [Finite replay](check_slices.py)

When applying the criterion to a new case, first try the intersection. If it is empty, name a subfamily that witnesses the failure. A one-edit rule specifies an edit under these terms. Permission to carry it out requires a separate contract. The next chapter asks how much a report must keep [when a move is repeated](05_what_survives_a_loop.md).
