# U0 to Hamilton–Jacobi

**Status:** Working Paper Draft (`ana_001_to_hamilton_jacobi`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_hamilton_jacobi.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Virtual Work from Difference](../ana_001_to_dynamics/virtual_work_from_difference.md)

---

## Scope and Terms

This working paper organizes the Hamilton–Jacobi action-equation reading line in `experiments/ana_001_to_hamilton_jacobi/`. Starting from the `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, zero test `N(x, y) := Z(D(x, y))` and witnessed difference `A(x, y) := ¬N(x, y)` in [`virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md) and [Genesis §§1–2](../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md)), it separates two Hamilton–Jacobi forms—a finite least-cost edge-append recurrence and a smooth endpoint action PDE—while keeping both distinct from the classical equations of motion in [`../ana_001_to_dynamics/paper.md`](../ana_001_to_dynamics/paper.md).

---

## 1. Zero Test and Signed-Residual Separation `[HJ-01]`

Supply $N(x, x)$ for all $x$. For a base $x$ and an allowed variation family $v \mapsto x_v$, $\mathsf{AllNull}(x)$ holds iff $Z(D(x, x_v))$ for every allowed $v$. Retaining only the Boolean zero verdict does not recover signs: with $D(x, y) = y - x$ and $Z(r) \iff r = 0$, the shifts $0 \to 1$ and $0 \to -1$ share the same nonzero verdict while carrying opposite residuals.

## 2. Finite Optimal-Action Recurrence `[HJ-02]`

On a time-layered comparison system, let $S_k(x)$ denote an attained least action among allowed histories from a supplied start to state $x$ at layer $k$, and let $K_k(x, y)$ denote the cost of an allowed edge $x \to y$. Under additive history cost, Markovian legality/cost dependence on the predecessor report, and attainment of inner and outer minima,

$$
S_{k+1}(y) = \min_{x:\, x \to y} \bigl(S_k(x) + K_k(x, y)\bigr),
$$

with the minimum taken over reachable allowed predecessors. Splitting any allowed history into prefix and final edge shows that replacing the prefix by an attaining minimum lowers or preserves total cost, while concatenating an attaining prefix with an attaining final edge meets the bound. Handing forward the predecessor state and least cost suffices to compute $S_{k+1}(y)$; an explicit minimizing path witness may be stored separately.

## 3. Smooth Endpoint Hamilton–Jacobi Equation `[HJ-03]`

On the unforced smooth terms of [`virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md) (§§4–5)—an open real coordinate domain, $L \in C^2$, $C^2$ trajectories, local smooth Legendre inverse $v = v(t, q, p)$ of $p = L_v$, and one smooth branch of stationary paths reaching each nearby terminal event $(t, x)$ ($t > a$) from fixed initial event $(a, q_0)$—define $S(t, x)$ as the action along that branch. Because the interior first variation vanishes on stationary paths, varying the endpoint $(\delta t, \delta x)$ yields $dS = p(t) \cdot dx - H(t, x, p(t))\,dt$ and the continuous endpoint equation

$$
\partial_t S + H(t, x, \nabla_x S) = 0.
$$

Conversely, for a $C^2$ solution $S$ with $p = \nabla_x S$ and $\dot x = H_p$, differentiating in $x$ gives $\dot p = -H_x$ and $\dot S = p \cdot \dot x - H$ along characteristics.

## 4. One-Step Bellman Comparison `[HJ-04]`

For a compact fixed velocity set $V$, a $C^1$ function $S$, and one-step edge cost $h L(t, x, v) + o(h)$, requiring a discrete Bellman update to reproduce $S(t, x)$ to $o(h)$ yields the local paper identity

$$
S_t + \sup_{v \in V}\bigl(\nabla S \cdot v - L(t, x, v)\bigr) = 0,
$$

matching the smooth Hamiltonian where the smooth Legendre velocity attains the supremum.

## 5. Verification Status and Recorded Counterexamples `[HJ-05]` `[HJ-06]`

- **Lean vs. paper boundary (`HJ-05`):** [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean) checks the finite edge-append recurrence (`best_append`, integer costs with attained witnesses across indexed history types; pinned Lean 4.33.0 toolchain, 12 public theorems cited in the source note). The continuous endpoint equation, characteristic calculation, and one-step Bellman comparison remain paper derivations.
- **Recorded counterexamples (`HJ-06`):**
  1. *Dropped extension test:* Two prefixes yield the same report $x$ with costs $0$ and $1$, where only the cost-$1$ prefix permits an edge $x \to y$ of cost $0$. Keeping the coarse report and cost $0$ predicts $0$ while every legal full history costs $1$; repair requires refining the report to preserve extension legality or retaining history.
  2. *Non-differentiable pointwise minimum:* Stationary branches need not minimize, and distinct stationary paths can reach the same endpoint with distinct momenta; where two smooth branches cross with distinct gradients, their pointwise minimum fails to be differentiable. Global branch existence, finite-update convergence, and non-smooth solution semantics remain open.

**Bound:** This working paper does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

