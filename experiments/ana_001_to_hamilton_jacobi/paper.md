# U0 to Hamilton–Jacobi

**Status:** Consolidated Working Paper (`ana_001_to_hamilton_jacobi`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_hamilton_jacobi.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Virtual Work from Difference](../ana_001_to_dynamics/virtual_work_from_difference.md) · [Dynamics Working Paper](../ana_001_to_dynamics/paper.md) · [Python Implementation](code/hamilton_jacobi.py) · [Python Tests](code/tests/test_hamilton_jacobi.py) · [Lean 4 Module](lean4/HamiltonJacobi.lean)

---

## Start and Source Provenance

Starting from the `U0` comparison in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md)—two maps $D : X \to X \to R$ and $Z : R \to \mathrm{Prop}$ testing whether a comparison registers as zero via $N(x, y) := Z(D(x, y))$ and $A(x, y) := \neg N(x, y)$—specifying what varies, what is held fixed, and how a variation produces a signed scalar response supports two Hamilton–Jacobi forms. One composes attained finite costs on a time-layered graph; the other differentiates the endpoint action of a smooth family of stationary trajectories.

The source reading recorded in [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) and [`virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md) draws on the two archives at checkout revision `390666474738618844c1e81340a08f6ebf44ee05`. Genesis §§1–2 distinguish a missing input, an empty word, a mark, and a supplied carrier, and record the comparison, zero predicate, and equivalence terms used for a report quotient; see [Genesis §§1–2](../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md).

**Boundary with the dynamics line:** The Euler–Lagrange and Hamilton equations of motion, area-preserving state-plane flows, and the Noether translation example reside in [`../ana_001_to_dynamics/paper.md`](../ana_001_to_dynamics/paper.md). This document treats the Hamilton–Jacobi action equation and finite optimal-action recurrence without collapsing either into the equations-of-motion line.

---

## 1. Zero Test and Signed-Residual Separation `[HJ-01]`

Keep the diagonal zero test $N(x, x)$ for every $x$. For a base $x$ and an allowed variation family $v \mapsto x_v$,

$$
\mathsf{AllNull}(x) \quad \Longleftrightarrow \quad \forall v,\, Z(D(x, x_v)).
$$

Retaining only the Boolean zero verdict does not recover signs: with $D(x, y) = y - x$ and $Z(r) \iff r = 0$, the shifts $0 \to 1$ and $0 \to -1$ share the same nonzero verdict (`False`) while carrying opposite signed residuals $+1$ and $-1$. A decoder from the Boolean zero verdict alone cannot separate $+1$ from $-1$.

---

## 2. Finite Optimal-Action Recurrence `[HJ-02]`

Pass to attained cost on a time-layered comparison system (`virtual_work_from_difference.md` §3). Let $S_k(x)$ denote an attained least action among allowed histories from a supplied start to state $x$ at layer $k$, and let $K_k(x, y)$ denote the cost of an allowed edge $x \to y$. The finite least-cost edge-append recurrence is

$$
S_{k+1}(y) = \min_{x:\, x \to y} \bigl(S_k(x) + K_k(x, y)\bigr),
$$

with the minimum taken over reachable allowed predecessors. Any allowed history splits into a prefix and a last edge. At a fixed predecessor, replacing the prefix by an attaining minimum lowers or preserves the sum, so minimizing over predecessors lower-bounds every allowed full history; concatenating an attaining prefix with an attaining last edge meets that bound.

The report handed forward is the least cost at the predecessor together with the state needed to test legality and incremental cost of the next edge. Retaining a particular minimizing history is not needed to compute $S_{k+1}(y)$; a path witness may be retained separately, and unreachable endpoints remain outside the value domain.

---

## 3. Smooth Endpoint Hamilton–Jacobi Equation `[HJ-03]` `[HJ-07]`

On the unforced smooth terms of [`virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md) (§§4–5), a local smooth Legendre inverse $v = v(t, q, p)$ of $p = L_v(t, q, v)$ defines the phase-space Hamiltonian

$$
H(t, q, p) = p \cdot v(t, q, p) - L\bigl(t, q, v(t, q, p)\bigr),
$$

with differential $dH = v \cdot dp - L_q \cdot dq - L_t\,dt$ and canonical equations $\dot q = H_p$, $\dot p = -H_q$.

Passing to endpoint comparison from a fixed initial event $(a, q_0)$, suppose one smooth branch of stationary paths reaches each nearby terminal event $(t, x)$ with $t > a$, and define $S(t, x)$ as the action along that branch. A terminal change $(\delta t, \delta x)$ induces fixed-time variation $\eta(t) = \delta x - \dot q(t)\,\delta t$ at the old endpoint plus moving-limit term $L(t)\,\delta t$. Because the interior first variation vanishes on a stationary path and the initial event $(a, q_0)$ is fixed, the remaining boundary expression is $\delta S = p(t) \cdot \delta x - H(t, x, p(t))\,\delta t$, giving $dS = p(t) \cdot dx - H(t, x, p(t))\,dt$ and the continuous endpoint equation

$$
\partial_t S + H(t, x, \nabla_x S) = 0.
$$

Conversely, on a $C^2$ solution $S$ with $p = \nabla_x S(t, x)$ and $\dot x = H_p(t, x, p)$, differentiating the endpoint equation in $x$ gives $S_{xt} + S_{xx} H_p + H_x = 0$; applying the chain rule gives $\dot p = -H_x$, and along the characteristic $\dot S = p \cdot \dot x - H$.

### Explicit 1D Free-Particle Endpoint Witness `[HJ-07]`

For a one-dimensional free particle of mass $m > 0$ starting at $x_0$ at time $0$, the stationary path to $(t, x)$ ($t > 0$) is straight, with endpoint action

$$
S(t, x) = \frac{m(x - x_0)^2}{2t}.
$$

Its partial derivatives are

$$
S_x = \frac{m(x - x_0)}{t}, \qquad S_t = -\frac{m(x - x_0)^2}{2t^2},
$$

which satisfy $\partial_t S + \frac{S_x^2}{2m} = 0$ identically. Clearing denominators by $2 m t^2$ yields the exact integer polynomial identity $m(-m\Delta^2) + (m\Delta)^2 = 0$ with $\Delta = x - x_0$.

---

## 4. One-Step Bellman Consistency `[HJ-04]` `[HJ-07]`

For a compact fixed velocity set $V$, a $C^1$ function $S$, and a one-step edge cost $h L(t, x, v) + o(h)$ uniform for $v \in V$ on an edge from $(t - h, x - hv)$ to $(t, x)$, uniform expansion gives

$$
S(t - h, x - hv) = S(t, x) - h\bigl(S_t + \nabla_x S \cdot v\bigr) + o(h).
$$

Requiring a discrete Bellman update to reproduce $S(t, x)$ to $o(h)$ and dividing by $h > 0$ yields the local consistency equation

$$
S_t + \sup_{v \in V}\bigl(\nabla_x S \cdot v - L(t, x, v)\bigr) = 0.
$$

Where the velocity selected by the smooth Legendre branch attains the supremum, that restricted Hamiltonian agrees with $H(t, x, \nabla_x S)$ from §3. This paper calculation checks the sign and local equation of the finite update.

For the 1D free-particle action $S(t, x) = m(x - x_0)^2 / (2t)$ with $L(v) = \frac{1}{2} m v^2$ and step $0 < h < t$, the finite Bellman candidate excess satisfies the exact rational identity

$$
S(t - h, x - hv) + h\,\frac{m v^2}{2} - S(t, x) = \frac{m h t}{2(t - h)}\left(v - \frac{x - x_0}{t}\right)^2,
$$

which equals $0$ at the Legendre velocity $v^* = (x - x_0)/t = S_x / m$ and is strictly positive whenever $v \neq v^*$.

---

## 5. Terms (`holds_on`)

The two Hamilton–Jacobi forms rely on distinct sets of terms:

- **Finite-recurrence terms (§2):** The task is to minimize the cost of reaching $y$ at layer $k + 1$. The comparison class is all allowed histories from the given start with that endpoint and time label. Cost is the sum of edge costs. Edge legality and incremental cost depend only on information retained at the predecessor, and histories to $x$ extend by any allowed edge $x \to y$. The inner and outer minima are attained. These terms hold for a finite layered graph with finitely many histories and at least one allowed history to the requested endpoint; unreachable endpoints stay outside the value domain.
- **Continuous endpoint terms (§§3–4):** An open real coordinate domain, $L \in C^2$, $C^2$ trajectories, and a local smooth Legendre inverse $v = v(t, q, p)$ of $p = L_v$ (locally supplied when $L_{vv}$ is invertible). Paths are smooth in the terminal data and in the running time enough to differentiate the moving-endpoint integral. The selected branch gives a single action value. The characteristic derivation additionally uses $S \in C^2$, and the one-step consistency expansion uses $S \in C^1$ with a compact velocity set $V$.

---

## 6. Checked, Executable, and Paper Boundary `[HJ-05]`

- **Paper vs. mechanized boundary:** The continuous endpoint equation, moving-endpoint variation, characteristic ODEs, and $o(h)$ Bellman consistency calculation are paper derivations. No physical trial of a force or virtual displacement was performed.
- **Upstream Lean 4.33.0 check ([`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)):** Checks the finite `best_append` recurrence for integer costs and arbitrary indexed history types with attained witnesses, together with virtual-work equivalences in namespace `HamiltonNoether` (12 public theorems, zero `sorry`):
  - No axioms (4): `apart_irrefl`, `witnessed_apart_has_distinct_endpoints`, `fiber_collision_precludes_readback`, `zero_bit_cannot_read_signed_difference`;
  - `[propext]` (1): `finite_change_can_detect_a_stationary_variation`;
  - `[propext, Quot.sound]` (3): `cocycle_gives_anchored_coordinates`, `two_edge_momentum_match`, `best_append`;
  - `[propext, Classical.choice, Quot.sound]` (4): `stationary_iff_all_residuals_zero`, `virtual_null_iff_all_residuals_zero`, `restricted_variation_misses_residual`, `kinetic_action_change`.
- **Package-local Lean 4.33.0 formalization ([`lean4/HamiltonJacobi.lean`](lean4/HamiltonJacobi.lean)):** Standalone Core Lean 4.33.0 library (no Mathlib, zero `sorry`, 12 public theorems in namespace `HamiltonJacobi`) mechanizing `apart_irrefl`, `witnessed_apart_has_distinct_endpoints`, `fiber_collision_precludes_readback`, `zero_report_loses_sign` (no axioms); `hj_coarse_report_countermodel`, `hj_refined_report_recovers_exact_cost` (`[propext]`); `best_append`, `layered_step_attained` (`[propext, Quot.sound]`); and `crossing_branches_distinct_slopes`, `free_particle_cleared_pde_identity`, `free_particle_discrete_bellman_cleared_identity`, `free_particle_bellman_minimality_cleared` (`[propext, Classical.choice, Quot.sound]`).
- **Executable Python checks ([`code/hamilton_jacobi.py`](code/hamilton_jacobi.py), [`code/tests/test_hamilton_jacobi.py`](code/tests/test_hamilton_jacobi.py)):** Exact `int`/`Fraction` dynamic programming solver (`solve_layered_hj`) with path witnesses and unreachable-node exclusion, signed-residual collision witness, coarse-report countermodel, crossing-branch witness, and exact rational verification of the 1D free-particle PDE and discrete Bellman excess identities.

---

## 7. Recorded Counterexamples and Open Questions `[HJ-06]`

1. **Dropped extension test:** Two prefixes give the same coarse report $x$ with costs $0$ and $1$, where only the cost-$1$ prefix permits the edge $x \to y$ of cost $0$. Keeping the coarse report and its least cost $0$ predicts total cost $0$ while every allowed full history to $y$ costs $1$ (so cost $0$ is unattained by any legal continuation). Refining the report to preserve the extension test—or retaining the relevant history—recovers the exact least cost $1$.
2. **Non-differentiable pointwise minimum:** A stationary branch may fail to minimize, so the least-cost recurrence and the stationary endpoint action in §3 require distinct selection terms. Distinct stationary paths can reach the same endpoint with distinct momenta and actions; for instance, the two free-particle branches $S_1(t, x) = m(x + 1)^2/(2t)$ and $S_2(t, x) = m(x - 1)^2/(2t)$ agree at $(1, 0)$ with value $m/2$ while having distinct slopes $+m$ and $-m$ and exchanging minimizing order across $x = 0$, so their pointwise minimum fails to be differentiable at $(1, 0)$.

Existence of a globally smooth branch, convergence of the finite updates, and semantics for non-smooth solutions remain open in this reconstruction.

---

## 8. Bound and Sources

**Bound:** This working paper does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

### Sources

- [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md), program reading line over checkout `390666474738618844c1e81340a08f6ebf44ee05`
- [`../ana_001_to_dynamics/virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md), opening and §§1, 3, 4, and 5
- [`../ana_001_to_dynamics/paper.md`](../ana_001_to_dynamics/paper.md), dynamics and Noether reading line
- [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean), upstream Lean 4.33.0 check (`HamiltonNoether`, 12 public theorems)
- [`lean4/HamiltonJacobi.lean`](lean4/HamiltonJacobi.lean), standalone package-local Lean 4.33.0 formalization (`HamiltonJacobi`, 12 public theorems)
- [`ANA-003-GEN/paper.md`](../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md), Genesis §§1–2 as cited by the virtual-work note
