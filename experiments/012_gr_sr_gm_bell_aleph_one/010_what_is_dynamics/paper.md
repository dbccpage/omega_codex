# U0 to Hamilton–Jacobi

**Status:** Consolidated Working Paper (`aleph_to_dynamics`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_hamilton_jacobi.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Virtual Work from Difference](virtual_work_from_difference.md) · [Dynamics Working Paper](#u0-to-dynamics) · [Python Implementation](code/hamilton_jacobi.py) · [Python Tests](code/tests/test_hamilton_jacobi.py) · [Lean 4 Module](lean4/HamiltonJacobi.lean)

---

## Start and Source Provenance

Starting from the `U0` comparison in [virtual work from primitive difference](virtual_work_from_difference.md)—two maps $D : X \to X \to R$ and $Z : R \to \mathrm{Prop}$ testing whether a comparison registers as zero via $N(x, y) := Z(D(x, y))$ and $A(x, y) := \neg N(x, y)$—specifying what varies, what is held fixed, and how a variation produces a signed scalar response supports two Hamilton–Jacobi forms. One composes attained finite costs on a time-layered graph; the other differentiates the endpoint action of a smooth family of stationary trajectories.

The source reading recorded in [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) and [`virtual_work_from_difference.md`](virtual_work_from_difference.md) draws on the two archives at checkout revision `390666474738618844c1e81340a08f6ebf44ee05`. Genesis §§1–2 distinguish a missing input, an empty word, a mark, and a supplied carrier, and record the comparison, zero predicate, and equivalence terms used for a report quotient; see [Genesis §§1–2](../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md).

**Boundary with the dynamics line:** The Euler–Lagrange and Hamilton equations of motion, area-preserving state-plane flows, and the Noether translation example are the second part of this paper. The Hamilton–Jacobi action equation and finite optimal-action recurrence stay distinct from that equations-of-motion line.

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

On the unforced smooth terms of [`virtual_work_from_difference.md`](virtual_work_from_difference.md) (§§4–5), a local smooth Legendre inverse $v = v(t, q, p)$ of $p = L_v(t, q, v)$ defines the phase-space Hamiltonian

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

Where the velocity selected by the smooth Legendre branch attains the supremum, that restricted Hamiltonian agrees with $H(t, x, \nabla_x S)$ from §3. For a globally maximizing Legendre velocity, inclusion in $V$ suffices; if the global maximizer is unique and $V$ is compact, inclusion is also necessary. A local Legendre inverse alone does not guarantee a global maximum. For $L=v^2$, $p=12/5$, $V=\{0,1\}$, the restricted maximum is $7/5<36/25$. This is local consistency, not convergence.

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
- **Package-local Lean 4.33.0 formalization ([HamiltonJacobi.lean](lean4/HamiltonJacobi.lean)):** 26 public finite theorems cover zero-test separation, coordinate work tests, discrete momentum and quadratic action, shear and translation identities, attained recurrence, countermodels, free-particle cleared identities, and the two-clock defect. The compiler's axiom audit reports only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) where used; six theorems are axiom-free. Continuous calculus and rational optimization remain paper derivations.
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
- [`virtual_work_from_difference.md`](virtual_work_from_difference.md), opening and §§1, 3, 4, and 5
- [`paper.md`](paper.md), dynamics and Noether reading line
- [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean), upstream Lean 4.33.0 check (`HamiltonNoether`, 12 public theorems)
- [`lean4/HamiltonJacobi.lean`](lean4/HamiltonJacobi.lean), standalone package-local Lean 4.33.0 formalization (`HamiltonJacobi`, 26 public theorems)
- [`ANA-003-GEN/paper.md`](../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md), Genesis §§1–2 as cited by the virtual-work note

---

# U0 to Dynamics

The equations of motion below stay distinct from the Hamilton–Jacobi action equation in the first part of this paper.

**Status:** Working Paper Draft (`aleph_to_dynamics`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_dynamics.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Virtual Work from Difference](virtual_work_from_difference.md) · [Math Sheet v5](_images/v5/math_sheet_v5.md)

---

## Scope and Terms

This working paper organizes the dynamics reading line in `experiments/010_what_is_dynamics/`: from the `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, null test `N(x, y) := Z(D(x, y))`) through virtual work to discrete momentum balance, continuous Euler–Lagrange and Hamilton equations, area-preserving Hamiltonian flows on a state plane, and the free-particle Noether translation example.

The Hamilton–Jacobi action equation resides in [ana_001_to_hamilton_jacobi](paper.md), and the matrix-algebraic derivation $\delta = -i[H_0, \cdot]$ resides in [ana_001_to_finite_qm_wdp](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md). Neither is identified with the classical equations of motion below.

---

## 1. Zero Test and Virtual Comparison `[DYN-01]`

Supply $N(x, x)$ for all $x$. A witnessed difference $A(a, b) := \neg N(a, b)$ gives $a \ne b$ by substitution. For a base $x$ and an allowed family of alternatives $v \mapsto x_v$ indexed by $V_x$,

$$
\mathsf{AllNull}(x) \quad \Longleftrightarrow \quad \forall v \in V_x,\ Z(D(x, x_v)).
$$

When $R$ carries displacement vectors and a force covector $F_x : R \to W$ is supplied, paired virtual work is $\delta W_x(v) = F_x(D(x, x_v))$. The zero-displacement test agrees with the zero-work test on exhibited displacements iff their zero verdicts coincide for every $v \in V_x$ (a vertical displacement produces zero work against a horizontal force). For an additive integer comparison $D(x, z) = D(x, y) + D(y, z)$ with anchor $o$, setting $c(x) = D(o, x)$ gives $D(x, y) = c(y) - c(x)$; vector directions, covectors, and units remain separate terms.

## 2. First Variation and Discrete Momentum Balance `[DYN-02]`

On finite-dimensional real configurations $q = (q_0, \dots, q_n)$ with differentiable edge costs $K_k(q_k, q_{k+1})$, total action $\mathcal{A}(q) = \sum_{k=0}^{n-1} K_k(q_k, q_{k+1})$, and fixed-endpoint variations $v_0 = v_n = 0$, the first variation isolates interior residuals

$$
r_k = \partial_2 K_{k-1}(q_{k-1}, q_k) + \partial_1 K_k(q_k, q_{k+1}).
$$

Stationarity across all independent interior variations holds iff every $r_k = 0$, yielding incoming-equals-outgoing discrete momentum balance:

$$
p_k^{\mathrm{in}} = \partial_2 K_{k-1}(q_{k-1}, q_k) = -\partial_1 K_k(q_k, q_{k+1}) = p_k^{\mathrm{out}}.
$$

The zero test acts on the linear $\varepsilon$-coefficient of $\mathcal{A}(q + \varepsilon v) - \mathcal{A}(q)$. On a smooth stationary branch with locally invertible endpoint momentum map, the on-shell action serves as a generating function whose differential gives equality of the endpoint symplectic two-forms (paper derivation).

## 3. Continuous Euler–Lagrange and Hamilton Equations `[DYN-03]`

On an open real coordinate domain with $L \in C^2$, a $C^2$ path $q$, $v = \dot q$, $p = L_v$, and smooth compactly supported interior variations $\eta$, integrating the first variation of $\mathcal{A}[q] = \int_a^b L(t, q, \dot q)\,dt$ by parts gives

$$
\delta \mathcal{A}[q]\,(\eta) = [p \cdot \eta]_a^b + \int_a^b (L_q - \dot p) \cdot \eta\,dt.
$$

With fixed endpoints, stationarity yields $\dot p = L_q$ (or $\dot p = L_q + f$ under a supplied force covector $f$). For $f = 0$ and a local smooth Legendre inverse $v = v(t, q, p)$ of $p = L_v$ (supplied locally when $L_{vv}$ is invertible), $H = p \cdot v - L$ satisfies $\dot q = H_p$, $\dot p = -H_q$, and $\dot H = H_t$.

## 4. Area-Preserving Flows and the Noether Example `[DYN-04]` `[DYN-05]`

- **Area-preserving planar flow (`DYN-04`, [Math Sheet v5](_images/v5/math_sheet_v5.md) rows 6–7):** On a supplied state plane with conjugate coordinates $(q, p)$ and area form $\omega = dq \wedge dp$, a time-independent $C^1$ flow $X = (u, v)$ preserving every small oriented area satisfies $\partial_q u + \partial_p v = 0$, so $\alpha = u\,dp - v\,dq$ is closed; on a contractible patch $\alpha = dH$ gives $\dot q = H_p$ and $\dot p = -H_q$ (local $H$ unique up to a constant). Choosing $H = (q^2 + p^2)/2$ gives the displayed rotation; finite snapshots alone do not select a continuous generator.
- **Noether translation example (`DYN-05`, [Math Sheet v5](_images/v5/math_sheet_v5.md) rows 8–9):** For $H = p^2 / 2$, $\Phi_t(q, p) = (q + tp, p)$ commutes with translations $T_a(q, p) = (q + a, p)$, which preserve $\omega$ and $H$. Pairing translation with $\omega$ yields $dp$ and conserved momentum $p$ ($\dot p = -H_q = 0$) along stationary trajectories of $S = \int(p\dot q - H)\,dt$.

## 5. Verification, Algebraic Bridge, Counterexamples, and Refusals `[DYN-06]` `[DYN-07]` `[DYN-08]`

- **Finite Lean checks vs. Python checks vs. paper derivations (`DYN-06`):** [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean) checks finite integer equivalences (`AllNull` iff every coordinate residual vanishes), the restricted-direction counterexample, the two-edge momentum test, and the quadratic increment identity. The Python package [`code/dynamics_derivation/`](code/dynamics_derivation/__init__.py) (verified by [`code/tests/test_dynamics_derivation.py`](code/tests/test_dynamics_derivation.py)) adds exact rational and $\mathbb{Q}(i)$ executable witnesses for `(D, Z)` signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$, discrete momentum balance $p_k^{\mathrm{in}} = p_k^{\mathrm{out}}$, graph balance $z_{k+1} = z_k + d_0^\top j_k$ and cycle repair invariance, symplectic Cayley/shear preservation vs. explicit Euler inflation, Noether translation commutation, observer pairing $g_L(a,b) = L(a)^\top L(b)$ with quarter-turn $J^2 = -I$ inducing $h = g + i g(J\cdot, \cdot)$, the algebraic derivation $\delta = -i[H_0, \cdot]$, and the `(3, ±4)/5` non-descent bridge feeding [`../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md). Continuous real derivatives, Euler–Lagrange, Hamilton, area-preserving flows, and Noether's example remain paper derivations.
- **Recorded counterexamples (`DYN-07`):**
  - $K(a, b) = (b - a)^2$ at $a = q = b = 0$ has zero first variation yet action shift $2s^2 = 2$ at $s = 1$ (stationarity is strictly weaker than nearby action equality).
  - Restricted test families $(0, v)$ leave an unconstrained component $(1, 0)$ undetected.
  - $L_m = m v^2 / 2$ ($m > 0$) leaves mass $m$ undetermined by position comparisons and null verdicts alone; any affine-in-velocity $L=c(t,q)\cdot v+f(t,q)$ collapses $p=L_v=c(t,q)$ and blocks an open Legendre branch.
  - Explicit Euler stepping on $(q, p)$ with step $h$ scales area and oscillator energy by $1+h^2$ (factor $2$ at $h=\pm1$, or $h=1$ for positive steps), while non-skew linear fields fail $\partial_q u + \partial_p v = 0$; anisotropic pairings $g(Jx, y) \ne -g(x, Jy)$ block the Hermitian $\mathbb{Q}(i)$ lift.
- **Explicit refusals (`DYN-08`):** This package refuses to identify the equations of motion with the Hamilton–Jacobi action equation (see [`paper.md`](paper.md)) or with the matrix-algebraic derivation $\delta = -i[H_0, \cdot]$ on $M_d(\mathbb{Q}(i))$ (see [`../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md)). It does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.


## 6. Relational clocks and quadratic defect [HJ-08]

For supplied clock increments $h,k>0$, displacements $u,v$, and mass $m>0$, the cleared identity is

$$
u^2k(h+k)+v^2h(h+k)-(u+v)^2hk=(ku-hv)^2.
$$

Consequently, the excess of the two-step quadratic cost over the one-step cost is

$$
\frac{m u^2}{2h}+\frac{m v^2}{2k}-\frac{m(u+v)^2}{2(h+k)}
=\frac{m(ku-hv)^2}{2hk(h+k)}\geq 0.
$$

It vanishes exactly when $u/h=v/k$. With $m=2$ and $h=k=1$, histories $(1,1)$ and $(0,2)$ share endpoint displacement $2$ and elapsed time $2$, yet cost $2$ and $4$. The endpoint report cannot recover the cost of the history that actually occurred. For $S_h(x,y)=m(y-x)^2/(2h)$, minimizing $S_h(x,y)+S_k(y,z)$ over $y$ selects $y=(kx+hz)/(h+k)$ and equal rates; least action is distinct from recovering an actual history's action.

The Lean module proves cleared integer identities and the finite collision; it does not construct the rational quotient, a physical clock, mass, or a continuum. Its coordinate-test theorem quantifies over integer force lists, rather than proving the general displacement/force equivalence for arbitrary physical variation families. The shear and translation statements are finite algebraic shadows, not general area-preserving flow or Noether theorems.
