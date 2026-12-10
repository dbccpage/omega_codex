# U0 to Dynamics

**Status:** Working Paper Draft (`ana_001_to_dynamics`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_dynamics.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Virtual Work from Difference](virtual_work_from_difference.md) · [Math Sheet v5](math_sheet_v5.md)

---

## Scope and Terms

This working paper organizes the dynamics reading line in `experiments/ana_001_to_dynamics/`: from the `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, null test `N(x, y) := Z(D(x, y))`) through virtual work to discrete momentum balance, continuous Euler–Lagrange and Hamilton equations, area-preserving Hamiltonian flows on a state plane, and the free-particle Noether translation example.

The Hamilton–Jacobi action equation resides in [ana_001_to_hamilton_jacobi](../ana_001_to_hamilton_jacobi/paper.md), and the matrix-algebraic derivation $\delta = -i[H_0, \cdot]$ resides in [ana_001_to_finite_qm_wdp](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md). Neither is identified with the classical equations of motion below.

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

- **Area-preserving planar flow (`DYN-04`, [Math Sheet v5](math_sheet_v5.md) rows 6–7):** On a supplied state plane with conjugate coordinates $(q, p)$ and area form $\omega = dq \wedge dp$, a time-independent $C^1$ flow $X = (u, v)$ preserving every small oriented area satisfies $\partial_q u + \partial_p v = 0$, so $\alpha = u\,dp - v\,dq$ is closed; on a contractible patch $\alpha = dH$ gives $\dot q = H_p$ and $\dot p = -H_q$ (local $H$ unique up to a constant). Choosing $H = (q^2 + p^2)/2$ gives the displayed rotation; finite snapshots alone do not select a continuous generator.
- **Noether translation example (`DYN-05`, [Math Sheet v5](math_sheet_v5.md) rows 8–9):** For $H = p^2 / 2$, $\Phi_t(q, p) = (q + tp, p)$ commutes with translations $T_a(q, p) = (q + a, p)$, which preserve $\omega$ and $H$. Pairing translation with $\omega$ yields $dp$ and conserved momentum $p$ ($\dot p = -H_q = 0$) along stationary trajectories of $S = \int(p\dot q - H)\,dt$.

## 5. Verification, Algebraic Bridge, Counterexamples, and Refusals `[DYN-06]` `[DYN-07]` `[DYN-08]`

- **Finite Lean checks vs. Python checks vs. paper derivations (`DYN-06`):** [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean) checks finite integer equivalences (`AllNull` iff every coordinate residual vanishes), the restricted-direction counterexample, the two-edge momentum test, and the quadratic increment identity. The Python package [`code/dynamics_derivation/`](code/dynamics_derivation/__init__.py) (verified by [`code/tests/test_dynamics_derivation.py`](code/tests/test_dynamics_derivation.py)) adds exact rational and $\mathbb{Q}(i)$ executable witnesses for `(D, Z)` signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$, discrete momentum balance $p_k^{\mathrm{in}} = p_k^{\mathrm{out}}$, graph balance $z_{k+1} = z_k + d_0^\top j_k$ and cycle repair invariance, symplectic Cayley/shear preservation vs. explicit Euler inflation, Noether translation commutation, observer pairing $g_L(a,b) = L(a)^\top L(b)$ with quarter-turn $J^2 = -I$ inducing $h = g + i g(J\cdot, \cdot)$, the algebraic derivation $\delta = -i[H_0, \cdot]$, and the `(3, ±4)/5` non-descent bridge feeding [`../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md). Continuous real derivatives, Euler–Lagrange, Hamilton, area-preserving flows, and Noether's example remain paper derivations.
- **Recorded counterexamples (`DYN-07`):**
  - $K(a, b) = (b - a)^2$ at $a = q = b = 0$ has zero first variation yet action shift $2s^2 = 2$ at $s = 1$ (stationarity is strictly weaker than nearby action equality).
  - Restricted test families $(0, v)$ leave an unconstrained component $(1, 0)$ undetected.
  - $L_m = m v^2 / 2$ ($m > 0$) leaves mass $m$ undetermined by position comparisons and null verdicts alone; $L = 0$ collapses $p = L_v = 0$ and blocks an open Legendre branch.
  - Explicit Euler stepping on $(q, p)$ inflates area and energy by a factor of $2$, while non-skew linear fields fail $\partial_q u + \partial_p v = 0$; anisotropic pairings $g(Jx, y) \ne -g(x, Jy)$ block the Hermitian $\mathbb{Q}(i)$ lift.
- **Explicit refusals (`DYN-08`):** This package refuses to identify the equations of motion with the Hamilton–Jacobi action equation (see [`../ana_001_to_hamilton_jacobi/paper.md`](../ana_001_to_hamilton_jacobi/paper.md)) or with the matrix-algebraic derivation $\delta = -i[H_0, \cdot]$ on $M_d(\mathbb{Q}(i))$ (see [`../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_finite_qm_wdp/paper.md)). It does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.
