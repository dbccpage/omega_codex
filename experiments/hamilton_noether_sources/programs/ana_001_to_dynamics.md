# U0 to dynamics

program_id: dynamics
role: program

This is a reading line over the folder as it stands. It follows virtual work into the equations of motion, the picture-sheet Hamiltonian motion, and the Noether example. The Hamilton–Jacobi action equation is a separate program. The algebraic generator on matrices is a separate finite-QM reading.

## Start

The U0 comparison in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md) is two maps, D: X → X → R and Z: R → Prop. N(x, y) := Z(D(x, y)) tests whether a comparison registers as zero. Virtual work specifies, in addition, what varies, what is held fixed, and how a variation gives a signed scalar response. With those terms exposed, the note derives the discrete momentum equation and the Euler–Lagrange and Hamilton equations. The picture sequence in [math sheet v5](../ana_001_to_dynamics/math_sheet_v5.md) then supplies area-preserving Hamiltonian motion and one Noether example.

## Steps

1. Zero test and virtual comparison (§1). Supply N(x, x). A witnessed difference A(a, b) implies a ≠ b by substitution. For alternatives v ↦ x_v in an allowed set V_x,

$$
\mathsf{AllNull}(x)\quad\Longleftrightarrow\quad\forall v\in V_x,\ Z(D(x,x_v)).
$$

If residuals are displacements, a supplied force covector F_x gives the paired work δW_x(v) = F_x(D(x, x_v)). The original null test matches the work-null test on the exhibited displacements only when the two zero verdicts agree on each allowed v. A nonzero vertical displacement gives zero work against a horizontal force. An integer comparison with D(x, z) = D(x, y) + D(y, z) yields additive displacement on its image after an anchor is supplied. A vector space of directions, a covector, and physical units are further terms.

2. First variation and the discrete equation of motion (§2). Configurations q lie in a finite-dimensional real coordinate domain. The action is A(q) = Σ_k K_k(q_k, q_{k+1}), with variations v_0 = v_n = 0. On differentiability terms the first variation isolates the interior residuals r_k = ∂_2 K_{k−1}(q_{k−1}, q_k) + ∂_1 K_k(q_k, q_{k+1}). Stationarity on all allowed interior variations holds exactly when every r_k vanishes in the unconstrained model. That match is the discrete momentum balance: the incoming discrete momentum equals the outgoing discrete momentum,

$$
p_k^{\mathrm{in}}=\partial_2K_{k-1}(q_{k-1},q_k)=-\partial_1K_k(q_k,q_{k+1})=p_k^{\mathrm{out}}.
$$

The zero test now acts on the linear coefficient in ε of A(q + εv) − A(q). A supplied force F on a direction v is physical virtual work F[v]. The two scalar evaluations meet in the forced equation of §4.

3. Continuous Lagrange and Hamilton on smooth terms (§4), as a paper derivation. On a fixed interval, A[q] = ∫_a^b L(t, q, q̇) dt, with v = q̇ and p = L_v. Fixed endpoints and a virtual displacement η give

$$
\delta\mathcal{A}[q]\,(\eta)=[p\cdot\eta]_a^b+\int_a^b(L_q-\dot p)\cdot\eta\,dt.
$$

The boundary term vanishes. Stationarity for every compactly supported interior variation is the Euler–Lagrange equation \dot p = L_q. A separately supplied force covector f gives the Lagrange–d'Alembert condition and \dot p = L_q + f. For f = 0, on a local smooth branch v = v(t, q, p) of p = L_v, H = p · v − L satisfies \dot q = H_p and \dot p = -H_q. Along such a solution \dot H = H_t, so the chosen H is conserved when H_t = 0.

4. Picture-sheet Hamiltonian motion ([math sheet v5](../ana_001_to_dynamics/math_sheet_v5.md), rows 6 and 7). Supply a state plane with conjugate coordinates q, p and area ω = dq ∧ dp. For a time-independent C^1 vector field X = (u, v) whose local flow preserves every small oriented area, ∂_q u + ∂_p v = 0, so α = u dp − v dq is closed. On a simply connected patch, α = dH gives q̇ = H_p and ṗ = −H_q. H is local and unique up to a constant. The sampled shears illustrate the hypothesis. Row 7 chooses H = (q² + p²) / 2, hence q̇ = p and ṗ = −q, with the displayed rotation q(t) = q_0 cos t + p_0 sin t, p(t) = p_0 cos t − q_0 sin t. Smaller snapshots alone do not prove continuity or select a generator.

5. Noether example (rows 8 and 9). Switch to H = p^{2}/2, with Φ_t(q, p) = (q + tp, p). Translations T_a(q, p) = (q + a, p) preserve ω and H and commute with Φ_t. Both orderings in the sheet start at (2, 0.65), use a = 1.5 and t = 1, and end at (4.15, 0.65). Translation pairs with ω to give dp, so its charge is p, and ṗ = −H_q = 0. For S = ∫(p q̇ − H) dt, independent interior variations with δq = 0 at the endpoints give Hamilton's equations. Constant translations preserve S and map endpoint data to translated data. Noether conservation holds on stationary trajectories.

## Terms

Parties to the discrete momentum balance agree on fixed end configurations, fixed time labels, differentiable edge costs, a defined first derivative, and the scalar comparison D(a, b) = b − a with Z(r) ⟺ r = 0. Independent interior variations are the unconstrained equation. A smaller allowed subspace yields the condition only on that subspace.

Parties to the continuous equations agree on an open real coordinate domain, L ∈ C^2, a C^2 path, and smooth compactly supported interior variations that stay in the domain for small amplitudes. The Hamiltonian step needs a local smooth solution of p = L_v. Invertibility of L_vv at the chosen point supplies that solution locally by the inverse function theorem.

Parties to the picture-sheet motion agree on the supplied state plane, the area form, and the hypothesis that the local flow preserves every small oriented area. Conjugacy is not read off the right angle drawn between q and p. Parties to the Noether example agree on H = p^{2}/2, the displayed translation, and stationarity of the trajectory. Equal marks alone do not prove the conservation.

## Checked and paper

Lean proves that AllNull for the integer work comparison is equivalent to vanishing of every coordinate residual. It also checks the restricted-direction counterexample, the two-edge momentum test, and the quadratic increment identity. Those finite checks are in [VirtualWork.lean](../../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean).

The real derivative and the symplectic endpoint identity in §2 have paper derivations. The continuous Lagrange and Hamilton arguments in §4 are on paper. The integer coordinate tests check the finite analogue of isolating a residual. Row 6's area argument and rows 8–9's Noether example are the sheet's stated reasoning. This program does not rerun Lean and does not call the continuous equations Lean-proved.

The §2 counterexample on K(a, b) = (b − a)^2 shows that a vanishing first-order term is weaker than equality with every nearby action value, and that a restricted family of directions does not yield the unconstrained equation. In §4, L_m = m v^2 / 2 for any m > 0 leaves m undetermined, so the same ordered comparison of positions and the same null predicate do not select H_m = p^2 / (2m). With L = 0 every path is stationary and the Legendre map sends every velocity to p = 0, which blocks the displayed Hamilton equations on an open phase-space branch.

## Refusals

This program refuses the identification of these equations of motion with the Hamilton–Jacobi action equation. The least-cost edge-append recurrence and the continuous endpoint equation are the Hamilton–Jacobi program. The virtual-work note already separates them from this line: a stationary branch may fail to minimize, so the least-cost recurrence and the stationary endpoint action require different selection terms.

This program refuses the identification of this motion with the algebraic generator. On the same math sheet, WDP §19A.6 supplies the full algebra M_d(Q(i)), a conjugate-linear adjoint, and a Q(i)-linear map δ with the product rule δ(AB) = δ(A)B + Aδ(B) and δ(A†) = δ(A)†. The sheet's construction produces a self-adjoint H_0 with δ = −i[H_0, ·], unique modulo a rational scalar identity. That construction is an algebraic generator, not a clock or a flow, and the sheet marks it distinct from row 6's classical theorem. A product-rule generator on matrices is not the classical area-preserving Hamiltonian flow. Neither route selects physical energy from marks.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

That sentence is the package bound in [the folder README](../archive/README.md). The sheet states the same limit in its own words: the sheets do not derive the Born rule, Everett, Bell, a unique Hilbert geometry, or physical laws. The historical sentence in [start_here.md](../archive/start_here.md) stays in place. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), §§1, 2, and 4
- [math_sheet_v5.md](../ana_001_to_dynamics/math_sheet_v5.md), rows 6–9 and the separate algebraic route
- [VirtualWork.lean](../../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean), cited finite checks
