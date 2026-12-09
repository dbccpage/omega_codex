# U0 to Finite Quantum Mechanics and WDP: Inputs and Obstructions

**Status:** Working Paper Draft (`ana_001_to_finite_qm_wdp`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line & Crosswalk](ana_001_to_finite_qm_wdp.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [TFQM Monograph](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md)

---

## Scope and Terms

This working paper organizes the `U0 → Finite QM & WDP` reading line and crosswalk in `experiments/ana_001_to_finite_qm_wdp/`. Starting from the `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, zero test `N(x, y) := Z(D(x, y))` in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md)), it records the algebraic generator, squared-readout boundary, record boundary, and Bell boundary strictly as named **inputs or obstructions** rather than derivations from marks alone.

The preceding signed-mixing and quarter-turn reading line (`l1_hilbert_source_map.md` and `u0_to_l1_hilbert.md`) is absorbed into [`010_theory_of_finite_quantum_mechanics/docs/sources/`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/l1_hilbert_source_map.md). Classical area-preserving flow lives in [`../ana_001_to_dynamics/paper.md`](../ana_001_to_dynamics/paper.md), and the relative-state reading lives in [`../ana_001_to_everettian_qm/paper.md`](../ana_001_to_everettian_qm/paper.md).

---

## 1. Opening Sequence with Visible Hypotheses `[FQW-01]`

The crosswalk tracks the chain:

> declared comparisons $\to$ composable histories $\to$ signed differences $\to$ reports that may forget needed distinctions $\to$ observer-relative pairing $\to$ compatible quarter-turn $\to$ conditional quantum states and transformations.

Each transition names its added terms (`WDP §§17.7–17.9`, `Proofs §4.2`): signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$, an additive observer $L$ yielding $g_L(a, b) = L(a)^\top L(b)$ with $\operatorname{Rad}(g_L) = \ker L$, and a supplied rational-linear $J$ ($J^2 = -I$, $g(Jx, y) = -g(x, Jy)$) giving Gaussian-rational action $(a+ib)x = ax + bJx$ and Hermitian form $h = g + i\,g(J\cdot,\cdot)$. Balance identities ($\sum_v (d_0^* x)(v) = 0$, $\langle A + d_0 \lambda, \gamma\rangle = \langle A, \gamma\rangle$, $z_{k+1} = z_k + d_0^* j_k$ in `WDP §5.12`) stay strictly distinct from Noether's symmetry/action theorem.

## 2. Algebraic Matrix Generator vs. Classical Flow `[FQW-02]`

On the full matrix algebra $M_d(\mathbb{Q}(i))$ equipped with its conjugate-linear adjoint and a $\mathbb{Q}(i)$-linear derivation $\delta$ satisfying the product rule $\delta(AB) = \delta(A)B + A\delta(B)$ and $\delta(A^\dagger) = \delta(A)^\dagger$ (`WDP §19A.6`, `Proofs §4.3`, [Math Sheet v5](../ana_001_to_dynamics/math_sheet_v5.md)), setting $S = \sum_j \delta(E_{j1})E_{1j}$ and $H_0 = i(S - S^\dagger)/2$ yields a self-adjoint $H_0$ with $\delta = -i[H_0, \cdot]$, unique modulo $\mathbb{Q} I$.

The product rule is a substantial supplied term. This algebraic result supplies no clock, no exponential flow, no physical energy, and no unique continuous interpolation: a two-label toggle admits no two-label half-step, and a fixed unitary step has multiple logarithms. It stays strictly distinct from classical area-preserving symplectic flow.

## 3. Direction After Joining and Report-Only Non-Descent `[FQW-03]`

Equal square reports separate after linear mixing (`Proofs §§1.2–1.4`): the normalized rational states $\psi_\pm = (3, \pm 4)/5$ share squared weights $(9/25, 16/25)$ yet separate under the orthogonal rational mixing map $U = ((3, 4), (-4, 3))/5$. For integer matrices, population descent through the square report holds iff every row has at most one nonzero entry. This obstructs a direction-discarding report, not all $\ell^1$ geometry, and leaves the signed carrier, report, and mixing rule as explicit inputs.

## 4. Squared Readout Within a Stated Family `[FQW-04]`

Within the power-family normalization $(3/5)^p + (4/5)^p = 1$, exponent $p = 2$ is selected (`Proofs §2.2`), contingent on the Pythagorean pair, power family, and normalization input—not uniqueness among arbitrary readouts. A general trace form (`FQM §13.8.13`) requires positive normalized valuations additive on all effects of a supplied matrix carrier; projection-only rational frame additivity remains a strictly weaker boundary.

## 5. Records, Branch Counting, and Bell Obstructions `[FQW-05]` `[FQW-06]`

- **Records (`FQW-05`, `FQM §13.4`, `Proofs §4.5`):** A coherent joint state and its dephased mixture share identical pointer reports while responding differently under an admitted joint control. Finite equal-weight counting represents rational weights and fails on exhibited irrational weights; branch decomposition and probability readings stay supplied inputs, and worlds remain neither needed nor excluded.
- **Bell (`FQW-06`, `Proofs §§3.1–3.3`):** A positive common joint law bounds CHSH by $2$; a supplied rational quantum model achieves $14/5$; a real algebraic model attains $2\sqrt{2}$ (sign conventions across sections agree under a local sign relabeling). State, tensor composition, measurements, and Born pairing remain inputs; physical locality and setting independence belong to interpretation.

## 6. Later-Source Resolutions and Bounds `[FQW-07]`

Later finite-QM and WDP editions resolve two earlier review issues recorded in the crosswalk:
- `FQM §11.2` separates scalar-identity vertex divergence (trace-zero repairs) from literal zero divergence (unrestricted Hermitian repairs).
- `FQM §11.3` restricts trace-norm shape up to a common scale under all-dimensional CPTP contractivity and homogeneity (domain and scalar normalization stay inputs).
- `WDP §8.5` states strong disjoint additivity directly, while $\mathbb{Q}/\mathbb{Z}$ completes in the circle metric to $\mathbb{R}/\mathbb{Z}$ rather than the unwrapped time line.

**Bound:** This working paper is a targeted reading and crosswalk (see also the integrated copy in [`010_theory_of_finite_quantum_mechanics/docs/sources/u0_to_finite_qm_wdp.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/u0_to_finite_qm_wdp.md)). It does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

