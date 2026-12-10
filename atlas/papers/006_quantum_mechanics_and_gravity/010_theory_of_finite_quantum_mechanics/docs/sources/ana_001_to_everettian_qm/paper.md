# U0 to Everettian Quantum Mechanics

**Status:** Working Paper Draft (`ana_001_to_everettian_qm`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_everettian_qm.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Folder README](README.md) · [Everett from Weights](everett_from_weights_math_only.md) · [Dynamics Package](../../../../../../../experiments/ana_001_to_dynamics/paper.md) · [Double-Slit Package](../ana_001_to_double_slit/paper.md) · [Audit](everett_draft_audit.md)

---

## Scope and Terms

This working paper organizes the complete reading line in `experiments/ana_001_to_everettian_qm/`: from the bare inert two-byte mark `'<>'` (`S0`) and the `U0` comparison pair `(D: X → X → R, Z: R → Prop)` (`S1`), through observer pairing and the quarter-turn $J$ (`S2`, imported from [`../../../../../../../experiments/ana_001_to_dynamics/paper.md`](../../../../../../../experiments/ana_001_to_dynamics/paper.md)), phase-blind weights (`S3`), double-slit overlap, unitary dilation, and eraser records (`S4`, integrated from [`../ana_001_to_double_slit/paper.md`](../ana_001_to_double_slit/paper.md)), to Everettian relative states and the worlds verdict (`S5`). It does not derive complex amplitudes, the exponent $2$, unitary mixing, tensor composition, or partial trace from bare marks alone.

Every stage below proceeds explicitly **on supplied terms** (`holds_on`, matching [`everett_from_weights_math_only.md`](everett_from_weights_math_only.md)) and is exercised by the Python-only package [`code/everettian_derivation/`](code/everettian_derivation/__init__.py) together with [`../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/`](../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/__init__.py):
- **S0 (Bare mark & `Real0` floor):** Inert two-byte mark `'<>'` carrying no object-language meaning outside a ruleset; `Real0 = PrimitiveDifference ⊔ Structure` with no cross-summand map.
- **S1 (Comparison & signed completion):** `N(x, y) := Z(D(x, y))`, `A(x, y) := ¬N(x, y)`, signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$, anchored cocycle $D(x, y) = c(y) - c(x)$, and separation between signed residuals and zero-bit verdicts (`DYN-01`).
- **S2 (Observer pairing, balance vs. Noether, & quarter-turn $J$):** Additive observer pairing $g_L(a, b) = L(a)^\top L(b)$ with radical $\ker L$, discrete balance $z_{k+1} = z_k + d_0^\top j_k$ distinct from Noether's theorem, and supplied quarter-turn $J^2 = -I$ satisfying $g(Jx, y) = -g(x, Jy)$, yielding the $\mathbb{Q}(i)$ action $(a + i b)x = ax + b J x$ and Hermitian pairing $h = g + i g(J\cdot, \cdot)$ (separate from classical area-preserving flows `DYN-04`/`DYN-05` and algebraic derivations $\delta = -i[H_0, \cdot]$ on $M_d(\mathbb{Q}(i))$).
- **S3–S5 (Quantum & Everett terms):** Complex amplitudes, the squared-modulus exponent $2$ (conditional on linear norm-preserving mixing with interference), unitary mixing, tensor products, partial trace, system–record–observer factorization, stable orthogonal records, and the trace prediction map $\operatorname{Pred}$.

---

## 0. From `'<>'` and `U0` Comparison to Hermitian Pairing (`S0`–`S2`) `[EVE-00]`

At the floor (`S0`), `'<>'` is an inert two-byte mark that assigns no amplitude, state, or probability without an explicit ruleset, and `Real0 = PrimitiveDifference ⊔ Structure` supplies no map between its summands.

Supplying `(D, Z)` (`S1`) defines $N(x, y) := Z(D(x, y))$ and $A(x, y) := \neg N(x, y)$, while Grothendieck completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$ adds signed cancellation and anchored integer comparisons satisfy $D(x, y) = c(y) - c(x)$. Zero-bit verdicts alone lose signs ($0 \to 1$ vs. $0 \to -1$ both evaluate to `False`).

Supplying an additive observer $L$ (`S2`) defines $g_L(a, b) = L(a)^\top L(b)$ with $\operatorname{Rad}(g_L) = \ker L$. Graph balance $z_{k+1} = z_k + d_0^\top j_k$ preserves total vertex charge and cycle pairings $\langle A + d_0 \lambda, \gamma \rangle = \langle A, \gamma \rangle$ independently of Noether's theorem. When a compatible quarter-turn $J$ ($J^2 = -I$, $g(Jx, y) = -g(x, Jy)$) is additionally supplied, $(a + i b) x = a x + b J x$ equips the real carrier with a $\mathbb{Q}(i)$ action and Hermitian form $h = g + i g(J\cdot, \cdot)$. Even before quantum mechanics is entered, the `(3, ±4)/5` witness (`math_sheet_v5.md` row 3, `observer_pairing_and_j.py`) shows that phase-blind squared reports $(9/25, 16/25)$ cannot predict post-rotation outcomes $(1, 0)$ versus $(49/625, 576/625)$.

---

## 1. Phase-Blind Weights and Mixing Non-Descent (`S3`) `[EVE-01]` `[EVE-02]`

A probability weight vector $w$ lies on the simplex $\Delta_n$; the projection $\pi(c)_i = |c_i|^2$ maps a normalized complex vector $c$ to weights while discarding relative phases (`EVE-01`), leaving a real dimension deficit $\dim_{\mathbb{R}}(S / U(1)) - \dim \Delta_n = (2n - 2) - (n - 1) = n - 1$. The exponent $2$ is not selected by the weight simplex alone ($z = (1, 2)$ yields $(1/3, 2/3)$ for $q = 1$ vs. $(1/5, 4/5)$ for $q = 2$); linear mixing that preserves normalization while supporting interference is stated conditionally on linearity and norm preservation (`q = 2`, whereas generic unitaries fail $\ell^1$ and $\ell^4$ norm preservation).

Under a unitary $U$ (and rational Cayley steps $(I - A)(I + A)^{-1}$ for skew-Hermitian $A$, contrasted with norm-inflating Euler steps $I - A$), the readout $P_k = |(Uc)_k|^2$ separates into a weight term plus pairwise phase-dependent cross terms (`EVE-02`). Both $c_\pm = (1, \pm 1)/\sqrt{2}$ under Hadamard (`DS-02`) and $\psi_\pm = (3, \pm 4)/5$ under $U = \frac{1}{5}\begin{pmatrix}3 & 4 \\ -4 & 3\end{pmatrix}$ share weights yet produce distinct post-mixing readouts, so no function of $w$ reproduces both. By the report-fiber criterion, descent through the square report holds iff every row of the mixing matrix has at most one nonzero entry; the third-order Sorkin combination $I_3 = 0$ vanishes identically while $I_2 = 2\operatorname{Re}(\overline{c_1} c_2)$.

---

## 2. Double-Slit Records, Overlap, and Unitary Dilation (`S4`) `[EVE-03]`

Integrating [`../ana_001_to_double_slit/paper.md`](../ana_001_to_double_slit/paper.md) (`DS-01`–`DS-04`), coupling path states $|i\rangle$ to record states $|E_i\rangle$ (or $|d_L\rangle, |d_R\rangle$) forms $\Psi = \sum_i c_i |i\rangle \otimes |E_i\rangle$ with Gram overlap matrix $G_{ij} = \langle E_j | E_i \rangle$. Taking the partial trace over the record gives

$$
\rho_S = \sum_{i,j} c_i \overline{c_j} G_{ij} |i\rangle\langle j|, \qquad P = |a|^2 + |b|^2 + 2 \operatorname{Re}\!\left(a^* b \langle d_L | d_R \rangle\right),
$$

leaving diagonal weights unchanged for every $G$ while multiplying each off-diagonal entry by $G_{ij}$. For two paths with priors $w_1 + w_2 = 1$ and pure-record overlap $|\gamma| = |\langle d_L | d_R \rangle|$, fringe visibility $V = 2\sqrt{w_1 w_2} |\gamma|$ and path distinguishability $D = \sqrt{1 - 4 w_1 w_2 |\gamma|^2}$ satisfy $V^2 + D^2 = 1$ (and $V^2 + D^2 \le 1$ for noisy/mixed detectors); unequal weights $(9/10, 1/10)$ give $V = 3/5$ even when $|\gamma| = 1$, refuting $V = |\gamma|$ outside equal priors.

When records are orthogonal ($G = I$), the reduced system state is diagonal and local readouts depend on weights alone, without postulating collapse. Relative phase persists in the joint state and remains recoverable by a joint observable, coherent reversal of all record qubits, or an eraser post-selection ($P(k|E_+) + P(k|E_-) = 2 f_U(w)_k$, flat unconditioned total); discarding and resetting a record is not coherent erasure. Exact rational unitary dilation $U = I_2 \oplus \frac{1}{5}\begin{pmatrix}3 & -4 \\ 4 & 3\end{pmatrix}$ reproduces the Kraus phase-damping sequence $K_0 = \operatorname{diag}(1, 3/5)$, $K_1 = \operatorname{diag}(0, 4/5)$ with exact rational three-step coherence decay $1/2 \to 3/10 \to 9/50 \to 27/250$.

---

## 3. Relative States and Observer Records (`S5`) `[EVE-04]`

Modeling measurement from a ready record state as the isometry $|i\rangle \otimes |E_0\rangle \mapsto |i\rangle \otimes |E_i\rangle$ identifies $|E_i\rangle$ as the state of $E$ relative to $|i\rangle$ whenever $c_i \ne 0$. Coupling an observer gives $\Psi' = \sum_i c_i |i\rangle |E_i\rangle |O_i\rangle$, where each term is an eigenstate of $\sum_i i |O_i\rangle\langle O_i|$ carrying one definite record value. Local system observables satisfy $\langle \Psi' | F \otimes 1 \otimes 1 | \Psi' \rangle = \sum_i w_i F_{ii}$ once observer or record states are orthogonal, while the full joint state retains coherence.

---

## 4. Branch-Counting Obstruction and Non-Canonical Basis (`S5`) `[EVE-05]`

Refinement $|E_i\rangle \mapsto \sum_\alpha r_{i\alpha} |E_{i\alpha}\rangle$ ($\sum_\alpha |r_{i\alpha}|^2 = 1$) conserves parent weights ($\sum_\alpha |c_i r_{i\alpha}|^2 = |c_i|^2$), so finite equal-weight branch counting reproduces Born weights iff every weight is rational (`EVE-05`). The irrational pair $\bigl((5 + \sqrt{5})/10,\ (5 - \sqrt{5})/10\bigr)$ satisfies $5x^2 - 5x + 1 = 0$ and eliminates all rational root candidates $\pm 1, \pm 1/5$, blocking exact finite equal-weight counting without refuting Everett's relative-state framework. Over $\mathbb{Q}(\sqrt{2})$, the Galois-conjugate measure $\sigma(a^2) = 137/289 - (48/289)\sqrt{2}$ (`check_conjugate_measure.py`) preserves normalization while differing from Born weights. Furthermore, expansion into terms is non-canonical (for instance, $\sum_i |i\rangle|i\rangle/\sqrt{2}$ takes the same form in both the computational and $|\pm\rangle$ bases), so preferred-branch selection relies on approximate record orthogonality rather than an exact basis theorem.

---

## 5. The Worlds Verdict and Double-Slit Non-Establishments (`S5`) `[EVE-06]`

Let $\mathcal{W}$ denote the interpretive predicate stating that every nonzero term $c_i |i\rangle |E_i\rangle |O_i\rangle$ is an actual world. The trace prediction map $\operatorname{Pred}$ takes a state, unitary evolution, and measurement observable to outcome probabilities; $\mathcal{W}$ is not an argument of $\operatorname{Pred}$. Adjoining $\mathcal{W}$ or adjoining $\neg \mathcal{W}$ leaves $\operatorname{Pred}$ invariant (the same holds for agent-level additions). Matching [`everett_draft_audit.md`](everett_draft_audit.md), [`where_to_contest_multiverse_realism.md`](where_to_contest_multiverse_realism.md), and the double-slit non-establishments (`DS-05`–`DS-07`):
- Collapse is not needed to compute $\operatorname{Pred}$.
- Worlds are **not needed** and **not excluded** by the formalism.
- No consciousness parameter enters $\langle d_L | d_R \rangle$ (`DS-05`), standard screen counts do not distinguish a simulation from an unsimulated realization (`DS-06`), and relabelling expansion terms as worlds adds no prediction (`DS-07`).

---

## 6. Verification Status, Rust Cross-References, and Bounds `[EVE-07]`

- **Python-only derivation suite (`S0`–`S5`):** [`code/everettian_derivation/`](code/everettian_derivation/__init__.py) (tested by [`code/tests/test_everettian_derivation.py`](code/tests/test_everettian_derivation.py)) executes `S0`–`S5` with exact `Fraction`, $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{2})$, and $\mathbb{Q}(\sqrt{5})$ arithmetic alongside NumPy checks, reusing [`../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/`](../../../../../../../experiments/ana_001_to_dynamics/code/dynamics_derivation/__init__.py) and double-slit identities from [`../ana_001_to_double_slit/check_math.py`](../ana_001_to_double_slit/check_math.py).
- **Existing root scripts:** [`check_everett.py`](check_everett.py), [`check_conjugate_measure.py`](check_conjugate_measure.py), [`test_measurement_boundaries.py`](test_measurement_boundaries.py), and [`test_post_counters.py`](test_post_counters.py) remain intact and passing.
- **Verified Rust cross-references (checked on disk by `cross_references.py`):**

| Stage | Rust Modules in `code/rust/` |
|---|---|
| `S0` | [`genesis_tm.rs`](../../../../../../../code/rust/genesis_tm/genesis_tm.rs), [`arrow.rs`](../../../../../../../code/rust/math/category_theory/arrow.rs) |
| `S1` | [`cochain_primitive_difference.rs`](../../../../../../../code/rust/math/homology/cochain_primitive_difference.rs), [`coboundary.rs`](../../../../../../../code/rust/math/homology/coboundary.rs), [`report_fiber.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/verification/report_fiber.rs), [`gauge_cochain_complex.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/obstructions/gauge_cochain_complex.rs) |
| `S2` | [`gaussian_identities.rs`](../../../../../../../code/rust/math/algebraic_fields/gaussian_identities.rs), [`u1_phase_completion.rs`](../../../../../../../code/rust/math/algebraic_fields/u1_phase_completion.rs), [`lie_algebra.rs`](../../../../../../../code/rust/math/lie_theory/lie_algebra.rs), [`pauli_symplectic.rs`](../../../../../../../code/rust/math/lie_theory/pauli_symplectic.rs), [`complex_structure_selector.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/foundations/reconstruction/complex_structure_selector.rs), [`complex_realification.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/geometry/complex_realification.rs) |
| `S3` | [`born_ray.rs`](../../../../../../../code/rust/math/finite_probability/born_ray.rs), [`pfp_phase_blind_fiber.rs`](../../../../../../../code/rust/math/finite_probability/pfp_phase_blind_fiber.rs), [`phase_blind_quotient.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/foundations/reconstruction/phase_blind_quotient.rs), [`power_rule_outcomes.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/foundations/born_rule/power_rule_outcomes.rs), [`coherent_interference.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/dynamics/coherent_interference.rs), [`population_shadow.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/dynamics/population_shadow.rs) |
| `S4` | [`tensor_composition/lib.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/states/tensor_composition/lib.rs), [`density_matrix.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/states/density_matrix.rs), [`bipartite_operator.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/states/bipartite_operator.rs), [`stinespring_dilation.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/channels/stinespring_dilation.rs), [`cptp_channels_stinespring.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/channels/cptp_channels_stinespring.rs), [`measurement.rs`](../../../../../../../code/rust/tests/tfqm_everett/measurement.rs) |
| `S5` | [`everett.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/histories/everett.rs), [`relative_state_branching.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/histories/relative_state_branching.rs), [`branch_finegraining.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/histories/branch_finegraining.rs), [`decoherence_functional.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/histories/decoherence_functional.rs), [`measurement.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/measurement/measurement.rs), [`hilbert_lift_completion.rs`](../../../../../../../code/rust/sciences/physics/quantum_physics/foundations/reconstruction/hilbert_lift_completion.rs), [`density_matrix_functor.rs`](../../../../../../../code/rust/math/category_theory/density_matrix_functor.rs) |

- **Bounds:** The reduced-state overlap formula is a written and computationally checked derivation under imported tensor/partial-trace structure (its cited Lean DAG contact is a literal identity rather than a general kernel theorem). This package does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.
