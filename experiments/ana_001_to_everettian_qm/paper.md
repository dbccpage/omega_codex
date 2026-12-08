# U0 to Everettian Quantum Mechanics

**Status:** Working Paper Draft (`ana_001_to_everettian_qm`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_everettian_qm.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Folder README](README.md) · [Everett from Weights](everett_from_weights_math_only.md) · [Audit](everett_draft_audit.md)

---

## Scope and Terms

This working paper organizes the relative-state reading line in `experiments/ana_001_to_everettian_qm/`. Starting from the `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, zero test `N(x, y) := Z(D(x, y))` in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md)), this package does not derive complex amplitudes, the exponent $2$, unitary mixing, tensor composition, or partial trace from marks alone.

Every derivation below proceeds explicitly **on supplied terms** (`holds_on`, matching [`everett_from_weights_math_only.md`](everett_from_weights_math_only.md)): complex amplitudes, the squared-modulus exponent $2$, unitary mixing, tensor products, partial trace, system–record–observer factorization, stable orthogonal records, and the trace prediction map $\operatorname{Pred}$. The double-slit public account resides in [`../ana_001_to_double_slit/paper.md`](../ana_001_to_double_slit/paper.md).

---

## 1. Phase-Blind Weights and Mixing Non-Descent `[EVE-01]` `[EVE-02]`

A probability weight vector $w$ lies on the simplex; the projection $\pi(c)_i = |c_i|^2$ maps a normalized complex vector $c$ to weights while discarding relative phases (`EVE-01`). The exponent $2$ is not selected by the weight simplex alone; linear mixing that preserves normalization while supporting interference is stated conditionally on linearity and norm preservation.

Under a unitary $U$, the readout $P_k = |(Uc)_k|^2$ separates into a weight term plus pairwise phase-dependent cross terms (`EVE-02`). For $c_\pm = (1, \pm 1)/\sqrt{2}$, both vectors share weights $(1/2, 1/2)$ yet produce distinct Hadamard readouts, so no function of $w$ reproduces both. By the report-fiber criterion, descent through the square report holds iff every row of the mixing matrix has at most one nonzero entry; the third-order Sorkin combination vanishes.

## 2. Two-Route Records and Reduced-State Overlap `[EVE-03]`

Coupling system basis states $|i\rangle$ to record states $|E_i\rangle$ forms $\Psi = \sum_i c_i |i\rangle \otimes |E_i\rangle$ with Gram overlap matrix $G_{ij} = \langle E_j | E_i \rangle$. Taking the partial trace over the record leaves diagonal weights unchanged for every $G$ while multiplying each off-diagonal entry $c_i c_j^*$ by $G_{ij}$.

When records are orthogonal ($G = I$), the reduced system state is diagonal and local readouts depend on weights alone, without postulating collapse. Relative phase persists in the joint state and remains recoverable by a joint observable or an eraser post-selection (whose subensemble sum remains flat).

## 3. Relative States and Observer Records `[EVE-04]`

Modeling measurement from a ready record state as the isometry $|i\rangle \otimes |E_0\rangle \mapsto |i\rangle \otimes |E_i\rangle$ identifies $|E_i\rangle$ as the state of $E$ relative to $|i\rangle$ whenever $c_i \ne 0$. Coupling an observer gives $\Psi' = \sum_i c_i |i\rangle |E_i\rangle |O_i\rangle$, where each term is an eigenstate of $\sum_i i |O_i\rangle\langle O_i|$ carrying one definite record value. Local system observables lose cross terms once observer states are orthogonal, while the full joint state retains coherence.

## 4. Branch-Counting Obstruction and Non-Canonical Basis `[EVE-05]`

Refinement preserves parent weights, so finite equal-weight branch counting reproduces Born weights iff every weight is rational (`EVE-05`). The irrational pair $\bigl((5 + \sqrt{5})/10,\ (5 - \sqrt{5})/10\bigr)$ blocks exact finite equal-weight counting without refuting Everett's relative-state framework. Furthermore, expansion into terms is non-canonical (for instance, $\sum_i |i\rangle|i\rangle/\sqrt{2}$ takes the same form in both the computational and $|\pm\rangle$ bases), so preferred-branch selection relies on approximate record orthogonality rather than an exact basis theorem.

## 5. The Worlds Verdict `[EVE-06]`

Let $W$ denote the interpretive predicate stating that every nonzero term $c_i |i\rangle |E_i\rangle |O_i\rangle$ is an actual world. The trace prediction map $\operatorname{Pred}$ takes a state, unitary evolution, and measurement observable to outcome probabilities; $W$ is not an argument of $\operatorname{Pred}$. Adjoining $W$ or adjoining $\neg W$ leaves $\operatorname{Pred}$ invariant (the same holds for agent-level additions). As recorded in [`everett_draft_audit.md`](everett_draft_audit.md) and [`where_to_contest_multiverse_realism.md`](where_to_contest_multiverse_realism.md):
- Collapse is not needed to compute $\operatorname{Pred}$.
- Worlds are **not needed** and **not excluded** by the formalism.

## 6. Verification Status and Bounds `[EVE-07]`

- **Computational and Rust checks:** [`check_everett.py`](check_everett.py) numerically checks the derived rows of [`everett_from_weights_math_only.md`](everett_from_weights_math_only.md); [`test_measurement_boundaries.py`](test_measurement_boundaries.py) checks unequal-weight visibility, weighted trace distance, an exact rational unitary dilation of dephasing, and coherent reversal; [`check_conjugate_measure.py`](check_conjugate_measure.py) supports [`refuting_everett_assessment.md`](refuting_everett_assessment.md); and native Rust checks live in [`code/rust/tests/tfqm_everett/measurement.rs`](../../code/rust/tests/tfqm_everett/measurement.rs).
- **Bounds:** The reduced-state overlap formula is a written derivation under imported tensor/partial-trace structure (its cited Lean DAG contact is a literal identity rather than a general kernel theorem). This package does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

