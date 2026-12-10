# U0 to the Double-Slit Experiment

**Status:** Working Paper Draft (`ana_001_to_double_slit`)  
**AuthorityEffect:** None.  
**Related Files:** [Program Reading Line](ana_001_to_double_slit.md) · [Claim Ledger](paper_claim_ledger.md) · [Change Log](paper_change_log.md) · [Public Note](double_slit_measurement_and_interpretation.md) · [Research Receipt](double_slit_research_receipt.md)

---

## Scope and Terms

This working paper synthesizes the double-slit reading line in `experiments/ana_001_to_double_slit/`. It starts from the declared `U0` comparison pair (`D: X → X → R`, `Z: R → Prop`, zero test `N(x, y) := Z(D(x, y))` in [virtual work from primitive difference](../../../../../../../experiments/ana_001_to_dynamics/virtual_work_from_difference.md)) and records what enters as supplied standard quantum formalism rather than claiming any derivation from marks alone.

Every result below holds strictly on named **terms** (`holds_on`):
- Complex amplitudes $a, b \in \mathbb{C}$ and the squared-modulus probability rule $P = |a + b|^2$.
- Tensor-product joint states $\Psi = a |L\rangle |d_L\rangle + b |R\rangle |d_R\rangle$ and partial trace over unread detector degrees of freedom.
- Overlap $\langle d_L | d_R \rangle$ with fringe visibility $V$ and path distinguishability $D$ satisfying the Jaeger–Shimony–Vaidman / Englert bound.

The Everettian relative-state derivation and worlds verdict live in the separate [Everettian QM](../ana_001_to_everettian_qm/paper.md) package.

---

## 1. Interference and the Report-Fiber Hinge `[DS-01]` `[DS-02]`

When single particles pass through two slits without a distinguishing path record, the supplied screen law adds amplitudes before squaring:

$$
P = |a + b|^2 = |a|^2 + |b|^2 + 2 \operatorname{Re}(a^* b).
$$

The cross term $2\operatorname{Re}(a^* b)$ depends on the relative phase between $a$ and $b$. In the finite algebraic witness (`DS-02`), the pairs $(1, 1)$ and $(1, -1)$ share identical per-slit squared weights $(1, 1)$, yet under linear mixing $(a, b) \mapsto (a + b, a - b)$ map to $(2, 0)$ and $(0, 2)$, whose squared readouts separate to $(4, 0)$ versus $(0, 4)$. Consequently, no function of the per-slit weights alone recovers the post-mixing readout.

## 2. Which-Path Records and Overlap Suppression `[DS-03]`

Coupling path states $|L\rangle, |R\rangle$ to detector states $|d_L\rangle, |d_R\rangle$ forms the coherent joint state

$$
\Psi = a |L\rangle |d_L\rangle + b |R\rangle |d_R\rangle.
$$

Tracing over all detector outcomes yields the unconditioned screen distribution

$$
P = |a|^2 + |b|^2 + 2 \operatorname{Re}\!\left(a^* b \langle d_L | d_R \rangle\right).
$$

The interference term is scaled by the detector overlap $\langle d_L | d_R \rangle$ ($0 \le |\langle d_L | d_R \rangle| \le 1$):
- $|\langle d_L | d_R \rangle| = 1$ leaves full fringe contrast intact.
- $\langle d_L | d_R \rangle = 0$ (orthogonal detector states) eliminates screen fringes whether or not anyone reads the detector.
- For equally weighted slits with pure detector states, fringe visibility $V = |\langle d_L | d_R \rangle|$ and distinguishability $D$ satisfy $V^2 + D^2 = 1$; for noisy/mixed detectors, $V^2 + D^2 \le 1$. Equal record overlap alone does not fix visibility when slit weights are unequal.

## 3. Coherent Joint State, Quantum Eraser, and Effective Irreversibility `[DS-04]`

Loss of local fringes at the screen does not collapse the joint state $\Psi$:
- In a quantum eraser, sorting hits by a later joint-basis outcome restores shifted interference subsets while the unsorted total distribution remains fringe-free.
- Nothing propagates backward in time, and discarding or resetting a record is not coherent quantum erasure.
- Environmental spreading into ambient degrees of freedom drives the overlap small enough that loss of local fringes is effectively irreversible in practice, without making unitary dephasing permanent in principle (a coherent reversal before detection restores interference, and distributing records across more subsystems does not force an exact zero overlap).

## 4. Explicit Non-Establishments `[DS-05]` `[DS-06]` `[DS-07]`

Within the audited sources and equations above, the double-slit experiment does **not** establish:
1. **Consciousness (`DS-05`):** No conscious observer enters the overlap formula; any physical interaction (such as a gas molecule scattering differently off the two paths) reduces $|\langle d_L | d_R \rangle|$ by the same expression.
2. **Simulation (`DS-06`):** Any simulation reproducing the standard screen formula yields identical bands; without an additional differentiating prediction, the simulation label adds no empirical consequence.
3. **Many worlds (`DS-07`):** Expanding $\Psi$ as a sum of terms does not establish that terms are distinct worlds. The audited sources record neither a refutation of many worlds nor a derivation of them—relabelling expansion terms as worlds adds no prediction to the trace readout.

## 5. Verification Status and Bounds

- **Computational checks:** [`check_math.py`](check_math.py) checks the numerical equations of the public note, and [`../ana_001_to_everettian_qm/test_measurement_boundaries.py`](../ana_001_to_everettian_qm/test_measurement_boundaries.py) checks unequal-weight visibility, an exact rational unitary dilation of dephasing, and coherent reversal of distributed records. These are finite computational checks, not new Lean proofs or experimental evidence for collapse.
- **Residual obligations:** As documented in [`double_slit_research_receipt.md`](double_slit_research_receipt.md), complex amplitudes, the squared-modulus rule, tensor composition, and partial trace remain supplied inputs, and no audited source derives physical decoherence from a report-fiber criterion alone.

