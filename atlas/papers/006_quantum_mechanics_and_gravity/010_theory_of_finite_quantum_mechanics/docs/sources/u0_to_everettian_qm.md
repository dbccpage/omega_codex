# U0 to Everettian Quantum Mechanics: Source Integration (`'<>'` to Relative States)

**AuthorityEffect:** None.  
**Scope:** Integrates the end-to-end reading and Python-only derivation chain from the bare mark `'<>'` (`S0`), through `U0` dynamics ([`experiments/ana_001_to_dynamics/`](../../../../../../experiments/ana_001_to_dynamics/paper.md)) and double-slit overlap/erasure ([`experiments/ana_001_to_double_slit/`](../../../../../../experiments/ana_001_to_double_slit/paper.md)), to Everettian relative states and the worlds verdict ([`experiments/ana_001_to_everettian_qm/`](../../../../../../experiments/ana_001_to_everettian_qm/paper.md)), alongside the Hamilton–Jacobi boundary ([`experiments/ana_001_to_hamilton_jacobi/`](../../../../../../experiments/ana_001_to_hamilton_jacobi/paper.md)) and the Finite QM & WDP crosswalk ([`u0_to_finite_qm_wdp.md`](u0_to_finite_qm_wdp.md)).

---

## 1. Stage-by-Stage Chain (`S0`–`S5`, `EVE-00`–`EVE-07`)

Every transition below states its supplied `Terms` (`holds_on`), refuses conflation between layers, and links to its Python-only witness in [`stages.py`](../../../../../../experiments/ana_001_to_everettian_qm/code/everettian_derivation/stages.py) and verified Rust modules in `code/rust/`:

1. **`S0` — Bare Mark `'<>'` & `Real0` Floor (`EVE-00`):**
   - `'<>'` is an inert two-byte syntactic mark carrying no object-language meaning outside an explicit ruleset, and `Real0 = PrimitiveDifference (+) Structure` supplies no map between its summands (`stage_s0_bare_mark`, [`genesis_tm.rs`](../../../../../../code/rust/genesis_tm/genesis_tm.rs), [`arrow.rs`](../../../../../../code/rust/math/category_theory/arrow.rs)).
2. **`S1` — Comparison `(D, Z)` & Signed Completion (`EVE-00`, `DYN-01`):**
   - Supplying `D: X × X → R`, `Z: R → Bool`, diagonal `N(x, x)`, and an anchor `o` gives `N(x, y) := Z(D(x, y))`, `A(x, y) := ¬N(x, y)`, cocycle anchoring $D(x, y) = c(y) - c(x)$, and signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$, while zero-bit verdicts alone lose signs (`0 -> 1` vs `0 -> -1`) (`stage_s1_comparison_and_signed_completion`, [`report_fiber.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/verification/report_fiber.rs), [`gauge_cochain_complex.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/obstructions/gauge_cochain_complex.rs)).
3. **`S2` — Observer Pairing, Balance vs. Noether, & Quarter-Turn $J$ (`EVE-00`, `DYN-02`–`DYN-08`):**
   - Supplying an additive observer $L$ gives $g_L(a, b) = L(a)^\top L(b)$ with $\operatorname{Rad}(g_L) = \ker L$; graph balance $z_{k+1} = z_k + d_0^* j_k$ preserves vertex charge independently of Noether's theorem; and a compatible quarter-turn $J^2 = -I$ ($g(Jx, y) = -g(x, Jy)$) induces the $\mathbb{Q}(i)$ action $(a+ib)x = ax + bJx$ and Hermitian form $h = g + i g(J\cdot, \cdot)$, kept distinct from classical area-preserving flows and algebraic derivations $\delta = -i[H_0, \cdot]$ (`stage_s2_observer_pairing_and_j`, [`complex_structure_selector.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/foundations/reconstruction/complex_structure_selector.rs), [`complex_realification.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/geometry/complex_realification.rs)).
4. **`S3` — Phase-Blind Weights & Mixing Non-Descent (`EVE-01`, `EVE-02`, `DS-01`–`DS-02`):**
   - The simplex projection $\pi(c)_i = |c_i|^2$ leaves a real phase-fiber dimension deficit $(2n - 2) - (n - 1) = n - 1$; exponent $p = 2$ is not selected by the weight simplex alone (`(1/3, 2/3)` vs. `(1/5, 4/5)` at `(1, 2)`) and enters conditionally on linear norm-preserving mixing with interference.
   - Under Hadamard $(1, \pm 1)$ and rational orthogonal $U = ((3, 4), (-4, 3))/5$ on $(3, \pm 4)/5$, equal square weights separate after mixing; matrix descent holds iff each row has at most one nonzero entry (with zero retained); $I_3 = 0$ vanishes identically while $I_2 = 2\operatorname{Re}(\overline{c_1}c_2)$ (`stage_s3_phase_blind_weights`, [`born_ray.rs`](../../../../../../code/rust/math/finite_probability/born_ray.rs), [`phase_blind_quotient.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/foundations/reconstruction/phase_blind_quotient.rs), [`coherent_interference.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/dynamics/coherent_interference.rs)).
5. **`S4` — Double-Slit Records, Overlap & Quantum Eraser (`EVE-03`, `DS-03`–`DS-04`):**
   - Coupling path states to detector states $\Psi = \sum_i c_i |i\rangle \otimes |E_i\rangle$ with Gram overlap $G_{ij} = \langle E_j | E_i \rangle$ yields $\rho_S = \sum_{i,j} c_i \overline{c_j} G_{ij} |i\rangle\langle j|$ and $P = |a|^2 + |b|^2 + 2\operatorname{Re}(a^* b \langle d_L | d_R \rangle)$.
   - Unequal priors satisfy $V = 2\sqrt{w_1 w_2}|\gamma|$ and $D = \sqrt{1 - 4 w_1 w_2 |\gamma|^2}$ with $V^2 + D^2 = 1$ ($\le 1$ for noisy detectors; $(9/10, 1/10)$ at $|\gamma|=1$ gives $V = 3/5 \ne 1$). Exact rational unitary dilation $U = I_2 \oplus \frac{1}{5}\begin{psmallmatrix}3 & -4 \\ 4 & 3\end{psmallmatrix}$ yields three-step dephasing $1/2 \to 3/10 \to 9/50 \to 27/250$; quantum eraser subensembles $P(k|E_+) + P(k|E_-) = 2 f_U(w)_k$ sum flatly, and coherent reversal of all record qubits restores interference whereas discarding/resetting records does not (`stage_s4_double_slit_records`, [`bipartite_operator.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/states/bipartite_operator.rs), [`stinespring_dilation.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/channels/stinespring_dilation.rs), [`measurement.rs`](../../../../../../code/rust/tests/tfqm_everett/measurement.rs)).
6. **`S5` — Relative States, Branch Counting & the Worlds Verdict (`EVE-04`–`EVE-07`, `DS-05`–`DS-07`):**
   - Measurement isometry $|i\rangle|E_0\rangle \mapsto |i\rangle|E_i\rangle$ and observer coupling $\Psi' = \sum_i c_i |i\rangle|E_i\rangle|O_i\rangle$ yield definite record eigenstates of $R = \sum_i i |O_i\rangle\langle O_i|$ and local observable blindness $\langle\Psi'|F\otimes 1\otimes 1|\Psi'\rangle = \sum_i w_i F_{ii}$ when $G_{ij}\langle O_j|O_i\rangle = \delta_{ij}$.
   - Refinement conserves weights ($\sum_\alpha |c_i r_{i\alpha}|^2 = |c_i|^2$), while finite equal-weight branch counting reproduces Born weights iff all weights are rational—blocked by the roots $((5 \pm \sqrt{5})/10)$ of $5x^2 - 5x + 1 = 0$ and complemented by the $\mathbb{Q}(\sqrt{2})$ Galois-conjugate positive measure $\sigma(a^2) = 137/289 - (48/289)\sqrt{2}$ and non-canonical Bell-basis decomposition $(|00\rangle+|11\rangle)/\sqrt{2} = (|++\rangle+|--\rangle)/\sqrt{2}$.
   - Because the world predicate $\mathcal{W} \notin \operatorname{args}(\operatorname{Pred})$, adjoining $\mathcal{W}$ or $\neg\mathcal{W}$ leaves all trace predictions invariant (**worlds not needed, not excluded**); double-slit fringes do not establish consciousness (`DS-05`), simulation (`DS-06`), or many worlds (`DS-07`) (`stage_s5_everett_and_worlds`, [`everett.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/histories/everett.rs), [`relative_state_branching.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/histories/relative_state_branching.rs), [`branch_finegraining.rs`](../../../../../../code/rust/sciences/physics/quantum_physics/histories/branch_finegraining.rs)).

---

## 2. Connected Working-Paper Crosswalk

| Working Paper / Source | Ledger Range | Core Contribution Integrated into TFQM | Link |
|---|---|---|---|
| `ana_001_to_dynamics` | `DYN-01`–`DYN-08` | `U0` comparison, discrete momentum balance, Euler–Lagrange/Hamilton, area-preserving planar flow, Noether translation, and observer pairing / $J$ bridge | [`experiments/ana_001_to_dynamics/paper.md`](../../../../../../experiments/ana_001_to_dynamics/paper.md) |
| `ana_001_to_hamilton_jacobi` | `HJ-01`–`HJ-07` | Layered finite optimal-action recurrence (`best_append`), coarse-report extension countermodel, smooth endpoint HJ PDE, 1D free-particle witness | [`experiments/ana_001_to_hamilton_jacobi/paper.md`](../../../../../../experiments/ana_001_to_hamilton_jacobi/paper.md) |
| `ana_001_to_double_slit` | `DS-01`–`DS-07` | Phase-blindness, overlap-weighted interference, $V^2+D^2=1$ (unequal priors & mixed noise), rational unitary dilation, non-establishments | [`experiments/ana_001_to_double_slit/paper.md`](../../../../../../experiments/ana_001_to_double_slit/paper.md) |
| `ana_001_to_everettian_qm` | `EVE-00`–`EVE-07` | Python-only `S0`–`S5` derivation from `'<>'` to Everettian relative states, branch-counting irrationality, and $\mathcal{W}\notin\operatorname{args}(\operatorname{Pred})$ | [`experiments/ana_001_to_everettian_qm/paper.md`](../../../../../../experiments/ana_001_to_everettian_qm/paper.md) |
| `ana_001_to_finite_qm_wdp` | `FQW-01`–`FQW-07` | Algebraic generator $\delta = -i[H_0,\cdot]$, mixing non-descent, $(3/5)^p+(4/5)^p=1$, records, Bell $2 < 14/5 < 2\sqrt{2}$, Paper 080 resolutions | [`experiments/ana_001_to_finite_qm_wdp/paper.md`](../../../../../../experiments/ana_001_to_finite_qm_wdp/paper.md) |

---

## 3. Package witnesses (edition 1.2.0)

**AuthorityEffect:** None. $\mathcal{W} \notin \operatorname{args}(\operatorname{Pred})$.

The stage list above remains the origin reading. Executable checks for this edition are the package controls, not an import from `experiments/`.

| Item | Tag | Package pointer |
|---|---|---|
| S0–S5 chain | Terms, holds_on, Receipt | `derivation_chain` in [`code/python/everettian_deutsch_wallace_control.py`](../../code/python/everettian_deutsch_wallace_control.py) |
| Carriers | Witnessed [Python] | [`code/python/exact_carriers.py`](../../code/python/exact_carriers.py) (`QSqrt2`, `QSqrt5`) |
| Deutsch–Wallace conjugate | Derived [Lean 4], Witnessed [Python], Witnessed [Rust] | `dw_countermodel_norm_sum` in [`lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean`](../../lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean); `deutsch_wallace_counterexample`; `dw_galois_counterexample` in [`code/rust/finite_qm/src/lib.rs`](../../code/rust/finite_qm/src/lib.rs) |
| Golden polynomial | Witnessed [Python] | `golden_polynomial` |
| Coherent reversal | Derived [Lean 4], Witnessed [Python] | `coherent_reversal_restores_offdiag`; `coherent_reversal_witness` |
| Slit and eraser | see the slit note | [`u0_to_double_slit.md`](u0_to_double_slit.md) |

**EVE-00 through EVE-07, restated against the package.** EVE-00 is the inert mark and the comparison pair. EVE-01 and EVE-02 are phase-blind weights and the row-sparsity obstruction. EVE-03 is overlap, the identity $V^2 + D^2 = 1$, dilation, and the eraser. EVE-04 is the relative state with a finite observer register. EVE-05 is the golden weight $(5 \pm \sqrt{5})/10$, a root of $5x^2 - 5x + 1 = 0$ with no rational root. EVE-06 keeps the world predicate outside the arguments of Pred: worlds are not needed and not excluded. EVE-07 is the refusal to read DS-05, DS-06, or DS-07 as positive ontologies. Social thread counters are not part of this chain.

**Field classification (Derived [prose] for the route, Witnessed for the conjugate).** Let $a = (-3 - 8\sqrt{2})/17$. Then $a^2 = (137 + 48\sqrt{2})/289$ with $17^2 = 289$. The conjugation $\sigma(x + y\sqrt{2}) = x - y\sqrt{2}$ is a ring homomorphism fixing each rational, and

$$
\sigma(a^2) = \frac{137}{289} - \frac{48}{289}\sqrt{2}.
$$

Both $a^2$ and $\sigma(a^2)$ lie in $[0, 1]$ because $137^2 = 18769 > 2 \cdot 48^2$ and $152^2 = 23104 > 2 \cdot 48^2$ with $152 = 289 - 137$. The value is therefore not forced to the Born weight by the unit-interval demand alone.

**Sakana routes (Supplied literature; Derived [prose]).** Conditional Lemma 0 supplies observer-selection kernels $p(o \mid \Psi, \mathrm{data})$.

- **Route B2.** Classification over a conjugation-closed subfield of $\mathbb{C}$, without a continuity hypothesis. A Witt extension plus rational fine-graining forces the Born weights on $\mathbb{Q}$ and on $\mathbb{Q}(i)$. An order squeeze forces them on a real-closed field. On $\mathbb{Q}(\sqrt{2})$ the conjugate above is a non-Born value that remains inside $[0, 1]$. Branching indifference, measurement neutrality, and the choice of embedding carry the load. Continuity is not the load-bearing hypothesis in this route. Banks (arXiv:2001.07662) is Supplied for the separate remark that $\mathbb{Q}(i)$ is not $\mathbb{C}$.
- **Route A.** CSL scaling (Bassi and coauthors, 2013), the Diósi–Penrose length cited from Donadi and coauthors (2021), the mass scale cited from Fein and coauthors (2019), Oppenheim's postquantum classical gravity (2023), Frauchiger–Renner set beside Bong and coauthors on Local Friendliness (2020), and non-equilibrium Bohmian trajectories. All Supplied. None is a theorem of this package.
- **Route B1.** Exact branches versus emergent branches: Dowker and Kent (1996), Cotler, Penington, and Ranard (2019) on quantum mereology, and Schwindt (2012). Supplied.
- **Routes B3 and C.** Decision bounds of St. Petersburg type, personal-identity hypotheses, Steane (2003) set beside Deutsch's $10^{500}$ count, and the QM_091 scope fence. Supplied. The slit and eraser witnesses do not decide those arguments.

**QM_094.** Downgraded to a finite overlap statement. DER-24425 and DER-24440 are cited and not re-implemented. Finite relative states show an isometric refinement of overlap. They do not establish an ontological many-worlds verdict.

**QM_091 retag.** Scope fence. The decision argument does not establish the probability rule by assuming the conclusion.

**Open.** OWE-3885 stays open beside the conjugate witness (conductor data and the off-diagonal value $\sqrt{2} - 1$ are not discharged here). OWE-3008, OWE-3067, OWE-3135, OWE-3513, and OWE-4851 stay open.

**Receipt.** `receipt=everettian_deutsch_wallace`, `AuthorityEffect=None`.

