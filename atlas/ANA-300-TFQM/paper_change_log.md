## Post-merge reconciliation of the ANA-301 imports — 2027-01-02 (PR #2022 collision repair)

- The PR #2022 merge collision (squash `93ca0da9`) had reverted the review-pass content in the ANA-301 sources that TFQM-91/TFQM-92 register; the restoration at ANA-301 is now reflected here: TFQM-91 records the Laplacian-recurrence second proof, the polynomial-Laplacian corollary (ANA-301 CAW-23) and the `MultidimRigidity.lean` formal-hypothesis theorems alongside the finite core, keeping the CAW-17 evidence-component scoping and the conditionality of the rigidity content on CAW-17; TFQM-92 records the 2D classification (CAW-22A) as **derived (two independent written derivations)** with $V_{G1}$ verified in Family B, the sixth-order closure (CAW-22B) still **reported**, $d\ge3$ (CAW-22C) still **open**, and $V_{G1}$'s exactness as **not established**. The Goursat identity check is described as evaluation at one fixed rational point, $(3/2,-5/3)$. §6.2's bullet updated to match. No existing TFQM-nn row other than TFQM-91/TFQM-92 changed; no DAG node closed; ANA-200 untouched.

## Corrective pass on the ANA-301 imports — 2027-01-01 (AMBER review, PR #2022)

- TFQM-91's limit now scopes the CAW-17 evidence by component (coefficient arithmetic and supplied-expression agreement **checked**; contraction-basis completeness a derivation obligation; general formula not Lean-proved) and records the rigidity content as conditional on CAW-17, with closure depth written $\nu(d,U,\mathcal V;\mathcal O)$ (including the $d=1$ harmonic value $1$).
- TFQM-92 now points at the split ANA-301 subclaims CAW-22A (classification, reported) / CAW-22B (sixth-order elimination, reported) / CAW-22C ($d\ge3$, open), fences the polarization step to the holomorphic Goursat setting, and records that $V_{G1}$ eliminates only the first two obstructions. §6.2's bullet updated to match. No existing TFQM-nn row changed; no DAG node closed; ANA-200 untouched.

## Multidimensional obstruction update (PR #2022 review pass) — 2027-01-01

- `paper.md` §6.2 bullet and **TFQM-91** updated: polynomial rigidity now has two proofs (ball integration; Laplacian recurrence), the recurrence proof is mechanized at ANA-301 in `lean4/MultidimRigidity.lean` (the three rigidity theorems in formal-hypothesis form, ANA-301 CAW-20/21/23), and the polynomial-Laplacian corollary is included.
- **TFQM-92** updated: the 2D classification now rests on two independent written derivations agreeing on all parameters, and $V_{G1}$ is verified in Family B ($A=6$, $B=-\sqrt6$); the sixth-order closure remains **reported, not verified**; $d\ge3$ local rigidity **open**. No TFQM-nn row other than TFQM-91/TFQM-92 changed and no DAG node is closed by this entry. *(Entry restored by the 2027-01-02 reconciliation pass.)*

---

## Multidimensional obstruction imports from ANA-301 — 2027-01-01

- `paper.md` §6.2 gained a bullet registering the multidimensional obstruction hierarchy (ANA-301 §3.3): general coefficients $\mathcal O_2=\Delta^2V/(40m)$ and the indefinite reduced $\mathcal O_4$; rigidity for harmonic and polynomial classes in every dimension; the $V_{G1}$ counterexample to two-coefficient local rigidity in $d\ge2$; the reported 2D classification / sixth-order closure fenced as **reported, not verified**; $d\ge3$ local rigidity **open**.
- `paper_claim_ledger.md` gained the section "Multidimensional obstruction imports from ANA-301 (2027-01-01)": **TFQM-91** (coefficients + restricted-class rigidity; prose + exact computation + Lean finite core at ANA-301) and **TFQM-92** (counterexample checked; classification reported/open). No existing TFQM-nn row changed and no DAG node is closed by this entry.
- Verification at the source (ANA-301): Lean 4.35.0 `lake build` of `lean4/MultidimObstruction.lean` passes with axioms within $\{propext, Classical.choice, Quot.sound\}$; `python3 code/verify_multidim_obstruction.py` exits 0. ANA-200 was reviewed for applicability in the same pass: it contains no classical-action-wave or Fisher content, so no ANA-200 change was made.

---

# Change Log — Theory of Finite Quantum Mechanics (`010_theory_of_finite_quantum_mechanics`)

**AuthorityEffect:** None.

---

## GR-QM DAG imports — 2027-01-01

- `paper_claim_ledger.md` gained the section "GR-QM DAG imports (2027-01-01)": **TFQM-89** (DER-12701, area-spectrum ladder, DERIVED_CONDITIONALLY at source) and **TFQM-90** (DER-16579, joint Lorentzian causal spinor, LEAN4_AND_RUST_VERIFIED at source), plus located-not-copied fences for DER-24461, DER-15042 and DER-12610. No existing TFQM-nn row changed and no DAG node is closed by this entry.
- Copied `lean4/AreaSpectrumLadder.lean` and `lean4/JointLorentzianCausalSpinor.lean` from their `fm/lean/Aleph/WitnessedDifference/` owners, provenance blocks with source sha256 prepended, no declaration edited; registered both under a new `GrQmDagImports` lib at the end of `lean4/lakefile.lean`.
- Verification: in the first pass none — no `lake build` was run, and the copies' status was their DAG status at source. **Follow-up pass (same day):** `lake build GrQmDagImports` in a fresh clone of PR #1972's branch at head `9ee0388d`, Lean 4.35.0 — completed successfully, 4 jobs; only warnings are four pre-existing `dif_pos`/`dif_neg` deprecations in the DER-16579 source, not edited by this pass. The ANA-200 package build (75 jobs, Monograph included) also completed successfully.

---

## RN-025–RN-029 cross-registration and RN-029 open entry — 2026-12-25

- `paper_claim_ledger.md` Part 4 gained entry 6: **RN-029 (OPEN)** — sufficient retention without a complete externally supplied description of future comparison demands, with its solution criterion and the two excluded trivial non-solutions. No TFQM-nn claim was added and no DAG node is closed by it.
- The cross-paper evidence table gained a row for the Two Ships ledger entries `RN-025`–`RN-029` (ANA-200 two_ships ledger §5), at their earned levels: RN-025a PROVED (abstract witness) / RN-025b ASSUMED (physical reading), RN-026 CONDITIONAL on the propagator-factorization Term, RN-027/RN-028 PROVED/CHECKED on the named Lean and Python owners.
- Verification in this pass: Lean 4.35.0 `lake build TwoShipMemorySource IndependentComparison` and `lake build Aleph.Counterexamples` exit 0; targeted `#print axioms` over the twelve cited declarations, all within `{propext, Quot.sound, Classical.choice}`, no `sorryAx`; `python3 docs/ir/check_two_ship_memory.py` exit 0 (joint 3/5/8/8, per-ship 8/8); `python3 -m unittest test_check_claims_map` in `claims_map/` — 38 tests OK (the TFQM-nn ledger and antijoin surfaces are unchanged by this entry).

---

## Conditional Clifford–Cartan reconstruction — 2026-12-20

Added TFQM-81–86 within the existing chapter numbering. Reviewed the uploaded investigation against baseline `f3a7105a67b378b121fae497447e809b94d9e280`, especially its equal-weight mixer, CHSH sum of squares and qubit adjoint pairing. The new slice uses the existing Gaussian-rational, Cayley and Pauli carriers. The signed/tensor completion and observer/Hermitian pairing remain upstream terms, and the existing Born effect-valuation and classical Bell joint-extension results carry their stated assumptions.

- Sections 2.5–2.6 add the ternary Clifford algebra equivalence, a universal action on supplied triples, the two matrix-unit blocks of a finite scalar-field module, and the oriented Bloch orbit. The commutant restriction and finite multiplicity are checked in Lean. The order-six mixer, the distinct order-24 group after adjoining the quaternion subgroup, and the generic failure of raw three-way anticommutation are scoped separately.
- Section 5.2.2 adds the rational, coefficient-cleared CHSH certificate. The investigation's commutator difference is correct. The sign-reversed variant fails on a two-qubit Pauli control. The PR witness separates signed no-signalling gluing from the nonnegative and quantum-positive extensions.
- Sections 6.3–6.5 add determinant congruence and scalar rescaling, rational square/norm image restrictions, the positive Cartan pairing argument, the oriented spin–Hodge map, and finite pairing transport. Lean checks the determinant, scalar criteria, metric Hodge, both Pauli-coordinate inverses, spin equivariance for determinant-one lifts, and transport composition. The global rational Lorentz image, positive Cartan pairing, full commutant identification, and gravitational interface are argued in the manuscript.
- [GR source assessment](docs/clifford_cartan_gr_assessment.md) records the six dispositions and the Lean 4.33.0 to 4.35.0 boundary. The manuscript distinguishes a metric hinge return from additive or arbitrary comparison holonomy. The entrance demand selecting the positive mixer and the passage to a glued gravitational connection remain open.
- The equation registry was resynchronized with Pandoc 3.1.11.1. The baseline registry already had a formula-occurrence mismatch. All 866 existing equation IDs were preserved, and appended entries through E1034 register previously unbound and new manuscript expressions. Historical deposit hashes remain historical.

### Verification for this slice

| Command | Observed result |
| --- | --- |
| `lean --version` | Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. |
| `lake build CliffordCartanReconstruction` from `lean4` | Passed. 2,157 jobs in the scoped target with pinned Mathlib. |
| `lake env lean CliffordCartanAxioms.lean` from `lean4` | Passed for 28 declarations. `hodge_square` is axiom-free. `volume_relations`, `middle_degree_iff` and `hodge_defining_identity` use `propext`. The other declarations use `propext`, `Classical.choice` and `Quot.sound`. |
| `python3 code/python/clifford_cartan_control.py` | Passed. Exact arithmetic for 81 pairs of equal-weight mixers, both groups, the CHSH sign, all PR pair marginals, the oriented spin–Hodge basis, rational congruence fixtures, a Cartan Gram matrix and a central return. |
| `PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 python3 -m pytest code/tests/test_everett_double_slit_wdp.py -o addopts= -q` | 13 passed using pytest installed in the task environment. |
| `PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 python3 -m pytest code/tests -q` | Baseline collection fails. `test_finite_qm_package.py` requires `apps/codex_papers` in its repository-root sentinel, which the baseline Git tree does not contain. |
| `python3 scripts/paper_spine.py sync` and `python3 scripts/paper_spine.py check` | Both passed. |
| `git diff --check` | Passed. |

Rust replay was not executed. This checkout did not provide a Rust toolchain, and the new independent finite controls use the package's stdlib Python carrier.

---

## Version 1.2.0 — 2026-12-09

Package-local witnesses for field classification, slit complementarity, the eraser, and the generator crosswalk. Claims [TFQM-68] through [TFQM-80] are added. [TFQM-01] through [TFQM-67] are unchanged.

- New modules: `code/python/exact_carriers.py`, `code/python/everettian_deutsch_wallace_control.py`, `code/python/double_slit_complementarity_control.py`, `code/python/wdp_generator_crosswalk_control.py`, `code/tests/test_everett_double_slit_wdp.py`, and `lean4/finite_qm_core/FiniteQM/EverettAndSlit.lean`.
- `code/rust/finite_qm/src/lib.rs` gains `dw_galois_counterexample`, `double_slit_visibility_duality`, and `quantum_eraser_flat_sum`. `code/rust/finite_qm/tests/witnesses.rs` records the matching tests. A package-local run reported 20 passed tests in that file.
- `lean4/finite_qm_core/axiom_report.txt` lists 36 audited declarations (24 with no extra axioms, 12 with dependencies). New declarations use only `propext` and `Quot.sound`, or none.
- Source notes: `docs/sources/u0_to_everettian_qm.md`, `docs/sources/u0_to_finite_qm_wdp.md`, and `docs/sources/u0_to_double_slit.md`. The Everett, double-slit, and finite-QM WDP source trees stay in place. Each README and change log starts with the consolidation status line. Paper citations name those three notes and `code/python/everettian_deutsch_wallace_control.py`. The dynamics tree and the Hamilton–Jacobi tree stay.
- OWE-3885, OWE-3008, OWE-3067, OWE-3135, OWE-3513, and OWE-4851 stay open. QM_091 is a scope fence. QM_094 / DS-QM094 is a finite overlap statement. DER-24425 and DER-24440 are cited and not re-implemented.
- AuthorityEffect: None. The world predicate stays outside the arguments of Pred.

---

## Version 1.2.0 — 2026-12-11

Same package edition. Claim identifiers TFQM-01 through TFQM-80 stay. This pass binds the fiber-descent, Born-weight, visibility, eraser, and generator sentences to the controls that check them.

- Section 3.2 records the population fiber of `(3, ±4)/5` under the rotation with rows `(3/5, -4/5)` and `(4/5, 3/5)`. The next populations are `(49/625, 576/625)` and `(1, 0)`. `rotation_population_witness` checks the signed cross terms `-288/625` and `+288/625`. `EverettAndSlit.lean` `rotation_population_split` is a closed integer `decide` with no extra hypothesis. `Descent.lean` is cited with its section and `DecidableEq` hypotheses.
- Section 4.2 states that equal-weight branch counting represents the sector weights when every weight is rational, and that conjugation on `\(\mathbb{Q}(\sqrt{2})\)` permits another unit-interval assignment. The golden weight stays the Python polynomial check `golden_polynomial`.
- Section 5.4 derives \(V^{2}\) from the interference weight and \(D\) from the trace norm \(\lVert w_1\rho_1-w_2\rho_2\rVert_1/W\). Priors \(9/10\) and \(1/10\) with detector \(\mathrm{diag}(3/4,1/4)\) give \(V^{2}=9/100\), \(D^{2}=16/25\), and sum \(73/100\). The eraser's unconditional weight is the outcome-weighted mixture of the conditional intensities. Relative records predict the local expectation under a fixed measurement rule. An outcome, an observer register, and a physical clock are extra inputs.
- Section 6.1, in this binding pass, said that the product rule determines the generator up to a rational scalar and supplies no clock. That sentence is withdrawn in the wording clarification below. `leibniz_holds` remains a Python witness on the recorded sample matrices.
- The equation spine gains E0849 through E0866. `experiments/projection_obstruction` is removed from this tree. Its notes remain at commit `13f5b5b248095eb2c63ad176ac8c1c916311d074`. The earlier `sources/` trees remain at commit `50633c1e5bf1e8f16f48290dcf4a71a13d49c581`.
- `axiom_report.txt` lists 37 declarations. On 2026-12-11, `lake build` and `lake env lean Census.lean` replayed the named census under Lean 4.35.0. `rotation_population_split` depends on no axioms, and the other dependency lines matched that replay.
- Python `code/tests/test_everett_double_slit_wdp.py` passed (13 tests) with the debugging plugin disabled, because the package directory `code/` shadows the standard-library module of that name. Rust `cargo test --offline` in `code/rust/finite_qm` passed, including the 22 tests in `tests/witnesses.rs`. `lean` v4.35.0 accepted `EverettAndSlit.lean`.
- AuthorityEffect: None.

---

## Wording clarification on edition 1.2.0 — 2026-12-11

Claim identifiers TFQM-01 through TFQM-80 stay. This pass changes wording only. It does not add a claim, and it leaves the repair cost $\Phi_1$ as the stated minimum.

- Section 2.2 defines curvature on the quotient by $\Gamma_2([x]) = \|d_1 x\|_1$. The identity $d_1(x - d_0 h) = d_1 x$ uses the supplied relation $d_1 d_0 = 0$.
- The abstract, the guide row for section 3, section 3.1, and the $C_4$ item in section 5.2.1 state that the representatives $(1,1,0,0)$ and $(0,0,1,1)$ share $\Phi_1 = 2$ and do not define a map from the repair class to one sector-weight tuple.
- Section 3.2 separates the Bell amplitude population $(1,0,0,1)$ from the product-amplitude population $(1,1,0,0)$.
- Sections 5.4 and 6.1 state that a supplied derivation has Hamiltonian unique modulo $qI$. Adding $qI$ leaves the derivation unchanged. Multiplying the Hamiltonian rescales the derivation. Leibniz's rule does not select the derivation.

---

## Version 1.0.0-draft — 2026-12-03

### 1. Consolidated Monograph & Ledger Creation in Archive Band 006

Created the unified TFQM monograph package inside `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/`:

- [`paper.md`](paper.md): 9-section unified monograph integrating all `36` declared stages (`1,026` nodes, `1,034` routes, `1,078` records) alongside the Born-readout analysis (`finite_carriers_to_born.md`), finite-dynamics and classical-action/variety critique (`finite_dynamics_and_action.md`), consolidated Finite Quantum Mechanics exposition (`finite_quantum_mechanics.md` v0.55.0), FSP/Majorana/MUB extensions, `QM-207`–`QM-231` finite maps, Four-Wall Reconstruction Boundary, and connected live repository paths.
- [`paper_claim_ledger.md`](paper_claim_ledger.md): Master 48-claim register (`TFQM-01`–`TFQM-48`) tying every mathematical proposition, refutation, finite witness, and open boundary to live verified file paths under `lean4/finite_qm_core/`, `fm/`, `code/rust/`, `code/python/`, and `dag/`, plus the full 36-stage DAG status table and `QM-207`–`QM-231` crosswalk.
- [`paper_change_log.md`](paper_change_log.md): This provenance and verification record.

### 2. Primary Source Pins Used

- **Omega Codex baseline commit:** `9e370b253c45c44d32215640ce85e678d7726d35`
- **Pinned upstream TFQM revision:** `be848a5c3858ec1babe9201464bfc3cb66a2413a` (earlier tensor comparison pin `f80d98a507de34edfb3e77527ffd59ffc73ae73b`)
- **Primary source inputs:**
  - [`dag/derivations/`](../../../../dag/derivations/tfqm/README.md) (`dag/derivations/tfqm/`, `dag/derivations/integration/tfqm/*`, `dag/derivations/28_majorana/`, `dag/derivations/qm_problem_and_proof_atlas.md`, `dag/derivations/evidence/lean_receipts/`)
  - [`atlas/documentation/reconstruction_tfqm.tsv`](../../../documentation/reconstruction_tfqm.tsv)
  - [`docs/finite_carriers_to_born.md`](docs/finite_carriers_to_born.md) (moved from historical `quantum_like_files`)
  - [`docs/finite_dynamics_and_action.md`](docs/finite_dynamics_and_action.md) (moved from historical `quantum_like_files`)
  - [`docs/finite_quantum_mechanics.md`](docs/finite_quantum_mechanics.md) (moved from historical `quantum_like_files`)

### 3. Code Relocation (Historical `quantum_like_files/code` → Package `code/python/` & `code/rust/`)

Moved all 21 executable control files out of the historical `quantum_like_files` code directory into this package and removed the empty source directory (leaving historical prose documents untouched):

| Relocated Destination Path | Kind | SHA-256 Digest | Notes |
|---|---|---|---|
| [`code/rust/review_controls.rs`](code/rust/review_controls.rs) | Rust (standalone) | `738a644894da46fe2f1483875db1724305f907185a5bc49904cc3b868280f0e2` | Verified live against `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean` (`rustc --edition 2021 -O`, exit 0). |
| [`code/rust/sign_controls.rs`](code/rust/sign_controls.rs) | Rust (standalone) | `2e1bad9a569412b9764b4c44ff960f86dc172cb9cef193135ee2c156c10577f0` | Verified live (`rustc --edition 2021 -O`, 26/26 checks passed). |
| [`code/python/electroweak_dfm_weinberg_control.py`](code/python/electroweak_dfm_weinberg_control.py) | Python (stdlib) | `9ad60d818948ffbcd699e86dcbf8d183db7327c923821eac7c59db96d2d2b0b7` | Syntax checked + executed live (`evaluate_electroweak_dfm_weinberg_control()`, `True`). |
| [`code/python/finite_qm_expressibility_and_measurement_control.py`](code/python/finite_qm_expressibility_and_measurement_control.py) | Python (stdlib) | `fa87e97da569aad4be890cf2a0b7114e8ed37f5980fb5f8f4107387806e38a94` | Syntax checked + executed live (`11` Class I, `4` Class II, `3` Class III verified). |
| [`code/python/four_wall_reconstruction_and_operad_control.py`](code/python/four_wall_reconstruction_and_operad_control.py) | Python (stdlib) | `11a4ec8424c1902e50c98d5877d7294ba1713a26fc1c83dfd327548fef062a59` | Syntax checked + executed live (`5` operad stages, `all_four_walls_and_five_stages_verified=True`). |
| [`code/python/nonabelian_dfm_control.py`](code/python/nonabelian_dfm_control.py) | Python (stdlib) | `eb17bc8ea8ca6acc2bd92243ffb07881a690cec4a5bf7f57e22a627ef1476942` | Syntax checked + executed live (`run_qm213_nonabelian_dfm_control()`, Bianchi zero & tree factorization `True`). |
| [`code/python/pauli_spin_statistics_graph_control.py`](code/python/pauli_spin_statistics_graph_control.py) | Python (stdlib) | `2e921923df3380865c735c9dc5042cc1b3cb9faf5fe848a4735eb05833493e2e` | Syntax checked + executed live (`build_pauli_spin_statistics_certificate()`, `passed=True`, `K5 tors_Z2=1`). |
| [`code/python/symanzik_two_forest_bphz_control.py`](code/python/symanzik_two_forest_bphz_control.py) | Python (stdlib) | `e32e094a665de98b9255bfaab416337860c2b5090cf638a210cfd5f868617b4f` | Syntax checked + executed live (`all_graphs_f0_match_kirchhoff_schur=True`, `bphz_uv_boundary_poles_cancel_identically=True`). |
| `code/python/algebraic_bound_state_spectra_control.py` | Python (`finite_qm`) | `298ededb3265229c83db580a411f43333cfcadbba57e3a7aa9c922019e56a490` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/atomic_dirac_lamb_hartree_fock_control.py` | Python (`finite_qm`) | `7ff64c2d6cb9a5d4c3f6e4630d3f9ee55b8628465069c80f6ca0cf42253ff82b` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/context_parity_control.py` | Python (`finite_qm`) | `87212a6382798e37e38c1884babcc05738748eeffaaeabb02db9d90daccf3229` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.*`. |
| `code/python/dirac_ward_takahashi_control.py` | Python (`finite_qm`) | `f161d4f44d2539495e3e2c0ebbe1afce2180490805cae7d8c3696b1a716af6bb` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/dressed_qed_g2_control.py` | Python (`finite_qm`) | `b048ab989e960eb8b37b2acec4694ac464302f4004a79fa30a429dea0b1efe09e` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.*`. |
| `code/python/foundational_derivation_closure_control.py` | Python (`finite_qm`) | `4801fb7db683a9c1666a69faa31cea14d73332d329f3ba36e69c561210132d0a` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/holonomy_bridge_control.py` | Python (`finite_qm`) | `f87427d921ea0720ccc1bf4f5437d735819555147df31624cc9ad642240a959b` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.*`. |
| `code/python/page_wootters_tsirelson_wigner_control.py` | Python (`finite_qm`) | `c900514532c7c70aae6a358a9da258753f5b05f1c4009b2a601e2ae7` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/qcd_beta0_wilson_confinement_control.py` | Python (sibling) | `17da34da01e7f32404ac4f8db66c23ae1a0fc81a9562c2ab7c1070c46708693a` | Syntax checked (`py_compile`); runtime imports sibling `dressed_qed_g2_control` (`finite_qm`). |
| `code/python/qed_weak_hadronic_control.py` | Python (`finite_qm`) | `4a9ae98944c1b779808a0892c3ad47ae402f889cdd75fcc1ba96fe684d1bdda1` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/quadratic_readout_control.py` | Python (`finite_qm`) | `8700d2fbb87273a8136001504ab95c2c5fd392959d9c8b1049598895aa48b71c` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.*`. |
| `code/python/regge_gravity_ghz_chern_control.py` | Python (`finite_qm`) | `a54665c60672d28667340e39d22275960bdb02346c4cf9cdff3b7d7036ee072a` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |
| `code/python/vacuum_polarization_lamb_shift_control.py` | Python (`finite_qm`) | `6ce44eb4705a0f052d843811e42ab8573d314e5ca009405ba50947ede6570026` | Syntax checked (`py_compile`); runtime imports upstream `finite_qm.use_cases.*`. |

Note: the pre-edit SHA-256 above (`page_wootters_tsirelson_wigner_control.py`: `c900514532c7c70aae6a358a9da258753f5b05f1c4009b2a601e2ae7` -> exact prefix verified) and all 21 moved files were checked immediately after relocation, and temporary `/tmp/tfqm_*` binaries were deleted after execution.

### 4. Verification Summary & Scope Honesty

- **Live runs completed in this session:**
  - `rustc --edition 2021 -O` compile + run of [`code/rust/review_controls.rs`](code/rust/review_controls.rs) (`all controls hold`, exit 0) and [`code/rust/sign_controls.rs`](code/rust/sign_controls.rs) (`all 26 checks passed`, exit 0).
  - `python3 -B -m py_compile` across all `19` relocated files in `code/python/` (exit 0).
  - Direct execution of all `6` standard-library Python controls (`electroweak_dfm_weinberg_control`, `finite_qm_expressibility_and_measurement_control`, `four_wall_reconstruction_and_operad_control`, `nonabelian_dfm_control`, `pauli_spin_statistics_graph_control`, `symanzik_two_forest_bphz_control`).
  - Automated validation of relative Markdown links, cited on-disk Lean/Rust/Python repository paths, `TFQM-01`–`TFQM-48` 1-to-1 bijection between `paper.md` and `paper_claim_ledger.md`, LF line endings, MD004 list syntax, and terms wording.
- **Not rerun in this offline session:**
  - Lean 4 compilation (`lake build` / `AuditMub6Axioms`): Lean toolchain is not installed on this VM; all formal theorem claims reference on-disk `.lean` modules and preserved receipts under `dag/derivations/evidence/lean_receipts/`.
  - Workspace-wide Cargo tests (`cargo test` across `code/rust/Cargo.toml`) and the `13` Python modules requiring the external upstream `finite_qm.*` package hierarchy.

### 5. Prior Upstream Lineage Integrated Here

- **2026-10-14 (`v0.55.0`):** `finite_quantum_mechanics.md` and `finite_quantum_mechanics_claim_ledger.md` reconciled 67 source packages (`834` source claim rows) alongside Zenodo errata (`20683775`, `20550459`) and withdrew unproved 50-step completion assertions.
- **2026-11-15 — 2026-11-20:** TFQM DAG (`36` stages, `1,026` nodes, `1,034` routes, `1,078` records) and companion Rust crates (`engine_quantum_physics`, `variety_fisher`, `variety_graph`, `tfqm_*`, pure math libraries) and Lean 4 formalizations were integrated into Omega Codex.

### 6. Pending Package Milestones

1. Export standalone package-local `code/tests/`, `lean4/finite_qm_core/` snapshot (`lakefile.toml`, `axiom_report.txt`), `docs/` companion sheets (`descriptions.md`, `references.md`, `keywords.md`), and interactive notebooks if packaging an external release deposit.
2. Build publication LaTeX/PDF (`paper.tex`, `paper.pdf`) via `omega_engine_applications/omega_codex_apps/codex_papers` once local verification is scheduled.
3. Generate `MANIFEST.sha256` and `SHA256SUMS` after author sign-off.

### 7. Docs Relocation (Historical `quantum_like_files` → Package `docs/`, 2026-12-03)

Moved the remaining five Markdown files out of the historical `quantum_like_files` directory into [`docs/`](docs/finite_quantum_mechanics.md) and removed that empty source directory:

- [`docs/finite_carriers_to_born.md`](docs/finite_carriers_to_born.md) (byte-identical)
- [`docs/finite_dynamics_and_action.md`](docs/finite_dynamics_and_action.md) (byte-identical)
- [`docs/finite_quantum_mechanics.md`](docs/finite_quantum_mechanics.md) (relative link on line 557 updated for the new depth)
- [`docs/finite_quantum_mechanics_claim_ledger.md`](docs/finite_quantum_mechanics_claim_ledger.md) (byte-identical)
- [`docs/fsp_references.md`](docs/fsp_references.md) (originally placed at `docs/references.md`, later archived to `docs/fsp_references.md` in v1.1.0 with repaired `FermionSignOrbits.lean` link)

---

## Version 1.0.1-draft — 2026-12-04

Added the containerless-frontier extension connecting finite quantum mechanics (`TFQM`) with exact finite-gate factoring ([`experiments/rsabreak/paper.md`](../../../../experiments/rsabreak/paper.md)), Majorana readout obstructions ([`005_majorana/README.md`](../005_majorana/README.md)), and fermion-sign / continuum Coulomb hardness ([`004_sign_problem_fermions/README.md`](../004_sign_problem_fermions/README.md)):

- Updated [`paper.md`](paper.md): bumped metadata to `1.0.1-draft` (`2026-12-04`), expanded inline range to `[TFQM-01]`–`[TFQM-51]`, added live Lean 4.33.0 / Python / scoped Rust verification details in §8.2, added §9.4 (`TFQM-49`, `TFQM-50`, `TFQM-51`), and added References `29`–`34`.
- Updated [`paper_claim_ledger.md`](paper_claim_ledger.md): bumped version to `1.0.1-draft` (`2026-12-04`), updated the `Derived [Lean 4]` status note to cover the three live-verified 2026-12-04 modules alongside archived `lean4/finite_qm_core/` corpus receipts, extended Part 1 through `TFQM-51`, and added ledger rows `TFQM-49`, `TFQM-50`, and `TFQM-51`.
- Verified live with Lean 4.33.0 (`lean` exit code `0`, zero warnings) and `#print axioms` audit across all `51` public theorems (`26` in [`ContainerlessFactoringKernel.lean`](../../../../experiments/rsabreak/lean4/ContainerlessFactoringKernel.lean), `19` in [`MajoranaReadoutObstructions.lean`](../005_majorana/lean4/MajoranaReadoutObstructions.lean), `6` in [`ContainerlessSignPushforward.lean`](../004_sign_problem_fermions/lean4/ContainerlessSignPushforward.lean)): zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, all axioms strictly within `{propext, Quot.sound}`.
- Verified live exact integer/rational Python suites [`torus_readout.py`](../../../../experiments/rsabreak/code/tests/torus_readout.py) and [`containerless_frontier_checks.py`](../../../../experiments/rsabreak/code/tests/containerless_frontier_checks.py) (exit `0`) plus scoped Rust replays (`-p engine_majorana --lib kitaev_ring`, `3 passed`; `-p tfqm_fsp --test jordan_wigner_hop_sign`, `1 passed`).
- Preserved pinned historical verification receipts and Part 2 TFQM DAG counts (`1,026` nodes, `1,034` routes, `1,078` records) unchanged.

Review of this version corrected the directed Majorana bond away from equal hopping and pairing. The exact three-site Pfaffians distinguish hopping alone (0) from pairing alone (14) at the recorded parameters. The revised probability checks validate both retention branches. The factoring and fermion-sign papers now distinguish reflection coefficients from vectors, coordinate bounds from spectral bounds, and the finite identities from open factoring complexity questions.

---

## Version 1.0.2-draft — 2026-12-07

- §7.1.1 derives the sign of one fermion hop in the ordered occupation and antisymmetric particle bases (`TFQM-52`).
- §9.4.1 derives the variance of a controlled average-sign estimator and works a four-configuration example (`TFQM-53`).
- The archived Band 006 source manifest (`google_qm_qmc/sources.tsv`, commit `4cfb3f08~1`) identifies the four deposited papers and three implementation guides.

## Version 1.1.0 — 2026-12-07

### 1. Frozen Historical Snapshot Policy (`docs/finite_quantum_mechanics_claim_ledger.md`)

[`docs/finite_quantum_mechanics_claim_ledger.md`](docs/finite_quantum_mechanics_claim_ledger.md) (`420,304` B, `834` reconciled source claim rows across `67` source packages from v0.55.0, 2026-10-14) is retained unmodified as a **frozen historical snapshot**. Its `19` pre-existing relative links to legacy `publication_sources.md` and `claims/*.yaml` paths are historical provenance artifacts and are explicitly exempt from live-link resolution.

### 2. R1 (`ana_001`) Source Integration & Absorption (`docs/sources/`)

Sanitized and integrated the `U0 → L1–Hilbert → WDP` reading chains into `docs/sources/` (originally sourced from the pre-flatten `hamilton_noether_sources` layout where `check_programs.py` passed with `in-repo=78, broken=0`; `ana_001_to_l1_hilbert` was subsequently absorbed in full on 2026-12-08):

| Source Path (prior location) | Destination (under package root) | Dest Size (B) | Dest SHA-256 | Sanitization Notes |
|---|---|---:|---|---|
| `ana_001_to_l1_hilbert/07_l1_hilbert_source_map.md` (absorbed; pre-absorption `9,190` B, SHA-256 `e7bb69acb31207178b43d2b1e6249a5bca65abd41fb25d3d64404be43779a0d7`) | [`docs/sources/l1_hilbert_source_map.md`](docs/sources/l1_hilbert_source_map.md) | 9,079 | `55b92a4d98824b54c8acc57cac37e66bfbd5973bff0d1d7b1294d59e9ef49a13` | Replaced absolute host links with repo-relative `dag/derivations/` links and an explicit archival citation for the external adversary note; preserved `QM_122` SHA-256 custody hashes (`f4ef85f405ba846ddf92fd6bbd8fc7aaa86d658c4678b4b841989f2cb97ee004` v0.1.16 vs. `b9fbb3fe96d51eeffa65d4b5fb4bab27ab1a390b0b10a8e11058112f39683938` v0.2.0) and Paper 080 summary. |
| `ana_001_to_l1_hilbert/ana_001_to_l1_hilbert.md` (absorbed; pre-absorption `7,552` B, SHA-256 `ae3c259695cca7547c152ddb795daaf81719296937a0401c7c7179549872fc22`) | [`docs/sources/u0_to_l1_hilbert.md`](docs/sources/u0_to_l1_hilbert.md) | 7,481 | `a1cd9de95417c5d72c2d9db34543e19f0b5f3cc47a297fdacc01d7bd49e8b3f0` | Adjusted relative links to `experiments/aleph_to_dynamics/`, `l1_hilbert_source_map.md`, and `u0_to_finite_qm_wdp.md#source-connections-crosswalk`. |
| ana_001_to_finite_qm_wdp.md (removed) | [`docs/sources/u0_to_finite_qm_wdp.md`](docs/sources/u0_to_finite_qm_wdp.md) | 10,148 | `644c094b409ae3a2c6b4b622d92eb65c40296d6b44a9856660a469691169a2b6` | Adjusted relative links to `experiments/aleph_to_dynamics/` and preserved the full `Source connections crosswalk` (FQM v0.56.0, Proofs 2026-10-26, WDP v2.4.5). |

### 3. R3 (`qm` Package) Pull, Provenance, and Deletion Log

Pulled the standalone `qm` package (`29` non-cache files + `2` build-cache directories; no `.git` history) into `010_theory_of_finite_quantum_mechanics/` (`qm → omega_codex_1`), verified the standalone Lean 4.35.0 kernel and Rust `finite_qm` crate (`15` tests + `finite_qm_witness` + `dag_check` + `lean_join_check`), and removed the redundant external `qm` directory after hash verification.

#### Transferred Files (17 files)

| Source Path (under pre-deletion `qm/`) | Size (B) | Source SHA-256 | Destination (under package root) | Dest Size (B) | Dest SHA-256 | Disposition / Sanitization |
|---|---:|---|---|---:|---|---|
| `qm/docs/finite_qm_monograph.md` | 34,885 | `8d9134faae1c12912a2b13018fb3b5de733e1e59110339ee8058d4d182b95424` | [`docs/sources/finite_qm_monograph_fq.md`](docs/sources/finite_qm_monograph_fq.md) | 34,540 | `a8610606a60d0acf85d3daff3c8405fa10785e5d572bf5971a1e3bdad0d53ee6` | Sanitized host paths; mapped live targets to repo-relative paths and obsolete `qm/` paths to plain archival locators; preserved all `32` `FQ-*` headings. |
| `qm/docs/derivation_dag.json` | 18,007 | `a2450c1600ff77df3c90d89575050e20183e6cce061bfa48f42cd16bf1f28e8b` | [`docs/sources/fq_derivation_dag.json`](docs/sources/fq_derivation_dag.json) | 17,449 | `d8b99e617e69797f40b1ccb549a5d247e1ce2321d52d43706e2c067725cd028e` | Sanitized (`32` nodes, `42` edges, zero host paths). |
| `lean4/finite_qm_core/FiniteQM.lean` | 49 | `6181b083fd59a57c068ad7e31ae318ebf6d383e8a80e3ba431700365950b65bd` | [`lean4/finite_qm_core/FiniteQM.lean`](lean4/finite_qm_core/FiniteQM.lean) | 49 | `6181b083fd59a57c068ad7e31ae318ebf6d383e8a80e3ba431700365950b65bd` | Transferred byte-identical. |
| `lean4/finite_qm_core/FiniteQM/Fences.lean` | 1,246 | `ef28a1cbac1962e62c4c0dd3c9895a27074a5bd0cccba31f55224547745a7fbd` | [`lean4/finite_qm_core/FiniteQM/Fences.lean`](lean4/finite_qm_core/FiniteQM/Fences.lean) | 1,246 | `ef28a1cbac1962e62c4c0dd3c9895a27074a5bd0cccba31f55224547745a7fbd` | Transferred byte-identical (`18` typed markers). |
| `lean4/finite_qm_core/FiniteQM/Witnesses.lean` | 8,487 | `afe13b68a629917e962688a72fa9d1646aa606503c3b3a6561ad2e0840d1bbadc` | [`lean4/finite_qm_core/FiniteQM/Witnesses.lean`](lean4/finite_qm_core/FiniteQM/Witnesses.lean) | 8,487 | `afe13b68a629917e962688a72fa9d1646aa606503c3b3a6561ad2e0840d1bbadc` | Transferred byte-identical (`13` claim-mapped theorems + `3` helper theorems = `16` `theorem` declarations + definitions). |
| `lean4/finite_qm_core/claim_join.json` | 3,617 | `715a909bdbbd2c4d7f03039407faaefcf1692aece66f2c445e2fe2071d73463b` | [`lean4/finite_qm_core/claim_join.json`](lean4/finite_qm_core/claim_join.json) | 3,617 | `715a909bdbbd2c4d7f03039407faaefcf1692aece66f2c445e2fe2071d73463b` | Transferred byte-identical (`32` claim bindings). |
| `lean4/finite_qm_core/lake-manifest.json` | 101 | `642afb138e2197e78e5df8cb72e1346e84983ed0d44773de6500a7148c9b39ef` | [`lean4/finite_qm_core/lake-manifest.json`](lean4/finite_qm_core/lake-manifest.json) | 101 | `642afb138e2197e78e5df8cb72e1346e84983ed0d44773de6500a7148c9b39ef` | Transferred byte-identical. |
| `lean4/finite_qm_core/lakefile.lean` | 110 | `e6f984decbf659be7f3776e93b3bcfb86a6a6305f5a755c7d2dfe3a225e26341` | [`lean4/finite_qm_core/lakefile.lean`](lean4/finite_qm_core/lakefile.lean) | 156 | `0e7526ad3bb9c0883e66b09d49838a38a12e8b0b110454a7d949deec36f67f14` | Added explicit `srcDir := "."` and `roots := #[`FiniteQM]` for census replay compatibility. |
| `lean4/finite_qm_core/lean-toolchain` | 25 | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | [`lean4/finite_qm_core/lean-toolchain`](lean4/finite_qm_core/lean-toolchain) | 25 | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | Transferred byte-identical (`leanprover/lean4:v4.35.0`). |
| `code/finite_qm/Cargo.lock` | 153 | `1a5d77287660d26b2ce46fdcebfedadba2c34da8460be1421c6ee142c39e7a35` | [`code/rust/finite_qm/Cargo.lock`](code/rust/finite_qm/Cargo.lock) | 153 | `1a5d77287660d26b2ce46fdcebfedadba2c34da8460be1421c6ee142c39e7a35` | Transferred byte-identical. |
| `code/finite_qm/Cargo.toml` | 269 | `8629583587478640971f53829c56b995987f46f0bf3e4afd4ebfbcb5394f39c2` | [`code/rust/finite_qm/Cargo.toml`](code/rust/finite_qm/Cargo.toml) | 269 | `8629583587478640971f53829c56b995987f46f0bf3e4afd4ebfbcb5394f39c2` | Transferred byte-identical (`[workspace]` isolated; bins: `finite_qm_witness`, `dag_check`, `lean_join_check`). |
| `code/finite_qm/src/lib.rs` | 14,084 | `d956f2502e05a155de0d5499f372d97ef74cb1d56c7ddc1dbfe862f5ace44a05` | [`code/rust/finite_qm/src/lib.rs`](code/rust/finite_qm/src/lib.rs) | 14,084 | `d956f2502e05a155de0d5499f372d97ef74cb1d56c7ddc1dbfe862f5ace44a05` | Transferred byte-identical. |
| `code/finite_qm/src/check.rs` | 21,073 | `82317f58472183641ca8b7c761ceea4203205e69237468335d06d4fea2432d4a` | [`code/rust/finite_qm/src/check.rs`](code/rust/finite_qm/src/check.rs) | 21,073 | `82317f58472183641ca8b7c761ceea4203205e69237468335d06d4fea2432d4a` | Transferred byte-identical. |
| `code/finite_qm/src/bin/witness.rs` | 3,590 | `acb56cacf4b212ddbc8ddde4dacba7e8704642ce9b703a2906a1eff181b7714b` | [`code/rust/finite_qm/src/bin/witness.rs`](code/rust/finite_qm/src/bin/witness.rs) | 3,590 | `acb56cacf4b212ddbc8ddde4dacba7e8704642ce9b703a2906a1eff181b7714b` | Transferred byte-identical. |
| `code/finite_qm/src/bin/dag_check.rs` | 933 | `c46c8bc3733f8f788da10dab4d450ca6204b410b5f3751a8095d9be4ed0bade3` | [`code/rust/finite_qm/src/bin/dag_check.rs`](code/rust/finite_qm/src/bin/dag_check.rs) | 933 | `c46c8bc3733f8f788da10dab4d450ca6204b410b5f3751a8095d9be4ed0bade3` | Transferred byte-identical. |
| `code/finite_qm/src/bin/lean_join_check.rs` | 1,016 | `8bfd60e2b804284ce0a16a2b5b23f7e8c4e04fc10019485aa614dd5a3589e46e` | [`code/rust/finite_qm/src/bin/lean_join_check.rs`](code/rust/finite_qm/src/bin/lean_join_check.rs) | 1,016 | `8bfd60e2b804284ce0a16a2b5b23f7e8c4e04fc10019485aa614dd5a3589e46e` | Transferred byte-identical. |
| `code/finite_qm/tests/witnesses.rs` | 9,461 | `cb8c492061b00270f8ebd5e914c5ed9a99a972aa6083f2aa09f667ab0ef5faa1` | [`code/rust/finite_qm/tests/witnesses.rs`](code/rust/finite_qm/tests/witnesses.rs) | 9,519 | `127651f65091b6286cdc1aaae9e61440db17283f72a3e42ff398bbb6683ce4f7` | Updated `repo_file()` depth (`3` pops from `code/rust/finite_qm` to package root) and `docs/sources/` paths. |

#### Omitted Files & Build Caches (12 files + 2 cache trees)

| Source Path (under pre-deletion `qm/`) | Size (B) | Source SHA-256 | Disposition & Rationale |
|---|---:|---|---|
| `docs/qm_lean_inventory.yaml` | 103,951 | `07bc10a6c166642bcbd516a471268313958357cdb368769f0f33306fad2c1f9d` | **Omitted (summarized only):** `schema: qm-lean-inventory-1` census of `1,530` obsolete `.lean` host paths; omitted per host-path hygiene. |
| `docs/qm_swarm_record.yaml` | 40,556 | `94af9cb20fc37cee1d341c1a996487b31bdf23b9f5ef042dd9b4dc68589260dd` | **Omitted (`NoInternalReviewDossiersRule`):** Internal swarm execution log. |
| `docs/qm_uow_assignments.yaml` | 2,972 | `5385a93362c8c63c7384d974a27a6266cb11fca5a0856e2eb38afc32dff71abd` | **Omitted (`NoInternalReviewDossiersRule`):** Internal unit-of-work assignment table. |
| `docs/swarm_final_opponent-01.md` | 2,328 | `f7fe3cbface0df207c29d7fced65e266a9079b1810b5038870e2cd94f86c407c` | **Omitted (`NoInternalReviewDossiersRule`):** Internal opponent swarm output. |
| `docs/swarm_final_opponent-02.md` | 2,636 | `b7e0129214316c1faae706f476a8d889254e7cb500fa66a0e8c40252c6f1a753` | **Omitted (`NoInternalReviewDossiersRule`):** Internal opponent swarm output. |
| `docs/swarm_final_opponent-03.md` | 4,523 | `7e43ad118af25f462de76c5821256f45fed115767f27356a9348392d73c99060` | **Omitted (`NoInternalReviewDossiersRule`):** Internal opponent swarm output. |
| `docs/swarm_final_opponent-04.md` | 1,646 | `b093993633b19023e2ea733f9637e31cbe088535bdde9558ebf69c30175d6faa` | **Omitted (`NoInternalReviewDossiersRule`):** Internal opponent swarm output. |
| `docs/swarm_final_research-01.md` | 1,859 | `9d9f77eb10465f09e791a5d2c949e33499ba38937a10832510d6bd4117d75320` | **Omitted (`NoInternalReviewDossiersRule`):** Internal research swarm output. |
| `docs/swarm_final_research-02.md` | 2,028 | `b6cb32d4337c6b3f90b65e50ce4a65187522681f49e7456a345c7e18a3faf854` | **Omitted (`NoInternalReviewDossiersRule`):** Internal research swarm output. |
| `docs/swarm_final_research-03.md` | 5,159 | `b664f80cfb86d4e83d5f2aabde708b51eb054ae8991ffa05a458be667d622de4` | **Omitted (`NoInternalReviewDossiersRule`):** Internal research swarm output. |
| `docs/swarm_final_research-04.md` | 1,411 | `6234646fb58d85e265ed0da486702fc5439d5f75abb513cc7e36b13dd6735d2c` | **Omitted (`NoInternalReviewDossiersRule`):** Internal research swarm output. |
| `docs/swarm_judgments_verifier-01.md` | 4,329 | `dff5070c264031278cba1c066fd9822b71aa995c7611b8e4dd62e46c75b9962a` | **Omitted (`NoInternalReviewDossiersRule`):** Internal verifier swarm judgment log. |
| `lean4/finite_qm_core/.lake/` | 1,291,719 (26 files) | — | **Omitted (cache exclusion):** Rebuilt locally via `lake -d .../lean4 build`. |
| `code/finite_qm/target/` | 74,965,882 (572 files) | — | **Omitted (cache exclusion):** Rebuilt locally via `cargo test --offline --locked`. |

### 4. Manuscript, Ledger, Reference, and Spine Repairs (`v1.1.0`)

- Extended [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md) with `[TFQM-52]`–`[TFQM-61]` covering R1 (`U0 → L1–Hilbert → WDP`), R3 (`FiniteQM` / `finite_qm` / `FQ-RIVAL`), and live R2 developments (`DER-12310`–`DER-12312` `GaussianQuadraticSelector`, `SupportedJordanCatalogue`, `TFQ-0044` `AnyonRibbonRacahGauge`, `DiscreteDynamicsStone`, and `TFQ-0106`/`TFQ-0107`/`null_cone_replay`).
- Archived misplaced *Fermion Sign* reference sheet to [`docs/fsp_references.md`](docs/fsp_references.md) and authored TFQM [`docs/references.md`](docs/references.md), [`docs/descriptions.md`](docs/descriptions.md), [`docs/keywords.md`](docs/keywords.md), [`docs/claim_code_map.yaml`](docs/claim_code_map.yaml), and [`docs/lean_claim_map.md`](docs/lean_claim_map.md).
- Aligned `paper.md` centered header to `paper_spine.py` (`header_body()` + `0` Pandoc `RawBlock`/`RawInline` nodes), added `## Mechanism inventory`, repaired all broken repository links/backticks and References `[4]`, `[12]`, `[13]`, `[27]`, `[29]`–`[35]`, replaced `r=[0]` with `r=(0)`, fixed the stray `u_T[U]\,(v)^{-1}` link parse at line 403 of [`docs/finite_quantum_mechanics.md`](docs/finite_quantum_mechanics.md), and removed all forbidden hype words.

### Pre-merge comparison with the original manuscript

Compared the incoming v1.1 manuscript with the PR base and with the deposited v0.55 text. All nine numbered chapters and all 53 earlier TFQM claim IDs occur in the incoming edition. The [reading table](README.md#reading-the-original-alongside-this-edition) locates the thirteen original sections and distinguishes the historical manuscript from the separate 32-claim FQ companion.

The revised text restores the Tiles support argument and the withdrawn higher-triad and minimal-carrier claims, spells out the conditional selector proof, and corrects the power-rule example and the observable after record erasure. The Lean sources and their historical census are unchanged. The Rust witness now reports overflow in the checked Gaussian calculations and rejects invalid target indices on both descriptions of one transport step. The Rust join checker also matches the declaration to the individual FQ witness row and binds a status marker to its definition. The transfer table above records the original intake digests. The package manifests identify the reviewed bytes.

The PDF build now handles small parenthesized matrices, long code identifiers and the three mathematical symbols printed in monospaced text. Its internal chapter links use the destinations in the typeset document. The manuscript and equation registry retain their existing identifiers.

---

## 2026-12-08 — Final Absorption of `ana_001_to_l1_hilbert`

- Completed absorption of `07_l1_hilbert_source_map.md` (`9,190` B, SHA-256 `e7bb69acb31207178b43d2b1e6249a5bca65abd41fb25d3d64404be43779a0d7`) and `ana_001_to_l1_hilbert.md` (`7,552` B, SHA-256 `ae3c259695cca7547c152ddb795daaf81719296937a0401c7c7179549872fc22`) into [`docs/sources/l1_hilbert_source_map.md`](docs/sources/l1_hilbert_source_map.md) and [`docs/sources/u0_to_l1_hilbert.md`](docs/sources/u0_to_l1_hilbert.md) (verbatim mathematical content, sanitized host links, already integrated under `TFQM-54` in [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md)) and retired the duplicate `ana_001_to_l1_hilbert` source folder under `experiments/`.
- Repaired post-flatten relative links from [`docs/sources/u0_to_l1_hilbert.md`](docs/sources/u0_to_l1_hilbert.md) and [`docs/sources/u0_to_finite_qm_wdp.md`](docs/sources/u0_to_finite_qm_wdp.md) to [`experiments/aleph_to_dynamics/`](../../../../experiments/aleph_to_dynamics/virtual_work_from_difference.md), updated [`paper_claim_ledger.md`](paper_claim_ledger.md) row `TFQM-54`, and regenerated [`MANIFEST.sha256`](MANIFEST.sha256) and [`SHA256SUMS`](SHA256SUMS).

---

## 2026-12-08 — Observer-Regime Alignment, $\ell^1$/$\ell^2$ Separation, and Beyond-Bell Certificates (`[TFQM-62]`)

- Added [`code/python/observer_qm_witness.py`](code/python/observer_qm_witness.py) (`40,919` B, SHA-256 `ce75d2b61ef7c0e9b4853c2bd09e5c39b4219323c04ae3564a763322ad89f261`), registered in [`code/deposit_paths.py`](code/deposit_paths.py) (`STANDALONE_PYTHON_CONTROLS`), executing `19/19` exact `int` / `Fraction` checks with zero `SUPPLIED`-only placeholders:
  - **`W05`:** Explicit $C_4$ coboundary $(1,1,0,0) - (0,0,1,1) = d_0(0,1,2,1)$ with divergence-free dual witness $z=(1,1,1,1)$ ($\Phi_1 = 2$, grid min `2` over $\{-2,\dots,2\}^4$) and corrected primal $\omega=[1]$ / dual $z=[0]$ feasibility-trap naming.
  - **`W09`:** Unit-sum PR-box table ($\mathrm{TV}=2, N_{\min}=1/2, \mathrm{CF}=1$) with zero-gap primal/dual certificates alongside the `16`-scaled integer PR-box table $(+8,+8,+8,-8)$ ($W=16, N=8, W=2N$, correlators $(16,16,16,-16)$, $N/W=1/2$).
  - **`W10`–`W12`:** Live cross-checks against the exact rational certificates in [`040_bell_positive_extensions_and_projection_residuals`](../../000_anomalon_cosmos/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/README.md) (`3x3` $\mathbb{Q}(\sqrt{3})$ `36` cells / `64` assignments `CF = 4 N_min`; `5x5` `100` cells / `1,024` assignments `CF = 698/925`, `N_min = 167/925`, ratio `698/167 > 4`; unbounded family `3k - 4 + 3/(k+1)` across `25,810` complete contexts for $k \in \{2,3,4,5,8,12\}$ plus `256`-assignment $k=2$ replay), with deterministic standalone fallback outside the repository.
  - **`W15`–`W16`:** Exact $3\times 3$ diagonal Hermitian primal/dual certification on $K_{2,3}$ ($\Phi_0 = 6$ with $M = D_k/3$ vs. $\Phi_{\mathrm{all}} = 9/2$ with $\alpha_v = -I, M = D_k/4$, gap $3/2$) and exact $4\times 4$ CNOT erasure trace distance $12/25$ ($X\otimes X$ gap $24/25$) vs. BB84 classical-storage wall $3/4$.
- Added [`lean4/finite_qm_core/FiniteQM/ObserverQM.lean`](lean4/finite_qm_core/FiniteQM/ObserverQM.lean) (`4,527` B, SHA-256 `07c8ae16fdb58efe85ab37c259667ca4c7b3eccbade23d4e01d77bc867659b7a`, imported by [`lean4/finite_qm_core/FiniteQM.lean`](lean4/finite_qm_core/FiniteQM.lean)): `11` Init-only Lean 4.35.0 theorems (`7` axiom-free, `1` `[propext]`, `3` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`), updating [`lean4/finite_qm_core/axiom_report.txt`](lean4/finite_qm_core/axiom_report.txt) and [`lean4/finite_qm_core/Census.lean`](lean4/finite_qm_core/Census.lean) to `27` audited declarations while keeping all `32` `FQ-*` bindings in [`lean4/finite_qm_core/claim_join.json`](lean4/finite_qm_core/claim_join.json) intact (`lean_join_check` passing).
- Added companion exposition [`docs/observer_qm_l1_l2_regimes.md`](docs/observer_qm_l1_l2_regimes.md) (`26,165` B, SHA-256 `8262614e5a8d434d7dfa814ca8e9fec5cf689e459c416046237633a45ca62bdd`), integrated §5.2.1 (`[TFQM-62]`) into [`paper.md`](paper.md), updated [`paper_claim_ledger.md`](paper_claim_ledger.md), [`docs/claim_code_map.yaml`](docs/claim_code_map.yaml), [`README.md`](README.md), and [`code/tests/test_finite_qm_package.py`](code/tests/test_finite_qm_package.py), synchronized [`paper_math_spine.md`](paper_math_spine.md) (`E0765`–`E0796`) and [`paper_math_spine.json`](paper_math_spine.json), and regenerated [`MANIFEST.sha256`](MANIFEST.sha256) and [`SHA256SUMS`](SHA256SUMS).

---

## 2026-12-08 — Monograph Merge (`ana_001_to_everettian_qm`, `ana_001_to_finite_qm_wdp`, `dag/derivations/` Triage, & Containerless Five-Pillar Synthesis; `[TFQM-63]`–`[TFQM-67]`)

- Added [`docs/sources/u0_to_everettian_qm.md`](docs/sources/u0_to_everettian_qm.md) integrating the containerless `'<>'` $\to$ dynamics $\to$ double-slit $\to$ Everettian QM (`EVE-00`–`EVE-07`) $\to$ Finite-QM WDP (`FQW-01`–`FQW-07`) $\to$ Hamilton–Jacobi (`HJ-01`–`HJ-07`) pipeline, and reconciled [`docs/sources/u0_to_finite_qm_wdp.md`](docs/sources/u0_to_finite_qm_wdp.md) against the finite-QM WDP working paper (`FQW-01`–`FQW-07`).
- Merged `[TFQM-63]`–`[TFQM-67]` into [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md) (also fixing the Part 1 header range typo to `TFQM-01`–`TFQM-67`), [`docs/claim_code_map.yaml`](docs/claim_code_map.yaml), and [`code/tests/test_finite_qm_package.py`](code/tests/test_finite_qm_package.py):
  - `[TFQM-63]` (§5.3): Everettian measurement coupling $\Psi'=\sum_i c_i |i\rangle|E_i\rangle|O_i\rangle$, local Gram factor $G_{ij}\langle O_j|O_i\rangle$, coherent reversal vs. record discard, irrational golden-angle Born weights $(5\pm\sqrt{5})/10 \notin \mathbb{Q}$, and $\mathcal{W}\notin\operatorname{args}(\operatorname{Pred})$.
  - `[TFQM-64]` (§7.1): `DER-330` pre-metric exchange character (`ExchangeSignCharacter.lean`, `character_laws_do_not_force_nontrivial`, `no_free_three_involution`, `ZeroSumFree`) and `DER-166` `1,098`-graph two-occupant balance census (`SignedGraphBalance.lean`, `249` forests vs. `672` nonbipartite + `177` bipartite obstructed graphs).
  - `[TFQM-65]` (§7.2): Containerless Wheeler–DeWitt (`TFQ-1213`, Page–Wootters $W = S_C\otimes U_S$, indefinite discrete DeWitt supermetric in `FieldEquationConstraintReplay.lean`, `constraint_is_not_projector` in `ConstraintKernelProjector.lean`, $\Lambda$ calibration underdetermination, $s \mapsto s^3$ scaling mismatch, two-hinge cancellation) and discrete Hamilton–Jacobi recurrence & Bellman expansion (`HJ-02`/`HJ-04`/`HJ-07`).
  - `[TFQM-66]` (§9.3): Full `dag/derivations/` triage (`07`–`14`, `27`, `28_majorana`, `36_foc035_observer_presheaf`, Stage 8–10 `DER-14800`–`14901` via `EngineReasoningGates.lean` `evalDescentGate_iff_descends`, and `CLAIM_LEDGER.md` `OWE-3000` queue).
  - `[TFQM-67]` (§9.5): Containerless World Synthesis covering John Bell, Hugh Everett, the Fermion Sign, Wheeler–DeWitt, and why the finite `Terms`-indexed stack is complicated rather than complex.
- Replaced broken relative Markdown links referencing archived upstream Band 006 and `external_papers` paths deleted in commits `4cfb3f08` and `07503fa7` across [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), [`paper_change_log.md`](paper_change_log.md), and [`docs/references.md`](docs/references.md) with exact commit-pinned notes, synchronized [`paper_math_spine.md`](paper_math_spine.md) & [`paper_math_spine.json`](paper_math_spine.json), and regenerated [`MANIFEST.sha256`](MANIFEST.sha256) and [`SHA256SUMS`](SHA256SUMS).

## 2026-12-20 — finite-control adequacy and IR owner split (new integration branch)

- Added canonical `fm/lean/Aleph/FiniteControlDescent.lean` with a realized-report decoder iff contextual `Sound` criterion for all finite control words, and Q8 sign-loss, H₂ gate-energy and three-edge cycle-period negative fixtures. The controls and demands are supplied; no Born necessity, physical action selection, Einstein dynamics or TOE assertion is added.
- Routed the result through `Aleph.PhysicsAscent` and `Aleph.AlephPhysics`, retaining the paper-local PhysicsAscent and dynamics modules as imports.
- Statistically compared ten `One.IrLedger` proof blocks with the ten canonical `Aleph` modules. Replaced the eight declarations in the LiftReceipt block with re-export aliases, leaving nine code blocks and countermodels for subsequent source- and type-sensitive review.
- Added the read-only full-paper Lean inventory script and a claim ledger update. Builds/axiom printing for the changed revision remain UNEXECUTED here; PR #1582 receipts are SOURCE-RECEIPT and cannot validate this revision.
