# Change Log — Theory of Finite Quantum Mechanics (`010_theory_of_finite_quantum_mechanics`)

**AuthorityEffect:** None.

---

## Version 1.0.0-draft — 2026-12-03

### 1. Consolidated Monograph & Ledger Creation in Archive Band 006

Created the unified TFQM monograph package inside `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/`:

- [`paper.md`](paper.md): 9-section unified monograph integrating all `36` declared stages (`1,026` nodes, `1,034` routes, `1,078` records) alongside the Born-readout analysis (`finite_carriers_to_born.md`), finite-dynamics and classical-action/variety critique (`finite_dynamics_and_action.md`), consolidated Finite Quantum Mechanics exposition (`finite_quantum_mechanics.md` v0.55.0), FSP/Majorana/MUB extensions, `QM-207`–`QM-231` finite maps, Four-Wall Reconstruction Boundary, and connected live repository paths.
- [`paper_claim_ledger.md`](paper_claim_ledger.md): Master 48-claim register (`TFQM-01`–`TFQM-48`) tying every mathematical proposition, refutation, finite witness, and open boundary to live verified file paths under `lean4/`, `fm/`, `code/rust/`, `code/python/`, and `dag/`, plus the full 36-stage DAG status table and `QM-207`–`QM-231` crosswalk.
- [`paper_change_log.md`](paper_change_log.md): This provenance and verification record.

### 2. Primary Source Pins Used

- **Omega Codex baseline commit:** `9e370b253c45c44d32215640ce85e678d7726d35`
- **Pinned upstream TFQM revision:** `be848a5c3858ec1babe9201464bfc3cb66a2413a` (earlier tensor comparison pin `f80d98a507de34edfb3e77527ffd59ffc73ae73b`)
- **Primary source inputs:**
  - [`dag/derivations/`](../../../../dag/derivations/tfqm/README.md) (`dag/derivations/tfqm/`, `dag/derivations/integration/tfqm/*`, `dag/derivations/28_majorana/`, `dag/derivations/qm_problem_and_proof_atlas.md`, `dag/derivations/evidence/lean_receipts/`)
  - [`atlas/tfqm_migration.md`](../../../tfqm_migration.md)
  - [`atlas/reconstruction_tfqm.tsv`](../../../reconstruction_tfqm.tsv)
  - [`docs/finite_carriers_to_born.md`](docs/finite_carriers_to_born.md) (moved from `atlas/archive/quantum_like_files/`)
  - [`docs/finite_dynamics_and_action.md`](docs/finite_dynamics_and_action.md) (moved from `atlas/archive/quantum_like_files/`)
  - [`docs/finite_quantum_mechanics.md`](docs/finite_quantum_mechanics.md) (moved from `atlas/archive/quantum_like_files/`)

### 3. Code Relocation (`atlas/archive/quantum_like_files/code/` → Package `code/python/` & `code/rust/`)

Moved all 21 executable control files out of `atlas/archive/quantum_like_files/code/` into this package and removed the empty source `code/` folder (leaving historical prose documents in `atlas/archive/quantum_like_files/` untouched):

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
- **2026-11-15 — 2026-11-20:** TFQM DAG (`36` stages, `1,026` nodes, `1,034` routes, `1,078` records) and companion Rust crates (`engine_quantum_physics`, `variety_fisher`, `variety_graph`, `tfqm_*`, pure math libraries) and Lean 4 formalizations were integrated into Omega Codex as recorded in `atlas/tfqm_migration.md`.

### 6. Pending Package Milestones

1. Export standalone package-local `code/tests/`, `lean4/` snapshot (`lakefile.toml`, `axiom_report.txt`), `docs/` companion sheets (`descriptions.md`, `references.md`, `keywords.md`), and interactive notebooks if packaging an external release deposit.
2. Build publication LaTeX/PDF (`paper.tex`, `paper.pdf`) via `apps/codex_papers` once local verification is scheduled.
3. Generate `MANIFEST.sha256` and `SHA256SUMS` after author sign-off.

### 7. Docs Relocation (`atlas/archive/quantum_like_files/` → Package `docs/`, 2026-12-03)

Moved the remaining five Markdown files out of `atlas/archive/quantum_like_files/` into [`docs/`](docs/finite_quantum_mechanics.md) and deleted the empty `atlas/archive/quantum_like_files/` directory:

- [`docs/finite_carriers_to_born.md`](docs/finite_carriers_to_born.md) (byte-identical)
- [`docs/finite_dynamics_and_action.md`](docs/finite_dynamics_and_action.md) (byte-identical)
- [`docs/finite_quantum_mechanics.md`](docs/finite_quantum_mechanics.md) (relative link on line 557 updated for the new depth)
- [`docs/finite_quantum_mechanics_claim_ledger.md`](docs/finite_quantum_mechanics_claim_ledger.md) (byte-identical)
- [`docs/references.md`](docs/references.md) (relative links to `fermion_sign_on_finite_graphs.md`, `FermionSignOrbits.lean`, and `code/rust/sign_controls.rs` updated)

---

## Version 1.0.1-draft — 2026-12-04

Added the containerless-frontier extension connecting finite quantum mechanics (`TFQM`) with exact finite-gate factoring ([`experiments/rsabreak/paper.md`](../../../../experiments/rsabreak/paper.md)), Majorana readout obstructions ([`005_majorana/README.md`](../005_majorana/README.md)), and fermion-sign / continuum Coulomb hardness ([`004_sign_problem_fermions/README.md`](../004_sign_problem_fermions/README.md)):

- Updated [`paper.md`](paper.md): bumped metadata to `1.0.1-draft` (`2026-12-04`), expanded inline range to `[TFQM-01]`–`[TFQM-51]`, added live Lean 4.33.0 / Python / scoped Rust verification details in §8.2, added §9.4 (`TFQM-49`, `TFQM-50`, `TFQM-51`), and added References `29`–`34`.
- Updated [`paper_claim_ledger.md`](paper_claim_ledger.md): bumped version to `1.0.1-draft` (`2026-12-04`), updated the `Derived [Lean 4]` status note to cover the three live-verified 2026-12-04 modules alongside archived `lean4/` corpus receipts, extended Part 1 through `TFQM-51`, and added ledger rows `TFQM-49`, `TFQM-50`, and `TFQM-51`.
- Verified live with Lean 4.33.0 (`lean` exit code `0`, zero warnings) and `#print axioms` audit across all `51` public theorems (`26` in [`ContainerlessFactoringKernel.lean`](../../../../experiments/rsabreak/lean4/ContainerlessFactoringKernel.lean), `19` in [`MajoranaReadoutObstructions.lean`](../005_majorana/lean4/MajoranaReadoutObstructions.lean), `6` in [`ContainerlessSignPushforward.lean`](../004_sign_problem_fermions/lean4/ContainerlessSignPushforward.lean)): zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, all axioms strictly within `{propext, Quot.sound}`.
- Verified live exact integer/rational Python suites [`torus_readout.py`](../../../../experiments/rsabreak/code/tests/torus_readout.py) and [`containerless_frontier_checks.py`](../../../../experiments/rsabreak/code/tests/containerless_frontier_checks.py) (exit `0`) plus scoped Rust replays (`-p engine_majorana --lib kitaev_ring`, `3 passed`; `-p tfqm_fsp --test jordan_wigner_hop_sign`, `1 passed`).
- Preserved pinned historical verification receipts and Part 2 TFQM DAG counts (`1,026` nodes, `1,034` routes, `1,078` records) unchanged.

Review of this version corrected the directed Majorana bond away from equal hopping and pairing. The exact three-site Pfaffians distinguish hopping alone (0) from pairing alone (14) at the recorded parameters. The revised probability checks validate both retention branches. The factoring and fermion-sign papers now distinguish reflection coefficients from vectors, coordinate bounds from spectral bounds, and the finite identities from open factoring complexity questions.

## Version 1.0.2-draft — 2026-12-07

- §7.1.1 derives the sign of one fermion hop in the ordered occupation and antisymmetric particle bases. Two states with equal particle count give opposite signs.
- §9.4.1 derives the variance of a controlled average-sign estimator and works a four-configuration example. The Ising, QSP and chemistry comparisons specify the observable and cost in each source.
- The [claim ledger](paper_claim_ledger.md) records the two prose derivations as `TFQM-52` and `TFQM-53`. The [source manifest](../references/google_qm_qmc/sources.tsv) identifies the four deposited papers and three implementation guides.
