# Majorana models and readouts

Read the consolidated [manuscript](paper.md), [claim ledger](paper_claim_ledger.md), [edition history](paper_change_log.md), the condensed series [Covariance matrices](docs/01_covariance_matrices.md), [Fock space and Gaussian states](docs/02_fock_gaussian_states.md), and [Finite diagnostics](docs/03_finite_diagnostics.md), and the copied [FermionicLean library](lean4/FermionicLean/README.md). The monograph and the QM-212 note were absorbed into [paper.md](paper.md). Their claim ledgers were absorbed into [paper_claim_ledger.md](paper_claim_ledger.md).

## Formalization

The scoped finite covariance reconstruction is in [lean4/FermionicCovarianceCore.lean](lean4/FermionicCovarianceCore.lean), a root of `MajoranaPaper`. It is a finite matrix regression, not an all-mode Gaussian-state formalization. Existing canonical Jordan–Wigner and FermionicLean libraries retain their roles.

The [manuscript](paper.md) (claims `MAJ-C1` through `MAJ-C20`, and the earlier QM-212 identifiers) covers the finite models in this archive and which conclusions the available observations support. It uses the [claim ledger](paper_claim_ledger.md). The open readout terms are [below](#open-readout-terms). The consolidated planning and inventory artifacts are [majorana_research_dag.md](majorana_research_dag.md), [majorana_files_inventory.yaml](majorana_files_inventory.yaml), and [majorana_consolidation_and_math_audit.md](majorana_consolidation_and_math_audit.md). The moved GF(2) engine is [code/python/omega_engine_majorana](code/python/omega_engine_majorana), and the regression suite is [code/tests](code/tests). Integer replays are [code/python/readout_replay.py](code/python/readout_replay.py) and [code/rust/readout_replay.rs](code/rust/readout_replay.rs) (while canonical Rust crate sources and consolidated tests live in [`code/rust/sciences/physics/quantum_physics/majorana/`](../../../../code/rust/sciences/physics/quantum_physics/majorana), crate `engine_majorana`; see [code/rust/README.md](code/rust/README.md)). Canonical Core Lean 4.33.0 witnesses sit in [`fm/lean/Sciences/Physics/Quantum/Majorana/`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana) under library `MajoranaQuantum` (`Core.lean`, `GinAndKitaev.lean`, `ReadoutControls.lean`, `ReadoutObstructions.lean`, `TorusDistance.lean`, and `ExactWitnesses.lean`; see [lean4/README.md](lean4/README.md)), and the Mathlib-dependent companion modules [`EvaluatorControls.lean`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean) and [`TetronHomology.lean`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean) check against the in-repo Mathlib environment under `fm/lean/Math/MUB` (`Lean v4.36.0`; `fm/lean/lake-manifest.json` itself stays Core-only).

## Open readout terms

The Lean symbols for the finite readout are the paper copies in [lean4/](lean4/README.md): `kitaev_ring_parity_product_separates_all_L`, `kitaev_ring_3_gap_closing_pfaffian_zero`, `torus_syndrome_detector_inadequate`, `torus_no_syndrome_only_decoder`, `torus_one_bit_insufficient`, `torus_closed_count`, `torus_coboundary_count`, `four_loop_classes_inhabited`, `nontrivial_closed_min_weight_two`, `repair_radius_zero`, `weight_one_records_are_open`, and `f2_weight_l1_l2_coincide`. The integer census for $L = 2$ through $12$ and the $2\times 2$ carrier is [code/python/readout_replay.py](code/python/readout_replay.py) and [code/rust/readout_replay.rs](code/rust/readout_replay.rs). The standalone Rust census compiles directly with `rustc`. The separate paper crate carries seven byte-copied modules from `engine_majorana` and the tetron scaling fixture. [Rust evidence guide](code/rust/README.md)

`MajoranaCliffordParity.lean`, `EvaluatorControls.lean`, and `TetronHomology.lean` import Mathlib. The estate copies stay in `fm/lean`. This folder also keeps them in `lean4/`, and `lean4/mathlib` remains the Lean v4.36.0 package that builds them. The braid and code files that do not compute the ring Pfaffian stay in the estate crate.

**M-R6** is open. Three terms are empty.

1. Device terms. A physical Hamiltonian and an environment in which both boundary conditions are implemented and the relative ground-state parity is resolved, with a stated uncertainty.
2. Readout terms. Two loop parities, not the face syndrome alone.
3. Carrier terms. An identification of the device degrees of freedom with the declared finite carrier.

The pairings in the next section are read as $L$ copies of the single-particle energy $1$ at either twist. That list is this prose. `kitaev_ring_equal_sq_all_L` does not list those eigenvalues.

**AuthorityEffect:** None.

## Equal ring spectra, opposite boundary-parity products

**Statement** At two fixed points of the finite Kitaev ring, every positive single-particle energy is 1 for either of two boundary conditions. The product of the ground-state parities across those conditions is $+1$ for on-site pairing and $-1$ for intersite pairing.

**Holds On (Terms)** Use $L\ge2$ sites with Majoranas ordered $(a_1,b_1,\ldots,a_L,b_L)$ and the quadratic Hamiltonian $H=(i/4)\gamma^T A\gamma$, where $A$ is real and antisymmetric. Keep the same ordering at both twists. The boundary sign $s=+1$ is periodic and $s=-1$ is antiperiodic. The on-site parameters are $(t,\Delta,\mu)=(0,0,-1)$ and the intersite parameters are $(1/2,1/2,0)$.

**Discharges / Extends** The [existing three-site twist check](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_parity_algebra.rs) compared Pfaffians at one intersite parameter choice. The comparison below adds an on-site control with the same full single-particle energy list. Both gapped matrices are needed for the parity product. A zero mode at either twist leaves ground-state parity undetermined.

**Counterexamples / Excluded Scope** The two rings give an explicit ambiguity for spectroscopy in these models. Applying the result to a device requires a way to implement both boundary conditions and resolve their relative ground-state parity with quantified uncertainty.

countermodel: The on-site and intersite rings have identical single-particle spectra even when the spectra are recorded separately at both twists.

obstructs: Those spectra alone cannot decide which of these two rings changes ground-state parity under the twist.

**Lean / Rust / Receipt Pointers** The [Rust implementation and exact tests](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) use the crate's Kitaev coupling matrix and [exact rational Pfaffian](../../../../code/rust/math/linear_algebra/exact_pfaffian.rs). The general fixed-point statement follows from the pairing argument below. The finite replay compares $L=2$ through $12$. This supplement adds no Lean theorem. [Kitaev, *Unpaired Majorana fermions in quantum wires*](https://arxiv.org/abs/cond-mat/0010440) · [Matrix convention at the source revision](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs#L229-L263)

### Why the readouts differ

Each model pairs every Majorana exactly once at unit strength. On-site bonds join $a_j$ to $b_j$. Intersite bonds join $b_j$ to $a_{j+1}$, and the closing bond from $b_L$ to $a_1$ has coefficient $s$. Each signed pair gives a skew block whose square is $-I_2$. Thus $A_s^2=-I_{2L}$ and the spectrum of $iA_s$ is $L$ copies each of $+1$ and $-1$.

In the fixed Majorana order, the sign of a nonsingular coupling matrix's Pfaffian gives the ground-state parity. Each of these matrices has just one perfect matching in its Pfaffian expansion. The on-site matching has Pfaffian $+1$ for both twists. In the intersite matching the closing entry in the upper triangle is $A_{1,2L}=-s$, and all remaining paired entries are $+1$. Consequently the product $\nu=\operatorname{sgn}(\operatorname{Pf}A_+\,\operatorname{Pf}A_-)$ distinguishes the two models. Reordering both matrices in the same way cancels the two permutation signs.

| Pairing | Positive energies at either twist | Periodic Pfaffian | Antiperiodic Pfaffian | $\nu$ |
| --- | --- | ---: | ---: | ---: |
| On-site | $L$ copies of 1 | +1 | +1 | +1 |
| Intersite | $L$ copies of 1 | −1 | +1 | −1 |

### Rust replay

From the repository root, run

~~~sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_majorana --lib kitaev_ring
~~~

The crate exports `kitaev_ring_parity_product(sites, t, delta, mu)` for rational parameters and $2\le L\le64$. It uses two $2L$-dimensional coupling matrices and $O(L^3)$ rational field operations. It returns `Some(1)` or `Some(-1)` on nonsingular twists, `None` if either Pfaffian vanishes, and an error for unsupported sizes. The tests check skew symmetry, $A_s^2=-I$, each individual Pfaffian and the product. On three sites the Fock-space check also finds the ground energy $-3/2$ in exactly the parity sector predicted by each Pfaffian. Two separate three-site controls close the gap at just one twist each.

## A zero syndrome and two loop readings

**Statement** On the 2×2 periodic grid, the 32 zero-syndrome edge records form four classes under vertex coboundary changes. Horizontal and vertical loop parities distinguish all four classes. For this task, one four-valued tag or two binary readings are minimal.

**Holds On (Terms)** The supplied carrier has four vertices, eight ordered edges and four plaquettes. Face and loop parities use GF(2). The comparison identifies records differing by a vertex coboundary. The two loop parities must be obtainable as readouts of the actual record.

**Discharges / Extends** The existing [syndrome test](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs) exhibits different closed classes with equal syndrome. The [finite replay](../../../../experiments/rsabreak/code/tests/torus_readout.py) enumerates 256 records and 16 vertex assignments, finding 32 closed records, eight distinct coboundary changes and four loop labels with eight records each.

**Counterexamples / Excluded Scope** countermodel: a zero record and a nontrivial closed loop representative both return four zero face readings but lie in different classes. obstructs: recovering the class from face readings alone. The two-bit result concerns this finite model and its stated readout task. A physical measurement must supply and resolve the loop parities.

**Lean / Rust / Receipt Pointers** The local enumeration complements the Rust test and is a finite check, with no new Lean theorem. [Comparison with factoring](../../../../experiments/rsabreak/paper.md#two-loop-readouts-and-computational-work).

## Mechanized Core Lean 4.33.0 Readout Obstructions

**Statement** In [`ReadoutObstructions.lean`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean), three finite-carrier Majorana readout obstructions are mechanized without Mathlib or `sorry`: (1) the $2 \times 2$ $\mathbb{F}_2$ torus chain complex shows $d_1 \circ d_0 = 0$, coboundary invariance of loop parities, `DETECTOR_INADEQUATE`, failure of every face-only decoder, and two-bit minimality across the 32 closed records / 8 coboundaries / 4 loop classes; (2) extending the $L = 2..12$ Rust witness universally, for every $L = m + 2 \ge 2$ the on-site and intersite Kitaev rings share identical skew-symmetry and $A^2 = -I_{2L}$ while carrying opposite Pfaffian boundary-parity products ($\nu_{\text{onsite}} = +1$ vs $\nu_{\text{intersite}} = -1$), with a 3-site gap-closing negative control where the scaled Pfaffian vanishes; and (3) ideal $\theta = 0$ QSP response is translationally blind to phase $\varphi$.

**Holds On (Terms)** The finite $\mathbb{F}_2$ chain complex `(V4, E8, d0, d1, loops)`; all signed pairing sizes $L = m + 2 \ge 2$ and boundary twists $s \in \{+1, -1\}$ (`SignedPairing`); scaled 3-site matrix `kitaevScaled3` matching [`majorana_fock_algebra.rs`](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs); and QSP response maps of the form $\theta \cdot f(\varphi)$.

**Discharges / Extends** Mechanizes the torus two-bit readout check previously verified only in Python and Rust, lifts the `kitaev_ring` finite check ($L = 2..12$) to all $L \ge 2$, and formalizes the QSP $\theta = 0$ calibration blindness note in [`qsp-calibration.md`](https://github.com/dbccpage/omega_codex/blob/5456eeb04d9a851aabae8b837a2b26eaf346dc92/atlas/papers/006_quantum_mechanics_and_gravity/references/google_qm_qmc/docs/qsp-calibration.md).

**Counterexamples / Excluded Scope** countermodel: at 3 sites with $(2t, 2\Delta, 2\mu, s) = (1, 1, -2, 1)$ the scaled Pfaffian vanishes identically (zero mode of the finite ring). With $2\mu=-2$ and $s=1$, the unequal couplings $(2t,2\Delta)=(1,0)$ and $(0,1)$ yield scaled Pfaffians $0$ and $14$, respectively. At $\theta = 0$ distinct phases $\varphi_1 \ne \varphi_2$ yield identical QSP responses (`qsp_zero_theta_phase_blind`). obstructs: claiming non-abelian topological protection across closed bulk gaps or inferring gate phases from zero-angle CZ targets without separate physical terms.

**Lean / Rust / Receipt Pointers** [`torus_d1_comp_d0_eq_zero`, `torus_loops_coboundary_invariant`, `torus_zero_loops_is_exact`, `torus_loops_classify_closed`, `torus_syndrome_detector_inadequate`, `torus_no_syndrome_only_decoder`, `torus_one_bit_insufficient`, `torus_single_edge_open_defect`, `torus_closed_count`, `torus_coboundary_count`, `pairingMat_skew`, `pairingMat_sq_neg_id`, `kitaev_ring_equal_sq_all_L`, `pfaffian_onsite`, `pfaffian_intersite`, `kitaev_ring_parity_product_separates_all_L`, `kitaev_ring_3_gap_closing_pfaffian_zero`, `qsp_zero_theta_phase_blind`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) · [Rust `engine_majorana --lib kitaev_ring`](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) · [Rust syndrome test](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs) · [Frontier checks](../../../../experiments/rsabreak/code/tests/containerless_frontier_checks.py).

## Absolute Limits for Physical Majorana Realization

**Statement** Containerless finite-carrier algebra separates local syndrome classes and ideal Majorana ring invariants, but does not cross three hard boundaries: (1) physical hardware realization and dynamical decoherence packets (`QM_212-C1`) remain open external terms; (2) general $\Phi_1$ repair on unconstrained cochain instances is NP-hard (`QM_212-C15`) and binary $\mathbb{F}_2$ carries no $\ell^1 / \ell^2$ separation (`QM_212-C17`); and (3) continuum many-body electronic structure grounded by clamped binary or unit nuclear charges is QMA-hard with promise gap $b - a \ge 1$ ([275-01.pdf](https://github.com/dbccpage/omega_codex/blob/50633c1e5bf1e8f16f48290dcf4a71a13d49c581/experiments/external_papers/openai_math_review/papers/275-01.pdf), [275-02.pdf](https://github.com/dbccpage/omega_codex/blob/50633c1e5bf1e8f16f48290dcf4a71a13d49c581/experiments/external_papers/openai_math_review/papers/275-02.pdf)).

**Holds On (Terms)** Finite algebraic separations hold unconditionally inside the declared discrete carriers; hardware realization claims require physical device Hamiltonian and environment terms; continuum QMA-hardness applies to clamped-nuclei spinful continuum Coulomb Hamiltonians without supplied orbital basis reductions.

**Discharges / Extends** Pins the exact upper limit of containerless Majorana verification alongside the [claim ledger](paper_claim_ledger.md) and cross-links the sister boundaries in [TFQM §9.4](../010_theory_of_finite_quantum_mechanics/paper.md#94-containerless-frontier-factoring-majorana-readouts-fermion-signs-and-absolute-limits) and [fermion sign pushforwards](../004_sign_problem_fermions/README.md).

**Counterexamples / Excluded Scope** countermodel: equal-spectra Kitaev rings have opposite Pfaffian products yet share $A^2 = -I_{2L}$, while a positive unshifted complementary block can coexist with negative full-space energy when coupling is included. obstructs: claiming physical Majorana zero modes or general polynomial-time many-body ground-state decoders from finite algebraic invariants alone.

**Lean / Rust / Receipt Pointers** [`ReadoutObstructions.lean`](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) · [`ContainerlessSignPushforward.lean`](../004_sign_problem_fermions/lean4/ContainerlessSignPushforward.lean) · [275-01.pdf](https://github.com/dbccpage/omega_codex/blob/50633c1e5bf1e8f16f48290dcf4a71a13d49c581/experiments/external_papers/openai_math_review/papers/275-01.pdf) · [275-02.pdf](https://github.com/dbccpage/omega_codex/blob/50633c1e5bf1e8f16f48290dcf4a71a13d49c581/experiments/external_papers/openai_math_review/papers/275-02.pdf).
