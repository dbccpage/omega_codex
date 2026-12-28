# Majorana Consolidation & Math-Crate Inheritance Audit

**AuthorityEffect:** None. Records the canonical file naming schema, file-by-file content review, stale/duplicate removals, and math-crate dependency audit across `fm/lean/`, `code/rust/`, and `atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/`.

- **YAML Inventory:** [majorana_files_inventory.yaml](majorana_files_inventory.yaml)
- **Majorana Research DAG:** [majorana_research_dag.md](majorana_research_dag.md)
- **Hypothesis register:** [qc_limits_and_classical_solvers_dag.md — Hypothesis register (consolidated)](../qc_limits_and_classical_solvers_dag.md#hypothesis-register-consolidated)

---

## 1. Canonical Homes & Naming Schema

### Lean 4 Canonical Physics Directory: `fm/lean/Sciences/Physics/Quantum/Majorana/`

Registered as `[[lean_lib]] name = "MajoranaQuantum"` (`srcDir = "Sciences/Physics/Quantum"`) in [lakefile.toml](../../../../fm/lean/lakefile.toml):

| Canonical Module | Kind | Contents & Consolidated Sources |
|---|---|---|
| [Majorana/Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) | Core 4.33.0 | 39 theorems: GF(2) residual trichotomy, pairwise exclusion, nilpotency refusal, MZM boundary decoupling, transfer bounds, scalar tag refusals (strict superset of deleted `MajoranaF2Trichotomy.lean`, `MajoranaMZM.lean`, `MajoranaTransferBounds.lean`, and stale `005_majorana/lean4/MajoranaCore.lean`). |
| [Majorana/GinAndKitaev.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean) | Core 4.33.0 | 19 theorems: condensed `MajoranaGinCore` (involution sign cancellation, bulk Kitaev edge decoupling, BQNF terminal routing) + `KitaevHoneycombCore` (Z2 gauge link commutation, plaquette flux invariance, Ising mutual braiding distinction); replaces `MajoranaGinCore.lean`, `KitaevHoneycombCore.lean`, and stale `005_majorana/lean4/MajoranaGinCore.lean`. |
| [Majorana/ReadoutControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean) | Core 4.33.0 | 28 theorems in 5 disjoint namespaces: `MajoranaCosetWeightImport`, `MajoranaLegacyCarrierRetraction`, `MajoranaOpenEvidenceAdequacy`, `MajoranaOpenLindbladTransferEnvelope`, and `TetronFourModeCounts`. |
| [Majorana/ReadoutObstructions.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) | Core 4.33.0 | 19 theorems: 2×2 GF(2) torus chain complex loop blindness (`M-R2`), all-$L \ge 2$ Kitaev ring equal-spectrum opposite-Pfaffian parity products (`M-R1`), 3-site gap-closing zero Pfaffian control, and QSP $\theta=0$ phase blindness. |
| [Majorana/TorusDistance.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean) | Core 4.33.0 | 8 theorems: 2×2 torus distance 2, repair radius 0, four inhabited loop classes, weight-1 open defect (`M-R3`). |
| [Majorana/ExactWitnesses.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean) | Core 4.33.0 | 8 theorems: exact $\mathbb{Z}[\zeta_{16}]$ Ising hexagon/braid identities, odd-parity-cut LP weak duality ceiling/gap, twisted 1-cocycle non-exactness, and kernel/twist separation. |
| [Majorana/EvaluatorControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean) | Mathlib 4.36.0 | 10 theorems: exact rational open-system evaluator comparisons and non-Markovian/crosstalk transfer envelopes. |
| [Majorana/TetronHomology.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean) | Mathlib 4.36.0 | 10 theorems: rational tetron 4-mode count and homology Euler/Betti bounds. |

**Kept in Place Outside `Majorana/` by Architectural Role:**
- `fm/lean/Math/`: [IsingMajoranaBraiding.lean](../../../../fm/lean/Math/Tfqm/IsingMajoranaBraiding.lean), [CarJordanWigner.lean](../../../../fm/lean/Math/WitnessedDifference/CarJordanWigner.lean), [F2WitnessTrichotomy.lean](../../../../fm/lean/Math/WitnessedDifference/F2WitnessTrichotomy.lean) (foundational math layer).
- `fm/lean/Sciences/Physics/Quantum/FermionSign/`: [MajoranaCliffordParity.lean](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean), [KitaevSectorBlock.lean](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/KitaevSectorBlock.lean), [FermionSignAll.lean](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignAll.lean) (updated import to `Majorana.GinAndKitaev`).
- `fm/lean/ProofChecks/`: [KitaevChainImport.lean](../../../../fm/lean/ProofChecks/KitaevChainImport.lean) and 12 `DsQm212` / `Maj*` DAG contract files under `ProofChecks/Tfqm/Contract/{Challenge,Solution}/` (updated `MajEnvelopeNatArithmetic`, `MajTrichotomyPairwiseExclusion`, `MajTrivialH1NoClosed` imports to `Majorana.Core`).

---

### Rust Canonical Crate: `code/rust/sciences/physics/quantum_physics/majorana/` (`engine_majorana`)

All Majorana diagnostics and integration tests now live in `engine_majorana`:

| Module / Test File | Contents & Consolidation Action | Math-Crate Inheritance |
|---|---|---|
| [lib.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lib.rs) | Crate root, authority fence (`AuthorityEffect: None`), `Gf2Weight`; aliases `pub use repair_limit as repair_capacity;`. | Re-exports from math-backed submodules |
| [gf2_terminalizer.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/gf2_terminalizer.rs) | `GF2Matrix`, `Gf2CocycleClassifier`, `Cyclotomic16Element`/`Rational`, `GF2ScheduleStatus`, plus `GF2Matrix::to_f2_matrix()` delegating to `engine_number_theory::gf2::F2Matrix`. | `engine_number_theory` (`Rational`, `F2Matrix`) |
| [classify.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/classify.rs) | Cochain classification receipts and fixture replay (`classify_residual.json`). | Local `GF2Matrix` / `serde` |
| [complexes.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/complexes.rs) | `ChainComplexGf2`, surface grid builders, logical examples, plus `ChainComplexGf2::try_from_homology_lattice()` delegating to `engine_homology::square_lattice`. | `engine_homology::square_lattice` |
| [dual_observer.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/dual_observer.rs) | Exact rational observation map kernel check (`DETECTOR_INADEQUATE` vs `SEPARATED`) and Kitaev ring twist adequacy audit. | `engine_number_theory::rational` |
| [harmonic.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/harmonic.rs) | GF(2) `h1_basis`, `code_distance`, and $\ell^1$ discrete harmonic projection. | Local GF(2) / integer algebra |
| [holonomy.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/holonomy.rs) | Gauge transform & cyclotomic/GF(2) face holonomy receipts. | Local exact arithmetic |
| [lggr.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lggr.rs) | Local-Green / Global-Red torus witness. | `gf2_terminalizer`, `complexes` |
| [lp_dual.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs) | Odd-parity-cut exact rational LP dual witness (`certify_coset_weight_lp_dual`). | `engine_number_theory::rational` |
| [majorana_fock_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) | `FockCarrier`, CAR/JW Majorana operators, braid unitaries, and exact `kitaev_ring_parity_product` using exact rational Pfaffian. | `linear_algebra` (`BasicMatrix`, `exact_field`, `exact_pfaffian`), `engine_lie_theory::clifford`, `engine_number_theory::cyclotomic::GaussianRat` |
| [braid_action.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/braid_action.rs) & [multiqubit_braid.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/multiqubit_braid.rs) | Multi-qubit Ising/Majorana braid action over exact matrix fields. | `linear_algebra::exact_field` |
| [noise_mc.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/noise_mc.rs) & [pauli_noise.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/pauli_noise.rs) | Exact discrete Pauli channel matrices and noise scaling fixtures. | `linear_algebra`, `engine_number_theory` |
| [packet_wall.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/packet_wall.rs) & [hard_invariants.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/hard_invariants.rs) | Count-packet admissibility / defect walls and hard structural checks. | Pure crate types |
| [repair_limit.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/repair_limit.rs) | **Condensed:** now includes `repair_capacity_from_distance`, `assert_repair_capacity_invariant`, `min_weight_nontrivial` (deleted redundant `repair_capacity.rs`), plus coset decoding & LGGR demos. | `complexes`, `gf2_terminalizer` |
| [sparse_kitaev.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/sparse_kitaev.rs) | Sparse Kitaev matrix builder over exact rationals. | `linear_algebra::exact_field`, `engine_number_theory::rational` |
| [tetron.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/tetron.rs) | 2D tetron surface carrier topology & logical representatives. | `complexes`, `gf2_terminalizer` |
| [tests/majorana_syndrome_readout.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs) | Moved from `code/rust/tests/` (torus syndrome readout integration checks). | `engine_majorana` |
| [tests/majorana_parity_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_parity_algebra.rs) | Merged 784-line superset (retains `q16_braid_lp_dual_and_detector_adequacy_integration` + all Fock/Clifford/Kitaev checks). | `engine_majorana`, `engine_number_theory` |
| [tests/homology_lattice_parity.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/homology_lattice_parity.rs) | Moved out of `engine_homology` (`square_lattice_tests.rs`) + verifies `ChainComplexGf2::try_from_homology_lattice` and `GF2Matrix::to_f2_matrix`. | `engine_homology`, `engine_majorana` |

---

## 2. Deleted Stale & Duplicate Files

- **Lean 4 in `fm/lean/Sciences/Physics/Quantum/` (13 removed):**
  - 3 strict subsets folded into `Majorana/Core.lean`: `MajoranaF2Trichotomy.lean`, `MajoranaMZM.lean`, `MajoranaTransferBounds.lean`
  - 7 fragments condensed into `Majorana/GinAndKitaev.lean` & `Majorana/ReadoutControls.lean`: `MajoranaGinCore.lean`, `KitaevHoneycombCore.lean`, `MajoranaCosetWeightImport.lean`, `MajoranaLegacyCarrierRetraction.lean`, `MajoranaOpenEvidenceAdequacy.lean`, `MajoranaOpenLindbladTransferEnvelope.lean`, `TetronFourModeCounts.lean`
  - 3 originals moved into `Majorana/`: `MajoranaCore.lean`, `MajoranaEvaluatorControls.lean`, `TetronGf2Homology.lean`
- **Lean 4 in `005_majorana/lean4/` (8 removed, replaced by pointer [lean4/README.md](lean4/README.md)):**
  - `MajoranaCore.lean`, `MajoranaGinCore.lean`, `MajoranaReadoutObstructions.lean`, `MajoranaTorusDistance.lean`, `MajoranaExactWitnesses.lean`, standalone `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`.
- **Rust in `code/rust/` & `005_majorana/code/rust/`:**
  - Internal duplicate condensed & deleted: `code/rust/sciences/physics/quantum_physics/majorana/repair_capacity.rs`
  - Standalone duplicate test crate & root stub deleted: `code/rust/tests/majorana_syndrome_readout.rs`, `code/rust/tests/tfqm_majorana/` (`Cargo.toml`, `Cargo.lock`, `majorana_parity_algebra.rs`, `majorana_syndrome_readout.rs`)
  - Paper-local duplicate crate copy deleted (replaced by pointer [code/rust/README.md](code/rust/README.md), keeping `code/rust/readout_replay.rs`): `005_majorana/code/rust/Cargo.toml`, `005_majorana/code/rust/src/`, `005_majorana/code/rust/tests/`.
- **Preserved external snapshot (not deleted):** `code/rust/anomalon/omega_engine/crates_rs/omega_majorana/` stays intact as part of the separate pinned `code/rust/anomalon` snapshot workspace.

---

## 3. Math-Crate Dependency Audit (Inward Inheritance Check)

| Crate / Module | Pre-Audit Direction | Status / Action |
|---|---|---|
| `fm/lean/Math/**` | Zero imports from `Sciences/**` or `Majorana/**`. | Clean (`0` outward imports). |
| `code/rust/math/homology` (`engine_homology`) | **Inverted `[dev-dependencies]`:** depended on `engine_majorana` (`../../sciences/physics/quantum_physics/majorana`) for `square_lattice_tests.rs`. | **Fixed:** removed `engine_majorana` from `code/rust/math/homology/Cargo.toml`; moved comparison tests to `engine_majorana/tests/homology_lattice_parity.rs`; promoted `engine_homology` into `[dependencies]` of `engine_majorana`. |
| `code/rust/sciences/physics/quantum_physics/majorana` (`engine_majorana`) | Depended on `linear_algebra`, `engine_number_theory`, `engine_lie_theory` (`engine_homology` and `engine_fusion_categories` dev-only); `GF2Matrix` and `ChainComplexGf2` lacked direct math-crate bridges. | **Fixed:** `engine_majorana` now depends on `linear_algebra`, `engine_number_theory`, `engine_lie_theory`, `engine_homology` (plus dev `engine_fusion_categories`), with explicit delegation helpers `GF2Matrix::to_f2_matrix` and `ChainComplexGf2::try_from_homology_lattice`. |
| `code/rust/math/mub/Cargo.toml` *(non-Majorana)* | Optional `omega_workspace` feature includes `engine_quantum_physics` (`../../sciences/physics/quantum_physics`). | Recorded as out-of-scope MUB finding; untouched. |
| `code/rust/math/number_theory/Cargo.toml` *(non-Majorana)* | Integration test path `qm_campaign_totient_math_ownership` points to `../../sciences/physics/quantum_physics/verification/campaigns/advanced_targets.rs` (no `sciences/` dependency entry). | Recorded as out-of-scope number-theory test path; untouched. |
