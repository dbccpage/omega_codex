# What a finite Majorana readout still has to separate

**AuthorityEffect: None.** Local note for a readout program. The finite carriers already written in this folder separate three lookalikes. A device certificate, a vendor record, and a physical zero mode stay open until the three Terms at the end are filled.

The moved package is `code/python/omega_engine_majorana`, copied from `omega_engine_majorana` and renamed so its imports resolve. Its non-claim list is `code/python/omega_engine_majorana/docs/majorana_nonclaims.md`. Schedule labels `Exact`, `ClosedResidual`, and `OpenObstruction` are diagnostic classes on a declared carrier. The 509 Python modules already flat under `code/` stay there. They are a separate tracked layer. This note does not delete them and does not treat the print demos as receipts. The Microsoft Y-junction demo prints a simulation banner.

## Where each witness sits

| Witness | Path | What this note uses it for |
| --- | --- | --- |
| All-L Kitaev parity product and the 2×2 syndrome obstructions | `../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean` | Core Lean 4.33.0 build (`lake build MajoranaQuantum` in `fm/lean`). |
| 2×2 distance and correction radius | `../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean` | Elaborated in `MajoranaQuantum` Core Lean 4.33.0 build (`fm/lean`). |
| Exact $\mathbb{Z}[\zeta_{16}]$ braid/hexagon, LP weak duality, and kernel/probe separation | `../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean` | Core Lean 4.33.0 proofs (zero Mathlib, zero `sorry`) resolving `TFQ-1171`, `TFQ-1181`, and `TFQ-1182`. |
| GF(2) class labels already consolidated | `../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean` | The weight identity is `rfl`. It does not supply a norm gap. |
| Integer replay | `code/python/readout_replay.py` and `code/rust/readout_replay.rs` | Same census for L = 2..12 and the 2×2 carrier; both Python and Rust replay run and match. |
| Regression suite | `code/tests/` and `../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs` | Exact $\mathbb{Q}(\zeta_{16})$ Ising checks, odd-parity-cut LP dual ceiling/gap, and kernel/twist adequacy audits. |
| Engine demo trichotomy | `code/python/omega_engine_majorana/engines/terminalizer.py` | Exact / ClosedResidual / OpenObstruction on the demo complex. |
| Crate, not copied | `code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs` | `kitaev_ring_parity_product` for rational parameters and 2 ≤ L ≤ 64. |

Consolidated Majorana Lean sources sit under `fm/lean/Sciences/Physics/Quantum/Majorana/` (Core 4.33.0 library `MajoranaQuantum`: `Core.lean`, `GinAndKitaev.lean`, `ReadoutControls.lean`, `ReadoutObstructions.lean`, `TorusDistance.lean`, `ExactWitnesses.lean`, plus Mathlib companions `EvaluatorControls.lean` and `TetronHomology.lean`; `FermionSign/MajoranaCliffordParity.lean` is Core-only). See [majorana_research_dag.md](majorana_research_dag.md), [majorana_files_inventory.yaml](majorana_files_inventory.yaml), and [majorana_consolidation_and_math_audit.md](majorana_consolidation_and_math_audit.md). `code/rust/sciences/physics/quantum_physics/computing/topological_quantum_computing.rs`, `error_correction/toric_code.rs`, `error_correction/stabilizer_code_distance.rs`, `matter/anyon.rs`, `majorana/multiqubit_braid.rs`, and `majorana/braid_action.rs` are finite braid or code calculations. They do not compute the ring Pfaffian.

## Claim M-R1

**Claim ID:** M-R1

**Status:** recorded

**Holds On (Terms):** Sites L ≥ 2, Majoranas ordered (a₁, b₁, …, a_L, b_L), quadratic form H = (i/4) γᵀ A γ with A real and antisymmetric, the same order at both twists. Boundary sign s = +1 is periodic and s = −1 is antiperiodic. On-site parameters (t, Δ, μ) = (0, 0, −1). Intersite parameters (1/2, 1/2, 0). Ground-state parity is read from the sign of the Pfaffian when A is nonsingular. A vanishing Pfaffian leaves that parity unnamed.

**Lean Symbol:** `kitaev_ring_parity_product_separates_all_L`

**Obstructed Inference:** Equal Kitaev-ring spectra can hide opposite boundary-parity products. Each of these pairings uses every Majorana once at unit strength, A_s² = −I_{2L}, and the positive single-particle energies are L copies of 1 at either twist. The Lean symbol states that the on-site Pfaffian product is +1 and the intersite product is −1 for every L = m + 2 ≥ 2. The Python replay checks L = 2..12, including A_s² = −I, and matches that sign pattern. The Rust file writes the same census. Spectra recorded at both twists do not decide which ring changes ground-state parity under the twist. `kitaev_ring_3_gap_closing_pfaffian_zero` records the 3-site control whose scaled Pfaffian is 0. The Python replay also prints that 0, and the scaled products 64 and −64 from the same theorem.

## Claim M-R2

**Claim ID:** M-R2

**Status:** recorded

**Holds On (Terms):** The 2×2 periodic grid with four vertices, eight ordered edges, and four plaquettes. Face and loop parities are in GF(2). Records that differ by a vertex coboundary are the same class for this task. Loop parities count only if they are readouts of the actual record.

**Lean Symbol:** `torus_syndrome_detector_inadequate`, `torus_no_syndrome_only_decoder`, `torus_one_bit_insufficient`, `torus_closed_count`, `torus_coboundary_count`

**Obstructed Inference:** A zero syndrome on the 2×2 torus does not name the loop class. The recorded counts are 32 closed records and 8 coboundaries. A zero record and the column loop both have face syndrome zero and sit in different classes, so no function of the face syndrome alone recovers the loop label. One binary reading is too small for four labels. `MajoranaTorusDistance.four_loop_classes_inhabited` checks that each of the four loop labels occurs on some closed record. The Python replay prints `loop_classes=4`. The Rust file contains the same census.

## Claim M-R3

**Claim ID:** M-R3

**Status:** checked

**Holds On (Terms):** The same 2×2 carrier. Distance is the least Hamming weight of a closed record that is not a vertex coboundary. The correction radius of a distance d is floor((d − 1) / 2).

**Lean Symbol:** `MajoranaTorusDistance.nontrivial_closed_min_weight_two`, `MajoranaTorusDistance.repair_radius_zero`, `MajoranaTorusDistance.weight_one_records_are_open`

**Obstructed Inference:** On this carrier the least nontrivial closed weight is 2, so the correction radius is 0. A weight-1 edge is an open defect. Two loop bits separate the four classes. They do not repair a single fault inside this code. A larger torus in the existing Rust crate records distance min(rows, cols); that statement is a pointer to `majorana/repair_limit.rs` and `majorana/tetron.rs`, not a theorem in the new Lean file. Face syndrome remains the wrong observable even when a later grid has room to repair one fault.

## Claim M-R4

**Claim ID:** M-R4

**Status:** killed

**Holds On (Terms):** A declared finite GF(2) carrier with entries in {0, 1}. Hamming weight is the count of ones.

**Lean Symbol:** `f2_weight_l1_l2_coincide`

**Obstructed Inference:** That symbol is `rfl`: the weight function equals the same fold written again. On this alphabet the count of ones is the only weight in the file. Naming a GF(2) cohomology class is not an ℓ¹-versus-ℓ² gap. The engine non-claim list says the same thing, and `QM_212-C17` already records it. A real Hodge comparison of ℓ¹ against ℓ² is a different object.

## Claim M-R5

**Claim ID:** M-R5

**Status:** reported

**Holds On (Terms):** The engine demo complex `D0 = [[1], [1], [0]]`, `D1 = [[1, 1, 0]]`, residuals `[1, 1, 0]`, `[0, 0, 1]`, and `[1, 0, 0]`.

**Lean Symbol:** none in this folder for these three matrices. The class split is the Python replay of `terminalize`.

**Obstructed Inference:** The replay requires the three statuses `Exact`, `ClosedResidual`, and `OpenObstruction` in that order. `OpenObstruction` means the declared parity relation fails for the supplied 1-cochain. The cause stays unnamed. The print demos, including the Y-junction banner, are not this check.

## Claim M-R6

**Claim ID:** M-R6

**Status:** open

**Holds On (Terms):** Any sentence that names a physical device, a laboratory Hamiltonian plus an environment, or a vendor certificate.

**Lean Symbol:** none

**Obstructed Inference:** No physical device and no vendor certificate. Three Terms are still empty.

1. Device Terms. A physical Hamiltonian and an environment in which both boundary conditions are implemented and the relative ground-state parity is resolved, with a stated uncertainty.
2. Readout Terms. Two loop parities, not the face syndrome alone.
3. Carrier Terms. An identification of the device degrees of freedom with the declared finite carrier.

Until those three are supplied, the finite separations stay inside the carriers above. The package fence withholds physical Majorana generation, hardware construction, a vendor-device check, certification from floating-point checks, syndrome decoding, and a physical tetron. A tetron in that package is a 2-cell of a declared finite carrier.

## What the readout keeps separate

1. A shared single-particle spectrum at both Kitaev twists, and the sign product of the two Pfaffians.
2. A zero face syndrome on the 2×2 torus, and the loop class of the closed record.
3. A distance-2 detector whose correction radius is 0, and a later grid whose distance might allow one repair.
4. A GF(2) class name, and an ℓ¹-versus-ℓ² gap.
5. A replayable algebraic receipt on a declared carrier, and a physical device or a vendor certificate.

**AuthorityEffect: None.**
