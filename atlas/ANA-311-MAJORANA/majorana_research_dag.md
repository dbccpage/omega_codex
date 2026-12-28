# Majorana Research DAG (`005_majorana`)

**AuthorityEffect:** None. Maps all finite algebraic obstructions, Rust/Lean verifiers, and the remaining open physical-device obligations (`M-R6`) for `005_majorana` into their canonical consolidated module paths.

- **Machine-checked DAG:** [majorana_research_dag.json](majorana_research_dag.json)
- **File inventory YAML:** [majorana_files_inventory.yaml](majorana_files_inventory.yaml)
- **Consolidation & math audit:** [majorana_consolidation_and_math_audit.md](majorana_consolidation_and_math_audit.md)
- **Parent QC/P=NP DAG:** [qc_limits_and_classical_solvers_dag.md](../qc_limits_and_classical_solvers_dag.md) · **Hypothesis register:** [qc_limits_and_classical_solvers_dag.md — Hypothesis register (consolidated)](../qc_limits_and_classical_solvers_dag.md#hypothesis-register-consolidated)

---

## Dependency Graph

```mermaid
flowchart TD
  MAJ_01["MAJ-01: GF2 cochain trichotomy QM_212-C2..C4"] --> MAJ_02["MAJ-02: CAR/JW Clifford and parity"]
  MAJ_01 --> MAJ_05["MAJ-05: 2x2 torus loop blindness M-R2"]
  MAJ_01 --> MAJ_07["MAJ-07: l1=l2 identity and retraction M-R4"]

  MAJ_02 --> MAJ_03["MAJ-03: Kitaev GIN and edge decoupling"]
  MAJ_02 --> MAJ_04["MAJ-04: Equal-spectrum ring twist Pfaffians M-R1"]
  MAJ_02 --> MAJ_08["MAJ-08: Z-zeta16 Ising braid and octahedron"]

  MAJ_05 --> MAJ_06["MAJ-06: Radius 0 at d=2 and grid d=min_rc M-R3"]
  MAJ_06 --> MAJ_09["MAJ-09: LP odd-cut dual and Phi1 NP wall"]
  MAJ_08 --> MAJ_09

  MAJ_03 --> MAJ_10["MAJ-10: Non-Markovian, disorder, crosstalk, QSP blind"]
  MAJ_04 --> MAJ_10
  MAJ_09 --> MAJ_11["MAJ-11: Continuum Coulomb QMA-hardness fence"]
  MAJ_10 --> MAJ_11

  MAJ_04 --> MAJ_12["MAJ-12: Open Device Terms M-R6-1"]
  MAJ_10 --> MAJ_12
  MAJ_05 --> MAJ_13["MAJ-13: Open Two-Loop & Carrier Terms M-R6-2..3"]
  MAJ_06 --> MAJ_13
  MAJ_12 --> MAJ_13

  MAJ_09 --> MAJ_14["MAJ-14: MS Majorana engineering gate"]
  MAJ_11 --> MAJ_14
  MAJ_13 --> MAJ_14
```

---

## Node Table

| Node ID | Status | Topic | Canonical Lean & Rust Targets |
|---|---|---|---|
| `MAJ-01` | `ESTABLISHED_ON_DECLARED_TERMS` | GF(2) cochain complex & trichotomy | [Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) · [gf2_terminalizer.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/gf2_terminalizer.rs) · [classify.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/classify.rs) |
| `MAJ-02` | `ESTABLISHED_ON_DECLARED_TERMS` | CAR / Jordan–Wigner Clifford & Fock carrier | [CarJordanWigner.lean](../../../../fm/lean/Math/WitnessedDifference/CarJordanWigner.lean) · [MajoranaCliffordParity.lean](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean) · [majorana_fock_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) |
| `MAJ-03` | `ESTABLISHED_ON_DECLARED_TERMS` | Kitaev honeycomb GIN cancellation & boundary modes | [GinAndKitaev.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean) · [KitaevSectorBlock.lean](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/KitaevSectorBlock.lean) |
| `MAJ-04` | `ESTABLISHED_ON_DECLARED_TERMS` | Equal-spectrum Kitaev rings vs Pfaffian product (`M-R1`) | [ReadoutObstructions.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) · [majorana_fock_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) |
| `MAJ-05` | `ESTABLISHED_ON_DECLARED_TERMS` | 2×2 torus zero-syndrome 4 loop classes (`M-R2`) | [ReadoutObstructions.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) · [complexes.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/complexes.rs) · [dual_observer.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/dual_observer.rs) |
| `MAJ-06` | `ESTABLISHED_ON_DECLARED_TERMS` | Radius 0 on 2×2 torus & scalable grid distance (`M-R3`) | [TorusDistance.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean) · [repair_limit.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/repair_limit.rs) · [tetron.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/tetron.rs) |
| `MAJ-07` | `ESTABLISHED_ON_DECLARED_TERMS` | GF(2) $\ell^1 = \ell^2$, coset weight, retraction (`M-R4`) | [Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) · [ReadoutControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean) |
| `MAJ-08` | `ESTABLISHED_ON_DECLARED_TERMS` | Exact $\mathbb{Z}[\zeta_{16}]$ Ising braid/hexagon vs magic-state cost | [ExactWitnesses.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean) · [IsingMajoranaBraiding.lean](../../../../fm/lean/Math/Tfqm/IsingMajoranaBraiding.lean) · [braid_action.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/braid_action.rs) |
| `MAJ-09` | `ESTABLISHED_ON_DECLARED_TERMS` | Odd-parity LP weak duality & $\Phi_1$ NP-hardness fence | [ExactWitnesses.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean) · [lp_dual.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs) · [EvaluatorControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean) |
| `MAJ-10` | `ESTABLISHED_ON_DECLARED_TERMS` | Non-Markovian, disorder, $M(M-1)/2$ crosstalk, QSP blindness | [Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) · [ReadoutControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean) · [pauli_noise.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/pauli_noise.rs) |
| `MAJ-11` | `ESTABLISHED_ON_DECLARED_TERMS` | Clamped-nuclei continuum QMA-hardness fence ($b - a \ge 1$) | [README.md](README.md) · [claim ledger](paper_claim_ledger.md) |
| `MAJ-12` | `OPEN` | Open Device Terms (`M-R6` #1): Hamiltonian, bath, disorder | [Open readout terms](README.md#open-readout-terms) · [TetronHomology.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean) |
| `MAJ-13` | `OPEN` | Open Readout & Carrier Terms (`M-R6` #2–#3): two-loop correlator | [Open readout terms](README.md#open-readout-terms) · [dual_observer.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/dual_observer.rs) |
| `MAJ-14` | `OPEN` | MS Majorana engineering viability vs loss-of-route gate | [paper.md](paper.md#7-transfer-to-a-device-remains-open) · [Hypothesis register](../qc_limits_and_classical_solvers_dag.md#hypothesis-register-consolidated) |

---

## Claim Hygiene Summary

1. **What this DAG supports:** Exact mapping from every mechanized Majorana claim (`M-R1`–`M-R5`, `QM_212-C2`–`C17`) to canonical Core Lean 4 and `engine_majorana` Rust code, plus explicit isolation of open device Terms (`M-R6`).
2. **What it does not support:** Hardware validation or engineering refutation of InAs–Al nanowires/tetrons before `MAJ-12`–`MAJ-14` empirical Terms are supplied.
3. **Narrowest defensible claim:** Finite-carrier obstructions are checked inside their declared algebraic carriers, leaving `MAJ-12`–`MAJ-14` as open external bridge gates.
4. **Next test needed:** No \(\sigma_V/\Delta_0\), \(\gamma_{\mathrm{qp}}\tau_{\mathrm{braid}}\), or loop-SNR cease-point was derived. `MAJ-12`, `MAJ-13`, and `MAJ-14` stay `OPEN`. The separation is [qc_limits_and_classical_solvers_dag.md](../qc_limits_and_classical_solvers_dag.md#hypothesis-register-consolidated).

