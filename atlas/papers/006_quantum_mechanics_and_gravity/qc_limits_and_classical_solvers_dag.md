# Program Research DAG: Majorana Engineering Limits, Scalable QC Obstructions, and Classical Solvers / `P = NP`

**AuthorityEffect:** None. This DAG tracks prerequisite structure across declared **Terms**, formal finite-carrier obstructions, open physical/complexity bridge obligations, and explicit falsifier gates under `atlas/papers/006_quantum_mechanics_and_gravity/`. Edges denote prerequisite dependencies (`depends_on`), not logical implication or completed closure.

- **Machine-checked JSON graph:** [qc_limits_and_classical_solvers_dag.json](qc_limits_and_classical_solvers_dag.json)
- **Hypothesis register:** [qc_limits_hypothesis_register.md](qc_limits_hypothesis_register.md)
- **Dedicated Majorana DAG:** [majorana_research_dag.md](005_majorana/majorana_research_dag.md) ([majorana_research_dag.json](005_majorana/majorana_research_dag.json))

---

## Dependency Graph

```mermaid
flowchart TD
  QC_ROOT_01["QC-ROOT-01: Observer-indexed finite QM and MUB"] --> QC_ROOT_02["QC-ROOT-02: Finite Fock/GF2 and Ising algebra"]
  QC_ROOT_01 --> QC_H2_03["QC-H2-03: Finite phase precision and thermal ceiling"]

  QC_ROOT_02 --> QC_H1_01["QC-H1-01: Equal-spectrum Kitaev ring parity ambiguity"]
  QC_ROOT_02 --> QC_H1_02["QC-H1-02: Torus loop blindness, d=2 radius 0, QSP blind"]
  QC_H1_01 --> QC_H1_03["QC-H1-03: Open device and ABS/QP Terms M-R6"]
  QC_H1_02 --> QC_H1_03
  QC_H1_03 --> QC_H1_GATE["QC-H1-GATE: MS Majorana falsifier and scaling wall"]

  QC_ROOT_02 --> QC_H2_01["QC-H2-01: Correlated noise and octahedron magic-state cost"]
  QC_H2_01 --> QC_H2_02["QC-H2-02: FTQC independence Terms vs decoder latency"]
  QC_H2_02 --> QC_H2_03
  QC_H2_03 --> QC_H2_GATE["QC-H2-GATE: FTQC d=7->15->31 empirical falsifier"]

  QC_H3A_01["QC-H3A-01: Relativization, natural proofs, algebrization"] --> QC_H3A_02["QC-H3A-02: LP/SDP gaps on Phi_1 repair and 3-SAT"]
  QC_ROOT_02 --> QC_H3A_02
  QC_H3A_02 --> QC_H3A_GATE["QC-H3A-GATE: Constructive poly-time witness + kill suite"]

  QC_ROOT_02 --> QC_H3B_01["QC-H3B-01: Sign-free meron/SU2 vs generic NP/QMA hard"]
  QC_H3B_01 --> QC_H3B_02["QC-H3B-02: Dequantization and factoring without P=NP"]
  QC_H3A_01 --> QC_H3B_02

  QC_H1_GATE --> QC_SYNTH_01["QC-SYNTH-01: Tri-branch regime matrix and falsifiers"]
  QC_H2_GATE --> QC_SYNTH_01
  QC_H3A_GATE --> QC_SYNTH_01
  QC_H3B_02 --> QC_SYNTH_01
```

---

## Node Register

| Node ID | Branch | Status | Core Question / What Is Held on Terms | Primary Repo Evidence |
|---|---|---|---|---|
| `QC-ROOT-01` | Foundations | `ESTABLISHED_ON_DECLARED_TERMS` | Observer-indexed finite QM (`L1`/`L2`), exact rationals, booked phase, MUB dimension-6 bounds | [TFQM paper](010_theory_of_finite_quantum_mechanics/paper.md) · [MUB DAG](006_mub/derivations_dag.json) |
| `QC-ROOT-02` | Foundations | `ESTABLISHED_ON_DECLARED_TERMS` | Finite Fock carriers `Q(i)`, GF(2) cochain complexes, $\mathbb{Z}[\zeta_{16}]$ Ising algebra | [CarJordanWigner.lean](../../../../fm/lean/Math/WitnessedDifference/CarJordanWigner.lean) · [IsingMajoranaBraiding.lean](../../../../fm/lean/Math/Tfqm/IsingMajoranaBraiding.lean) |
| `QC-H1-01` | H1 MS Majorana | `ESTABLISHED_ON_DECLARED_TERMS` | Equal-spectrum Kitaev rings have opposite Pfaffian twist products for all $L \ge 2$ (`M-R1`) | [ReadoutObstructions.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean) · [majorana_fock_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) |
| `QC-H1-02` | H1 MS Majorana | `ESTABLISHED_ON_DECLARED_TERMS` | $2\times 2$ torus syndrome blindness (`M-R2`), radius-0 (`M-R3`), GF(2) $\ell^1=\ell^2$ (`M-R4`), QSP $\theta=0$ blindness | [TorusDistance.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean) · [Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) |
| `QC-H1-03` | H1 MS Majorana | `OPEN` | Physical device Hamiltonian + ABS disorder + non-local two-loop Terms (`M-R6`) | [Majorana DAG](005_majorana/majorana_research_dag.md) · [ReadoutControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean) |
| `QC-H1-GATE` | H1 MS Majorana | `OPEN` | Positive control (exponential length scaling under twist parity) vs disorder/QP failure ceiling | [Majorana DAG](005_majorana/majorana_research_dag.md) |
| `QC-H2-01` | H2 Scalable QC | `ESTABLISHED_ON_DECLARED_TERMS` | Correlated sub-Ohmic / non-Markovian crosstalk growth & stabilizer octahedron magic-state cost | [Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean) · [IsingMajoranaBraiding.lean](../../../../fm/lean/Math/Tfqm/IsingMajoranaBraiding.lean) |
| `QC-H2-02` | H2 Scalable QC | `OPEN` | Independent-noise FTQC threshold Terms vs correlated bursts & NP-hard $\Phi_1$ decoder latency | [paper.md](005_majorana/paper.md#4-tetron-arrays-and-the-cost-of-a-representative) · [pauli_noise.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/pauli_noise.rs) |
| `QC-H2-03` | H2 Scalable QC | `OPEN` | Observer phase precision & cryogenic/bandwidth ceiling per coherent gate volume | [TFQM paper](010_theory_of_finite_quantum_mechanics/paper.md) · [MUB proof](006_mub/quantitative-gap/proof.md) |
| `QC-H2-GATE` | H2 Scalable QC | `OPEN` | Empirical logical-error scaling ($d = 7 \to 15 \to 31$) with full decoder/cryo overhead accounting | [lp_dual.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs) |
| `QC-H3A-01` | H3a `P = NP` | `OPEN` | Relativization, natural proofs, and algebrization barriers constraining `P = NP` witnesses | [F2WitnessTrichotomy.lean](../../../../fm/lean/Math/WitnessedDifference/F2WitnessTrichotomy.lean) |
| `QC-H3A-02` | H3a `P = NP` | `OPEN` | LP/SDP extended-formulation gaps for general $\Phi_1$ repair (`QM_212-C15`) & 3-SAT | [lp_dual.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs) · [ExactWitnesses.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean) |
| `QC-H3A-GATE` | H3a `P = NP` | `OPEN` | Poly-time constructive solver + exact verifier + adversarial plant/mutation kill suite | [lp_dual.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/lp_dual.rs) |
| `QC-H3B-01` | H3b Classical Solvers | `ESTABLISHED_ON_DECLARED_TERMS` | Sign-free meron/SU(2) adjoint subclasses vs Troyer–Wiese NP-hard & clamped-nuclei QMA-hard regimes | [meron benchmark](004_sign_problem_fermions/paper.md#part-vi-meron-cluster-benchmark) · [004_sign_problem_fermions](004_sign_problem_fermions/README.md) |
| `QC-H3B-02` | H3b Classical Solvers | `OPEN` | Dequantization, tensor networks, and factoring boundaries orthogonal to `P = NP` | [majorana_fock_algebra.rs](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) |
| `QC-SYNTH-01` | Synthesis | `OPEN` | Combined decision matrix `(FTQC works, FTQC fails & P != NP, FTQC fails & P = NP)` | [Hypothesis register](qc_limits_hypothesis_register.md) |

---

## Claim Hygiene Summary

1. **What this DAG supports:** Explicit separation between finite-carrier results already checked in Lean 4 / Rust and the open physical-device, FTQC-threshold, and complexity Terms needed to adjudicate `H1`, `H2`, `H3a`, and `H3b`.
2. **What it does not support:** It does not establish hardware impossibility for MS Majorana or general FTQC, nor does it assert `P = NP` or solve generic sign-problem/QMA-hard instances.
3. **Narrowest defensible claim:** Any negative verdict on Majorana hardware (`H1`), scalable FTQC (`H2`), or positive verdict on classical NP solving (`H3a`) requires discharging explicit named physical Terms or complexity barriers recorded on the downstream `OPEN` nodes above.
4. **Next test needed:** The finite checks that were run are in [qc_limits_hypothesis_register.md](qc_limits_hypothesis_register.md) §5–§6 and `007_quantum_computing/code/qc_computation.py`. They do not close `QC-H1-03`, `QC-H1-GATE`, `QC-H2-GATE`, `QC-H3A-02`, `QC-H3B-01`, or `QC-SYNTH-01`. No cease-point ratio was derived. Node statuses in the JSON were not edited.

