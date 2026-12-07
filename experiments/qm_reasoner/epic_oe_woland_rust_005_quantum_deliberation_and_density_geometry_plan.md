# Epic Plan: Quantum Deliberation & Density Geometry (`EPIC-OE-WOLAND-RUST-005`)

**Epic ID:** `EPIC-OE-WOLAND-RUST-005`  
**Status:** `SPEC_ONLY`  
**Date:** 2026-08-27 (`America/New_York`)  
**Base snapshot:** `origin/main`  
**AuthorityEffect:** `None`  
**Council Governance:** `L3_logos_techne`  
**Target Crates:** [`omega_quantum_physics`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_quantum_physics), [`omega_majorana`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_majorana), [`omega_measurement`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_measurement), [`omega_q`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_q), [`omega_mub`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_mub), [`omega_general_relativity`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_general_relativity), [`omega_engines`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/omega_engine/crates_rs/omega_engines)  
**Source Python Estate:** `omega_engine/crates/quantum_physics/`, `omega_engine/crates/majorana/`, `omega_engine/crates/measurement/`, `omega_engine/crates/q/`, `omega_engine/crates/ontology_pd/`, `omega_engine/crates/observable/`, `omega_engine/crates/observer/` (69 Python files, ~13.5k lines)  
**Lead Specialist Retinue:** [`rip-rust`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/.agents/skills/rip-rust/SKILL.md) & [`panep-math-and-physics-prof`](file:///c:/Users/a343o/source/repos/anomalonpy-worktree/.agents/skills/panep-math-and-physics-prof/SKILL.md)  
**Target Coverage:** $\ge 91\%$ across Unit, Integration, and E2E Harnesses  
**Architectural Discipline:** Deep Modules (`codebase-design`), Clean Architecture, Density Matrix Positivity $\rho \ge 0$, Unit Trace $\text{Tr}(\rho)=1$, Uhlmann Fidelity, Non-Abelian Majorana Braiding  

---

## 1. Executive Summary & Goal

Quantum deliberation and density matrix geometry provide mathematical structures for modeling multi-perspective agent uncertainty, non-commutative evidence pooling, and quantum decision geometry. Key mathematical objects include:

- Density operators $\rho$ acting on finite Hilbert spaces $\mathcal{H}$, satisfying $\rho = \rho^\dagger$, $\rho \ge 0$ (positive semi-definite), and $\text{Tr}(\rho) = 1$.
- Quantum information metrics: von Neumann entropy $S(\rho) = -\text{Tr}(\rho \log \rho)$, quantum relative entropy $S(\rho \| \sigma)$, and Uhlmann fidelity $F(\rho, \sigma) = \left(\text{Tr}\sqrt{\sqrt{\rho}\sigma\sqrt{\rho}}\right)^2$.
- Positive Operator-Valued Measures (POVM) $\{E_m\}$ satisfying $\sum_m E_m = I$ and $E_m \ge 0$.
- Mutually Unbiased Bases (MUB) and Majorana zero-mode non-abelian braiding matrices $\gamma_i \gamma_j + \gamma_j \gamma_i = 2\delta_{ij}$.

In the legacy Python implementation (`crates/quantum_physics/`, `crates/majorana/`, `crates/q/`), matrix square roots, eigendecompositions, and tensor products rely on NumPy/SciPy bindings with significant serialization and type-conversion overhead.

This epic ports the entire quantum, Majorana, measurement, and MUB estate to native Rust in `omega_quantum_physics`, `omega_majorana`, `omega_measurement`, `omega_q`, and `omega_mub`. Applying **deep module design**, these crates expose a small, high-leverage interface (`DensityMatrix`, `PovmMeasurement`, `MajoranaBraidingEngine`, `MubCatalog`) with SIMD-accelerated complex matrix multiplication and hermitian eigendecomposition.

```mermaid
graph TD
    A["Agent State Vectors |psi_k> & Probabilities p_k"] --> B["omega_quantum_physics::DensityMatrix rho"]
    B --> C["Hermitian Eigendecomposition rho = sum lambda_i |e_i><e_i|"]
    C --> D["von Neumann Entropy S(rho) & Uhlmann Fidelity F(rho, sigma)"]
    B --> E["omega_measurement::PovmEngine"]
    E --> F["State Collapse & Born Rule Probabilities P(m) = Tr(E_m rho)"]
    D & F --> G["omega_majorana::BraidingEngine (gamma_i gamma_j + ...)"]
    G --> H["omega_mub::MutuallyUnbiasedBases"]
```

---

## 2. Deep Module Architecture & Seam Discipline

Following the `codebase-design` framework:

### 2.1 Interface vs Implementation (Depth as Leverage)

- **Small Public Interface**:
  - `DensityMatrix::from_pure_state(psi: &StateVector) -> Self`
  - `DensityMatrix::von_neumann_entropy(&self) -> f64`
  - `DensityMatrix::fidelity(&self, other: &DensityMatrix) -> f64`
  - `PovmMeasurement::measure(&self, rho: &DensityMatrix, rng_seed: u64) -> (usize, DensityMatrix)`
  - `MajoranaEngine::braid(&self, braid_word: &[BraidGenerator]) -> UnitaryOperator`
- **Deep Encapsulated Implementation**:
  - Encapsulates LAPACK-free pure-Rust hermitian Jacobi eigenvalue solvers for small $N \le 16$ with guaranteed precision and zero C-library dependencies.
  - SIMD-vectorized complex arithmetic using AVX2/NEON intrinsics (`Complex<f64>`).
  - Cache-aligned representations for MUB matrices and Clifford group generators.
- **The Deletion Test**: If `omega_quantum_physics` were deleted, every agent deliberation loop would have to re-implement matrix square roots, trace-normalization guards, and POVM collapse logic.

### 2.2 Designing for Testability

1. **Accept Dependencies, Don't Create Them**: Density matrices accept raw complex arrays or state vectors; measurement engines accept explicit deterministic seeds (`rng_seed: u64`) rather than relying on ambient entropy.
2. **Return Results, Don't Produce Side Effects**: Measurement returns immutable `(outcome_index, post_measurement_state)` pairs without mutating input matrices.
3. **Small Surface Area**: 4 primary entrypoints cover all density matrix algebra, information metrics, POVM collapse, and Majorana braiding.

---

## 3. Python Source Modules vs. Rust Target Mapping

| Python Source Module | Python Files | Python Lines | Rust Target Crate & Module | Deep Module Interface / Seam |
| :--- | :--- | :--- | :--- | :--- |
| `crates/quantum_physics/*.py` | 17 | 3,509 | `omega_quantum_physics::*` | `DensityMatrix`, `StateVector`, `VonNeumannEntropy`, `QuantumFidelity`, `PartialTrace` |
| `crates/majorana/**/*.py` | 36 | 4,270 | `omega_majorana::*` | `MajoranaFermion`, `BraidingEngine`, `CliffordAlgebra`, `TopologicalQubit` |
| `crates/measurement/*.py` | 2 | 217 | `omega_measurement::*` | `PovmMeasurement`, `ProjectiveMeasurement`, `MeasurementReceipt` |
| `crates/q/*.py` | 2 | 274 | `omega_q::*` | `QubitRegister`, `QuantumGate`, `QuantumCircuit` |
| `crates/ontology_pd/*.py` | 7 | 444 | `omega_quantum_physics::ontology_pd` | `OntologyDensityMatrix`, `BeliefState`, `PerspectiveState` |
| `crates/observable/*.py` | 3 | 195 | `omega_quantum_physics::observable` | `Observable`, `ExpectationValue`, `HermitianOperator` |
| `crates/observer/*.py` | 3 | 753 | `omega_quantum_physics::observer` | `QuantumObserver`, `ObservationFrame`, `ContextualityWitness` |

---

## 4. Invariants & Governed Constraints

1. **Positivity & Unit Trace Invariant**:
   - Every `DensityMatrix` $\rho$ must satisfy:
     $$\rho = \rho^\dagger, \quad \text{eigenvalues}(\rho) \ge 0, \quad \text{Tr}(\rho) = 1.0 \pm 10^{-12}$$
   - Any state construction yielding negative eigenvalues or $\text{Tr}(\rho) \ne 1$ is rejected with `InvalidDensityMatrixError`.
2. **POVM Completeness Invariant**:
   - A POVM set $\{E_m\}$ must satisfy:
     $$\sum_{m=1}^k E_m = I, \quad E_m = E_m^\dagger \ge 0 \quad \forall m$$
3. **Uhlmann Fidelity Bounds**:
   - For all density operators $\rho, \sigma$, fidelity must lie strictly in the range $0.0 \le F(\rho, \sigma) \le 1.0$, with $F(\rho, \rho) = 1.0$.
4. **Majorana Anti-Commutation Invariant**:
   - Majorana operators must satisfy $\{\gamma_i, \gamma_j\} = 2\delta_{ij} I$.

---

## 5. Migration Stages & Deliverables

```mermaid
gantt
    title EPIC-OE-WOLAND-RUST-005 Staged Execution
    dateFormat  YYYY-MM-DD
    section Stage M0: Density Matrix & Entropy
    Port DensityMatrix, Unit Trace & Eigenvalues   :m0_1, 2026-09-04, 3d
    von Neumann Entropy & Uhlmann Fidelity Kernel   :m0_2, 2026-09-07, 3d
    section Stage M1: POVM & Measurement
    Port POVM Completeness & Collapse Engine        :m1_1, 2026-09-10, 4d
    Deterministic Born-Rule Sampling Harness        :m1_2, 2026-09-14, 3d
    section Stage M2: Majorana & MUB
    Port Majorana Braiding in omega_majorana       :m2_1, 2026-09-17, 4d
    Port MUB Catalog in omega_mub                  :m2_2, 2026-09-21, 3d
    section Stage M3: Parity & Multi-Tier Harness
    Quantum Information Parity Benchmarking        :m3_1, 2026-09-24, 3d
    Execute Tier 1-3 Tests (>=91% Coverage)        :m3_2, 2026-09-27, 4d
```

### Stage M0: Density Matrix & Information Metrics

- Port `omega_quantum_physics` with `DensityMatrix` and pure-Rust hermitian eigensolver.
- Implement $S(\rho)$ and Uhlmann fidelity with matrix square root via diagonalization.

### Stage M1: POVM Measurements & State Collapse

- Port `omega_measurement` with POVM completeness verification.
- Implement Born rule collapse with deterministic pseudorandom sampling.

### Stage M2: Majorana Braiding & MUB Catalogs

- Port `omega_majorana` Clifford algebra representations and non-abelian braid matrices.
- Port `omega_mub` implementing prime and prime-power dimension MUB sets.

### Stage M3: Multi-Tier Verification & Parity Testing

- Execute property tests with `proptest` verifying density matrix invariants across $10^5$ random states.
- Dual-run Python vs Rust quantum solvers on 1,000 multi-agent deliberation traces.

---

## 6. Multi-Tier Verification Plan & Coverage Matrix ($\ge 91\%$)

| Test Tier | Scope & Harness | Test Execution Directive (Mandatory `-j 1` & Small Batch) | Target Coverage |
| :--- | :--- | :--- | :--- |
| **Tier 1: Unit** | `proptest` on density matrix axioms: positivity, unit trace, entropy non-negativity $S(\rho) \ge 0$, and fidelity bounds $F \in [0, 1]$; Majorana Clifford algebra tests $\{\gamma_i, \gamma_j\} = 2\delta_{ij}$; Soviet Inspector hard-veto checks on zero silent skips. | `cargo test -p omega_quantum_physics -p omega_majorana --lib -- -j 1` | $\ge 95\%$ |
| **Tier 2: Integration** | Cross-crate integration between `omega_quantum_physics`, `omega_measurement`, and `omega_mub`; dual-run verification against Python SciPy quantum module on 2,000 states. | `cargo test -p omega_quantum_physics --test quantum_integration -- -j 1` | $\ge 91\%$ |
| **Tier 3: End-to-End** | Full bout quantum deliberation replay; verification of deterministic measurement collapse receipts and belief entropy trajectories. | `cargo test -p omega_engines --test e2e_quantum_deliberation_replay -- -j 1` | $\ge 91\%$ |

---

## 7. Claim Hygiene & Formal Bounds

### What this epic supports

1. Supports exact, stable calculation of density matrix spectra, von Neumann entropy, and Uhlmann fidelity in finite dimensions.
2. Supports verified verification of POVM completeness and positive semi-definiteness.
3. Supports deterministic simulation of non-abelian Majorana braiding operations on topological qubits.

### What this epic does not support

1. Does not provide physical quantum hardware execution or fault-tolerant quantum error correction in physical devices.
2. Does not simulate exponential Hilbert spaces $2^N$ for $N > 30$ on classical hardware.
3. Does not claim continuous field-theoretic quantum gravity solutions.

### Narrowest Defensible Claim

Under the declared finite-dimensional Hilbert space models, `omega_quantum_physics` and `omega_majorana` execute density matrix algebra and POVM collapse satisfying positive semi-definiteness and unit trace invariants.

### Next Test Needed

Execution of $10^5$ random Uhlmann fidelity calculations comparing pure-Rust Jacobi eigensolver output against double-precision NumPy `scipy.linalg.sqrtm` reference results to verify maximal relative error $< 10^{-10}$.
