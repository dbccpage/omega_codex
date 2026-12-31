# OEOS Host Boundary and Omega Engine Execution Waist (v0.0.2)

<!-- markdownlint-configure-file {"MD033": {"allowed_elements": ["br"]}} -->

> **Document Type:** Host-boundary and whole-system execution-waist specification
> **Status:** Proposed Target Architecture
> **Date:** 2026-08-14
> **Authority Effect:** None (Specification & Diagnostic Reference)
> **Controlling Baseline:** `../final_omega_engine_system_architecture_20260812.md`
> **Scope:** Clean Architecture decoupling of OEOS, the Omega Engine Kernel, governance, and domain applications.

`OEOS` is the canonical name; `OE-OS` is a legacy spelling. OEOS is the outer
host and distribution ring, not the L1-L5 mathematical estate. The August 12
normative architecture controls wherever earlier language conflicts with this
document. The eight-stage artifact waist belongs to the whole Omega Engine
system. Only Layer 1 host services are owned by OEOS.

The accompanying OEOS contracts are deliberately `proposed`, have
`runtime_enforcement: false`, and grant no authority. Descriptions of
licensing, cryptographic integrity, atomicity, cancellation, sandboxing,
telemetry, or replay below are requirements to be implemented and independently
verified for a named platform profile, not claims about the current runtime.

---

## 1. Executive Summary & Core Architectural Problem

### 1.1 The Decoupling Problem

In complex computational systems involving cohomological optimization (e.g., $\Phi_1$ Lyapunov decay, $\Gamma_2$ curvature minimization, gauge invariance, and discrete deformation algebras), mixing host infrastructure with mathematical solvers creates catastrophic failure modes:

1. **Dependency Inversion / Leaky Abstractions:** Solvers directly making I/O or host calls; evaluators performing calculations instead of judging checked facts; engines deciding policy instead of executing atomic state commits.
2. **Loss of Determinism & Replayability:** When application logic or OS side effects pollute the mathematical state space, execution traces cannot be independently verified or replayed.
3. **Domain Monoliths:** Conflating domain-specific applications (e.g., molecular dynamics, genomic variant analysis, PDE solvers, or academic paper repair) with the general-purpose optimization kernel.

### 1.2 The Clean Architecture Stance

To resolve this, the system is strictly partitioned into **three decoupled rings**:

```text
+---------------------------------------------------------------------------------------+
| 1. APPLICATION LAYER (Domain Profiles & Business Logic)                              |
|    - Physics Solvers, Chemistry / Molecular Engines, Genomic & Biology Pipelines      |
|    - OEARS (Academic Research Swarm), Woland (Prompt & System Optimizer)              |
+---------------------------------------------------------------------------------------+
                                           | (Declares requirements & submits states)
                                           v
+---------------------------------------------------------------------------------------+
| 2. OMEGA ENGINE KERNEL (Pure Mathematics, Valuation & Licensed Commit)                |
|    - Passive Carrier Spaces (Cochains, Posets, Graphs)                               |
|    - Pure Stateless Morphisms & Codecs (Lambda, Transform, Reducer, Encoder, Decoder) |
|    - Observable Measurement Kernel & Functional Kernel (Phi_1, Gamma_2, Xi)          |
|    - Evaluator / Policy & Licensing Boundary (ActionLicense Minting)                  |
|    - Engine Committer (Atomic Compare-and-Swap)                                       |
+---------------------------------------------------------------------------------------+
                                           ^
                                           | (Implements ports & supplies infrastructure)
+---------------------------------------------------------------------------------------+
| 3. OMEGA OPERATING SYSTEM (OEOS: Host Infrastructure & Resource Manager)              |
|    - Content-Addressable Storage (CAS), Process Lifecycle & Thread Pools              |
|    - Sandboxing, Quotas, Memory & I/O Adapters, Network / DB Connections             |
|    - Composition Root & Executable Entrypoint (`omega` CLI / Daemon)                  |
+---------------------------------------------------------------------------------------+
```

* **The Rule of Dependency:** Dependencies point strictly **inward**. Domain applications declare domain targets; the Omega Engine Kernel defines pure mathematical types and port contracts; OEOS implements the ports (storage, network, execution sandboxes) and assembles the composition root.
* **The Rule of Isolation:** No layer may assume or execute the responsibilities of another. An Engine never computes $\Phi_1$; an Operator never mints an `ActionLicense`; an Evaluator never performs I/O.
* **The Capability Firewall & Type Barrier:** A host capability permits an enumerated machine operation. It is not, and cannot be converted into, a kernel `ActionLicense`. They must **never share a common base class, interface, or trait** that would allow accidental widening or polymorphic substitution.

---

## 2. Comparative Taxonomy: Classic OS vs. the Omega Engine System

Classic operating systems (Linux, Windows NT) achieve memory safety, privilege separation, and fault tolerance through hardware rings, page tables, capability tokens, and uniform VFS abstractions. The table compares those mechanisms with objects across the whole Omega Engine system. Only host rows belong to OEOS; the mathematical and governance rows remain inward responsibilities.

| Classic OS Primitive (Linux / NT) | Omega Engine analogue | Responsibility & Soundness Invariant | Boundary Isolation Rule (Strictly Forbidden) |
| :--- | :--- | :--- | :--- |
| **Address Space / Memory**<br>(`mm_struct`, Page Tables, `SECTION_OBJECT`) | **Carrier State Space**<br>(`Carrier`, `Cochain`, `PosetFiber`) | Pure data structure representing algebraic state, cochains, or abstract syntax trees. Passive memory payload. | **Passive:** Cannot transform itself, evaluate $\Phi_1$, or execute side effects. |
| **VFS / Inode / Storage**<br>(`struct file`, `inode`, `FILE_OBJECT`) | **CAS & Artifact System**<br>(`FileSystemCas`, `ArtifactRef`, `StoredBlob`) | Content-addressed immutable persistence keyed by SHA-256 digests. | **Immutable:** Cannot alter byte content or forge provenance metadata. |
| **ALU / Instruction Set**<br>(Machine Opcodes, Registers) | **Pure Morphisms**<br>([`lambda.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/lambda.yaml), [`transform.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/transform.yaml), [`reducer.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/reducer.yaml)) | Stateless, deterministic single-step morphisms $S \to T$. Required to be $\Phi$-nonincreasing under external witness. | **Zero Authority:** Cannot compute $\Phi_1$, search, loop, or mutate state. |
| **Marshalling / Codecs**<br>(Syscall ABI, IRP Formatter) | **Representation Boundaries**<br>([`encoder.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/encoder.yaml), [`decoder.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/decoder.yaml)) | Embeds into or reconstructs from constrained representation spaces (latents, basis projections). | **Bounded:** Cannot fabricate missing invariants or claim unverified losslessness. |
| **Sensors & Probes**<br>(`ftrace`, `perf`, `eBPF`, `ETW`) | **Observable Kernel**<br>(`Observable`, `MeasurementKernel`) | Extracts primitive algebraic measurements ($d^0$ discrepancies, edge norms, violation tallies). | **No Valuation:** Does NOT aggregate into scalar loss ($\Phi_1$) or make policy decisions. |
| **System Valuation / Accounting**<br>(CFS `vruntime`, OOM Scorer) | **Functional Kernel**<br>($\Phi_1, \Gamma_2, \Xi, R_{cl}$) | Evaluates canonical objective functionals: Lyapunov obstruction $\Phi_1 = \|d^0 \omega - \delta\|_1$, curvature $\Gamma_2$, tie-breaker $\Xi$. | **Valuation Only:** Does NOT select operators, rank candidates, or grant execution licenses. |
| **Security Reference Monitor**<br>(LSM, `struct cred`, SRM, DACL) | **Evaluator & Policy**<br>(`Evaluator`, `Policy`) | Verifies monotonicity ($\Phi_{\text{post}} \le \Phi_{\text{pre}}$) and admissibility predicates against threshold regimes. | **No Execution:** Cannot execute transitions or mutate carriers directly. |
| **Capability / Handle Token**<br>(POSIX Capabilities, `HANDLE`) | **Host capability and ActionLicense firewall** | A host capability is integrity-bound under a declared key-custody profile and permits a machine operation. A kernel `ActionLicense` is separately issued by the licensing boundary for one transition. | **No Conversion:** Neither type parses as, widens into, or certifies the other. |
| **Thread Scheduling & DAG**<br>(`task_struct`, cgroups) | **Pipeline Routing**<br>([`pipeline.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/pipeline.contract.yaml)) | Pure topological routing category defining dataflow paths across boundary stages. | **Routing Only:** Does not execute solvers or evaluate observables. |
| **CPU Dispatcher / State Committer**<br>(Context Switcher, Hardware Core) | **Engine Committer**<br>([`engine.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/engine.contract.yaml)) | Atomically transitions state from pre-carrier $S_t$ to post-carrier $S_{t+1}$ if and only if presented with a valid `ActionLicense`. | **Committer Only:** Never derives post-state, searches candidates, or evaluates policy. |
| **Audit Logger**<br>(`auditd`, kernel ring buffer) | **Trace System**<br>([`trace_writer.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/trace_writer.contract.yaml), `TraceArtifact`) | Append-only dual-trace record binding state digests, license hashes, and transition receipts. | **Passive:** Never alters execution flow or creates authority. |
| **Syscall Trap / Verifier**<br>(Kernel Trap Gate, Ring 3 $\to$ 0) | **Certificate Kernel**<br>([`certificate_kernel.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/certificate_kernel.contract.yaml), `ReplayVerifier`) | Verifies attached witnesses, proof certificates, and replay determinants before crossing boundaries. | **Fail-Closed:** Blocks uncertified or counterfeit state transitions. |

![Omega Engine system objects vs traditional OS](../_images/oeos_base_objects.jpg)

---

## 3. The Seven Layers of the Omega Engine Execution Waist

The whole Omega Engine execution waist is described through seven isolated
layers. Layer 1 is the OEOS host surface. Layers 2 through 7 are inward kernel,
application, evidence, and governance responsibilities; OEOS may compose their
ports but does not own their meanings or outputs.

![The seven layers of the Omega Engine execution waist](../_images/oeos_seven_layers.jpg)

### 3.1 Layer 1: Host Infrastructure & Core OS Services
<!-- Verification status: not yet independently verified for profile P across host services -->

Layer 1 encapsulates all physical host interaction, persistence, and execution environments:

![Layer 1: Host Infrastructure & Core OS Services](../_images/oeos_layer1_infra.jpg)

* **CAS Storage Engine:** Proposed write-once storage indexed by raw SHA-256 within one declared CAS root, with byte-level read verification. No global deduplication or deletion guarantee is claimed. *(Verification status: not yet independently verified for profile P).* Governed by [`cas_store.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/cas_store.contract.yaml).
* **Process Manager & Supervisor:** Proposed bounded subprocess execution with declared cancellation and hard-kill deadlines, platform-specific termination, wall-clock ceilings, and exit-code capture. *(Verification status: not yet independently verified for profile P).* Governed by [`process_manager.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/process_manager.contract.yaml).
* **Worker Host & Concurrency Pool:** Bounded async thread and process pools with work-stealing queues, failure containment, and backpressure control. *(Verification status: not yet independently verified for profile P).* Governed by [`worker_host.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/worker_host.contract.yaml).
* **Execution Sandbox Profiles:** Separate Windows, POSIX, and container requirements for contained workspaces, network policy, and environment scrubbing. Static redirect checks do not establish a general TOCTOU guarantee. *(Verification status: not yet independently verified for profile P).* Governed by [`sandbox.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/sandbox.contract.yaml).
* **Host I/O & Network Adapters:** Non-blocking UTF-8 stream buffers, atomic temporary-to-target filesystem writers, and rate-limited HTTP/gRPC client ports. *(Verification status: not yet independently verified for profile P).* Governed by [`io_adapter.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/io_adapter.contract.yaml), [`filesystem_adapter.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/filesystem_adapter.contract.yaml), and [`network_adapter.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/network_adapter.contract.yaml).
* **Capability Guard:** Integrity-bound host capabilities under a declared key-custody profile, with attenuation-only delegation. These are not kernel `ActionLicense` values and share no common base type. *(Verification status: not yet independently verified for profile P).* Governed by [`capability_guard.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/capability_guard.contract.yaml).

---

### 3.2 Layers 2 & 3: Carrier State Space & Stateless Morphisms Plane

Layers 2 and 3 are inward mathematical and application responsibilities. They separate passive mathematical representations from pure transformation operators:

![Layers 2 & 3: Carrier State Space & Stateless Morphisms Plane](../_images/oeos_layers2_3_math.jpg)

* **Layer 2 (State Space & Carrier Fabric):** Immutable algebraic state containers (discrete cochains, simplicial complexes, poset fibers, canonical AST graphs) are kernel or application objects. OEOS may allocate bounded buffers for their bytes but does not define their mathematics. Governed inwardly by [`carrier.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/carrier.contract.yaml); host allocation requirements are described by [`carrier_memory.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_oeos/carrier_memory.contract.yaml).
  * *Non-Role Rule:* Carriers are passive data structures; they cannot execute code, evaluate loss functionals, or mutate themselves.
* **Layer 3 (Pure Stateless Morphisms & Codecs):** Stateless operator classes ([`lambda.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/lambda.yaml), [`transform.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/transform.yaml), [`reducer.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/reducer.yaml)) and representation codecs ([`encoder.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/encoder.yaml), [`decoder.yaml`](../../../../../omega_engine_governance/contracts/contracts_operators/decoder.yaml)).
  * *Zero Authority Rule:* Operators generate detached candidate states $S'_{t+1}$ only. They possess zero authority and cannot compute $\Phi_1$ or authorize state transitions.

---

### 3.3 Layers 4 & 5: Observable Probes & Cohomological Valuation Core

Layers 4 and 5 are inward mathematical and evidentiary responsibilities. They separate raw differential measurement from objective functional valuation:

![Layers 4 & 5: Observable Probes & Cohomological Valuation Core](../_images/oeos_layers4_5_val.jpg)

* **Layer 4 (Diagnostic Probes & Observable Engine):** Extracts raw mathematical measurements ($d^0$ coboundary discrepancies, edge differentials, topological defect counts) without aggregating loss.
  * *Non-Role Rule:* Observables extract raw facts only. They perform no loss aggregation and apply no thresholding logic.
* **Layer 5 (Cohomological Functional Core):** Evaluates canonical mathematical objective functionals:
  * $\Phi_1 = \|d^0 \omega - \delta\|_1$: Exact $L_1$ Lyapunov gauge obstruction loss.
  * $\Gamma_2$: Second-order Ricci and sectional curvature minimization tensor.
  * $\Xi$: Topological invariant and discrete tie-breaker functional.
  * *Valuation Output:* Emits immutable valuation receipt $V = (\Phi_{\text{pre}}, \Phi_{\text{post}}, \Delta \Phi, \Gamma_2, \Xi)$.
  * *Non-Role Rule:* Functionals compute pure numbers. They never judge admissibility or make policy decisions.

---

### 3.4 Layers 6 & 7: Policy Evaluation, Action Licensing & Engine Commit Plane

Layers 6 and 7 are inward governance and Engine responsibilities. They govern monotonicity judgment, `ActionLicense` issuance, and licensed state commits. OEOS supplies host effects but cannot author any result in these layers:

![Layers 6 & 7: Policy Evaluation, Action Licensing & Engine Commit Plane](../_images/oeos_layers6_7_commit.jpg)

* **Layer 6 (Policy, Evaluator & Licensing Boundary):** Verifies monotonicity ($\Delta \Phi \le 0$) and structural invariants. Emits admissibility verdicts and exclusively mints cryptographic `ActionLicense` tokens ($H(S_t) \parallel H(S_{t+1}) \parallel \text{Witness}$).
  * *Non-Role Rule:* Evaluators and licensing boundaries cannot execute transitions or mutate carrier memory directly.
* **Layer 7 (Engine Committer & Verified Trace):** Atomically transitions state from $S_t \to S_{t+1}$ via Compare-And-Swap if and only if presented with a valid `ActionLicense`. Emits append-only dual traces to [`trace_writer.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_system/trace_writer.contract.yaml) for offline replay verification.
  * *Non-Role Rule:* The Engine never searches candidates, computes $\Phi_1$, or modifies licenses.

---

## 4. The Unidirectional Pipeline Flowchart

The target design requires every accepted execution across the whole system to pass through an independently verified eight-stage execution waist. This waist is not owned by OEOS:

```mermaid
flowchart TD
    subgraph S1_StateSpace["Stage 1: State Space (Carrier)"]
        S_PRE["Pre-State Carrier S_t<br>(Immutable Cochain / Graph / AST)"]
    end

    subgraph S2_Morphism["Stage 2: Candidate Generation (Operator)"]
        OP["Pure Morphism / Codec<br>(Lambda / Transform / Reducer / Decoder)"]
        S_POST_CAND["Detached Post-State Candidate S'_t+1"]
    end

    subgraph S3_Measurement["Stage 3: Pure Extraction (Observable Kernel)"]
        OBS["Observable Probes<br>(Extract d0 discrepancies & raw differentials)"]
        RAW_MEAS["Raw Measurement Vector M"]
    end

    subgraph S4_Valuation["Stage 4: Mathematical Valuation (Functional Kernel)"]
        FK["Cohomological Functional<br>(Phi_1 Lyapunov Loss, Gamma_2 Curvature, Xi)"]
        VAL_REC["Valuation Receipt V = (Phi_pre, Phi_post, Delta_Phi)"]
    end

    subgraph S5_Judgment["Stage 5: Policy Judgment (Evaluator)"]
        EVAL["Admissibility Evaluator<br>(Predicate: Delta_Phi <= 0 and Invariants Preserved)"]
        DEC_ENV["Decision Envelope<br>(Admissible / Inadmissible Verdict)"]
    end

    subgraph S6_Authority["Stage 6: Capability Minting (Licensing Boundary)"]
        LB["Licensing Boundary<br>(Issues Cryptographic ActionLicense)"]
        LIC["ActionLicense<br>Hash(S_t) + Hash(S_t+1) + ProofWitness"]
    end

    subgraph S7_Commit["Stage 7: Atomic Execution (Engine)"]
        ENG["Engine Committer<br>(Atomic Compare-And-Swap)"]
        S_POST["Committed State S_t+1"]
    end

    subgraph S8_Audit["Stage 8: Telemetry & Verification (Trace & Replay)"]
        TR["TraceWriter & Replay Kernel<br>(Append-Only Audit Log + Offline Replay)"]
        REC["Verified Execution Receipt"]
    end

    S_PRE --> OP
    OP --> S_POST_CAND
    S_PRE & S_POST_CAND --> OBS
    OBS --> RAW_MEAS
    RAW_MEAS --> FK
    FK --> VAL_REC
    VAL_REC --> EVAL
    EVAL --> DEC_ENV
    DEC_ENV --> LB
    LB --> LIC
    LIC & S_PRE & S_POST_CAND --> ENG
    ENG --> S_POST
    ENG --> TR
    TR --> REC

    classDef carrier fill:#1e293b,stroke:#3b82f6,color:#f8fafc;
    classDef operator fill:#0f172a,stroke:#06b6d4,color:#f8fafc;
    classDef measurement fill:#172554,stroke:#60a5fa,color:#f8fafc;
    classDef functional fill:#1e1b4b,stroke:#818cf8,color:#f8fafc;
    classDef evaluator fill:#451a03,stroke:#f59e0b,color:#f8fafc;
    classDef license fill:#431407,stroke:#ea580c,color:#f8fafc;
    classDef engine fill:#064e3b,stroke:#10b981,color:#f8fafc;
    classDef trace fill:#3b0764,stroke:#a855f7,color:#f8fafc;

    class S_PRE,S_POST_CAND,S_POST carrier;
    class OP operator;
    class OBS,RAW_MEAS measurement;
    class FK,VAL_REC functional;
    class EVAL,DEC_ENV evaluator;
    class LB,LIC license;
    class ENG engine;
    class TR,REC trace;
```

---

## 5. Deep Isolation Invariants & Anti-Pattern Catalogue

To preserve mathematical truth and prevent architectural drift, the following invariants are normative design requirements. Runtime enforcement remains open:

### Invariant 1: Operators Never Compute Functionals

* **Rule:** An Operator (or Codec) only computes candidate state transformations $S \to T$. It must NEVER compute $\Phi_1$, $\Gamma_2$, or check objective convergence.
* **Failure Mode:** If an operator computes $\Phi_1$, it creates an optimization bias where the operator attempts to "cheat" its own metric by altering internal representations.

### Invariant 2: Functionals Never Make Decisions

* **Rule:** A Functional computes exact scalar/vector valuations from raw measurements. It outputs numbers and mathematical receipts. It must NEVER decide whether a state is "acceptable" or "approved."
* **Failure Mode:** Hardcoding threshold logic ($> 0.05 \to \text{reject}$) inside a functional entangles the mathematical norm with domain-specific tolerance policy.

### Invariant 3: Engines Never Authorize Transitions

* **Rule:** The Engine is a dumb, reliable committer. It accepts an exact pre-state hash, candidate post-state, and an `ActionLicense`. If the license matches the cryptographic hash of the transition, the Engine commits the state. Otherwise, it fails closed.
* **Failure Mode:** If the Engine decides when to step, it bypasses the certificate and licensing verification boundary.

### Invariant 4: Domain Applications Live Outside the Kernel

* **Rule:** Biology, Chemistry, Physics, and Academic Repair (OEARS) modules are **clients** of the Omega Engine Kernel. They instantiate or supply domain-specific cochains, operators, and observable definitions via standard ports.
* **Failure Mode:** Embedding domain equations (e.g., Navier-Stokes, Hamiltonian matrices, SMILES strings) directly into the kernel core prevents general-purpose operadic reusability.

---

## 6. The Surgical Solver-Split & Residual Package Algebra

To eliminate responsibility leakage and enforce Clean Architecture isolation across legacy solver/search crates, every solver surface is surgically decomposed into **three strictly separated residual roles**. No single module or crate may perform more than one role.

```text
+-----------------------------------------------------------------------------------------------+
| ROLE C: ResidualStrategy (Application / Search Plane)                                         |
| - Inspects history of ValuationReceipts and prior cochains.                                   |
| - Selects next ResidualPackageProposer or free-multicategory Term to expand.                  |
| - FORBIDDEN: Computing Phi, ranking by residual mass, minting ActionLicense, committing state.|
+-----------------------------------------------------------------------------------------------+
                                               | (Selects candidate generator)
                                               v
+-----------------------------------------------------------------------------------------------+
| ROLE A: ResidualPackageProposer (Pure Operator Plane - Stage 2)                                |
| - Receives current carrier S_t and observation regime.                                        |
| - Emits atomic ResidualTypedPackage (or free-multicategory Term of packages).                |
| - Executes pure_transform (Carrier -> Carrier) without computing loss.                        |
| - FORBIDDEN: Calling Phi_1, ranking by residual mass, accessing LicensingBoundary or Engine.  |
+-----------------------------------------------------------------------------------------------+
                                               | (Passes candidate + observation_maps)
                                               v
+-----------------------------------------------------------------------------------------------+
| Observable Kernel (Stage 3)                                                                   |
| - Applies package.observation_maps(S_t, S'_t+1) -> Residual1Cochain (PO-000 Projection).      |
+-----------------------------------------------------------------------------------------------+
                                               | (Feeds raw 1-cochain)
                                               v
+-----------------------------------------------------------------------------------------------+
| ROLE B: ObstructionValuator / Functional Kernel (Valuation Plane - Stage 4)                  |
| - Sole owner of pure functionals: phi1, obstruction_mass, quotient_mass, gamma2, xi.         |
| - Computes exact ValuationReceipt V = (Phi_pre, Phi_post, Delta_Phi, Gamma_2, Xi).           |
| - FORBIDDEN: Selecting next package, ranking candidates, mutating carriers, issuing licenses. |
+-----------------------------------------------------------------------------------------------+
                                               | (Yields ValuationReceipt)
                                               v
+-----------------------------------------------------------------------------------------------+
| Evaluator & Licensing Boundary (Stages 5 & 6) -> Engine Committer (Stage 7) -> Trace (Stage 8)|
+-----------------------------------------------------------------------------------------------+
```

### 6.1 The Atomic Data Structure: `ResidualTypedPackage`

Candidate transformations across the waist are packaged as strongly typed, self-contained mathematical records:

```rust
pub struct ResidualTypedPackage {
    pub residual_in: ResidualSort,
    pub pure_transform: Arc<dyn Fn(&Carrier) -> Carrier + Send + Sync>,
    pub observation_maps: Arc<dyn Fn(&Carrier, &Carrier) -> Residual1Cochain + Send + Sync>,
    pub residual_out: ResidualSort,
    pub nonclaim: &'static str, // "does not value obstruction class, does not issue residual-admissible transition token"
}
```

* **`Residual1Cochain`:** The PO-000 projection residual object typed by residual sort and observation regime.
* **`pure_transform`:** Executes exclusively as the Stage-2 Operator morphism. It is strictly $\Phi$-blind and stateless. It does NOT own candidate generation; it executes the morphism declared by the package.
* **`observation_maps`:** Travels with the package and is evaluated exclusively by the Observable Kernel (Stage 3).
* **Free Multicategory Algebra:** The free planar non-symmetric multicategory is generated by these packages. Algebraic substitution of packages builds composite terms *before* the waist; successive licensed transitions interpret those terms.
* **Pipeline Routing as Interpretation Functor:** Pipeline Routing is the interpretation functor from the free multicategory of residual-typed packages into the 8-stage execution sequence.

---

### 6.2 The Three Pure Residual Roles

1. **Role A — ResidualPackageProposer (Stage 2 Operator):**
   * **Input:** Current residual carrier $S_t$ + residual observation regime (or history of `ValuationReceipt`s).
   * **Output:** One or more `ResidualTypedPackage`s, or a free-multicategory Term of packages.
   * **Forbidden:** Any import or call of $\Phi_1$, $\Phi_{\text{ret}}$, `obstruction_mass`, `quotient_mass`, ranking by residual mass, `LicensingBoundary`, or `Engine`.
   * *Action:* Pure candidate generators (braid generators, gauge packages, colimit fragments) migrate here. All ranking-by-$\Phi$ logic inside proposers is deleted.

2. **Role B — ObstructionValuator (Stage 4 Functional Kernel):**
   * **Input:** `Residual1Cochain` (or endomorphism cochain $\varepsilon$) produced by Observable Kernel from a package's `observation_maps`.
   * **Output:** `ValuationReceipt` $= (\Phi_1, \Phi_{\text{ret}}, \Delta \Phi, \Gamma_2, \Xi, \text{exactness status})$.
   * **Sole Owner:** Owns pure functionals (`phi1`, `phi_ret`, `obstruction_mass`, `quotient_mass`, `gamma2`, `xi`).
   * **Forbidden:** Selection of next package, mutation of carriers, issuance of transition tokens.
   * *Action:* All $\Phi_1$, $\Phi_{\text{ret}}$, and obstruction-mass logic living inside legacy solver crates is moved here.

3. **Role C — ResidualStrategy (Application / Search Plane):**
   * **Input:** Sequence of `ValuationReceipt`s + residual cochains observed so far.
   * **Output:** Choice of which `ResidualPackageProposer` to invoke, or which free-multicategory Term to expand next.
   * **Forbidden:** Computing $\Phi$, ranking by internal residual mass, minting `ActionLicense`, committing carriers.
   * *Action:* Legacy MCTS, beam search, and solver coordinators become strategies that only select based on already-computed `ValuationReceipt`s.

---

### 6.3 Bulk Residual Optimization (Solver-of-Solvers under the Split)

* **Gauge Packages as Ordinary Packages:** A `GaugePackage` is an ordinary `ResidualTypedPackage` whose `pure_transform` rewrites residual observation maps or carrier coordinates across the five presentation axes (gauge, degree, carrier, coefficient, observer-norm).
* **Naturality:** Once a `GaugePackage` is licensed and committed, subsequent proposers naturally see the rewritten residual geometry.
* **Solver-of-Solvers:** Realized as a `ResidualStrategy` that requests gauge packages or switches among a family of `ResidualPackageProposer`s. The strategy itself remains $\Phi$-blind; selection occurs exclusively via prior `ValuationReceipt`s.

---

### 6.4 Demotion of Residual Monoid Absorb

The legacy computational Residual monoid is the computational shadow of apex composition. Under the surgical split, it is demoted and permitted only as:

1. **Observable Aggregation:** Aggregation inside the Observable Kernel (before valuation); or
2. **Pure Reducer Morphism:** A pure reducer morphism executed after a licensed commit.

*It is strictly forbidden inside `pure_transform`, `ResidualPackageProposer`, or `ResidualStrategy`.*

---

### 6.5 Fail-Closed Architecture Tests

To prevent architectural backsliding, the following fail-closed architecture tests are enforced:

1. **Proposer Isolation:** No `ResidualPackageProposer` may import or call any Functional, $\Phi_1$, $\Phi_{\text{ret}}$, or ranking metric.
2. **Strategy Isolation:** No `ResidualStrategy` may call Functional or `LicensingBoundary`.
3. **Waist Completeness:** Any path reaching the `Engine` without a prior valid `ActionLicense` fails closed immediately.
4. **Exactness Witness Obligation ($\Phi_1 = 0 \not\Rightarrow \text{ActionLicense}$):** Residual mass zero alone does NOT authorize a transition. An explicit repair differential $\alpha$ ($\omega = d_0 \alpha$) and an exactness witness certificate are required before the Evaluator admits the step.
5. **Retraction Homotopy Obligation ($[\varepsilon] = 0$):** Retraction defect vanishing requires an explicit homotopy witness $h$ such that $\varepsilon = dh + hd$.
6. **Monoid Confinement:** Residual monoid absorb cannot appear inside `pure_transform` or any proposer.
7. **Replay Integrity:** `ReplayVerifier` rejects any transition whose observation maps, repair differentials, or `ValuationReceipt` are missing or forged.
8. **Capability Firewall Type Barrier:** Host Capability types and Kernel `ActionLicense` types MUST NEVER share a common base class, base interface, or trait in code; any conversion, widening, or polymorphic substitution fails at compile time / static analysis.
9. **Non-Role & Boundary Mechanical Linter:** Mechanical import-linting and Clean Architecture tests block any direct I/O, evaluation, or policy execution outside declared role boundaries.

---

### 6.6 Minimal Seven-Step Migration Order

1. **Extract Functional Cores:** Move every pure $\Phi_1$, $\Phi_{\text{ret}}$, and obstruction-mass computation into the Functional Kernel (`omega_functional`). Strip solver crates of internal loss calculators.
2. **Purge $\Phi$-Ranking from Search:** Delete ranking-by-$\Phi$ from solver/search surfaces; convert pure generation to `ResidualPackageProposer`s and search loops to `ResidualStrategy`s.
3. **Introduce `ResidualTypedPackage`:** Define the core `ResidualTypedPackage` type and free multicategory algebra under the Kernel.
4. **Wire 8-Stage Waist:** Configure Pipeline Routing to interpret packages and terms exclusively through the complete 8-stage sequence.
5. **Demote Residual Monoid:** Relegate Residual monoid absorb to Observable aggregation or pure reducer.
6. **Relocate Host Concerns:** Push CAS, process supervisors, and sandboxes out of math crates into OEOS. Authoritative trace semantics remain inward; OEOS may persist exact trace bytes through a port.
7. **Maintain Domain Ownership Hard Line:** Keep residual package algebra distinct from Kernel cochain/$\Phi$ machinery; keep domain profiles (Physics, Chemistry, Biology, OEARS, Woland) completely external.

---

## 7. Domain-Facing Appendix: Core Residual Mathematical Objects

The mathematical foundations governing projection obstruction across the waist are derived from the canonical paper series:

These objects are inward mathematical or domain objects. They are catalogued
here to show consumers of the execution waist; they are not owned or derived by
OEOS.

### 7.1 Primitive Projection Obstruction Set

$$\mathcal{O}_{p,F} = \{(x,x') \mid p(x)=p(x'),\,F(x)\ne F(x')\}$$
Measures fiber-collapse discrepancy where projection $p$ equates states that evaluation functional $F$ distinguishes.

### 7.2 Normal Residual Rates & Projection Residuals

$$n_e = Q_e L_e, \qquad \nu_e = \|n_e\|_1$$
$$\omega = O(n_\Pi) \quad (\text{induced 1-cochain})$$
Normal escaping components $n_e$ on covering edges under projection operator $Q_e$ and local generator $L_e$, producing induced 1-cochain $\omega \in C^1$.

### 7.3 $\Phi_1$ Quotient Lyapunov Functional

$$\Phi_1(\omega) = \inf_\alpha \|\omega - d_0 \alpha\|_1$$
The infimum over all 0-cochains $\alpha$ of the $L_1$ norm of the discrepancy $\omega - d_0 \alpha$. $\Phi_1(\omega) = 0$ if and only if $\omega$ is an exact coboundary with witness $\alpha$.

### 7.4 Retraction Defect & $\Phi_{\text{ret}}$ Functional

$$\varepsilon = 1 - ir \in \operatorname{End}^0(C^\bullet), \qquad [\varepsilon] \in H^0(\operatorname{End})$$
$$\Phi_{\text{ret}}(\varepsilon) = \inf_h \|\varepsilon - (dh + hd)\|$$
Measures deformation defect of normalized retraction pair $(i, r)$ on cochain complex $C^\bullet$, evaluated in the endomorphism complex $\operatorname{End}^\bullet(C^\bullet)$ rather than standard $C^1$.

### 7.5 Short-Time Defect Density Bound

$$D_e(t) \ge \nu_e t - 24 g^2 t^2$$
Short-time dynamic escape bound under 2-local Hamiltonian generators with coupling $g$.

### 7.6 Five-Axis Presentation Changes and HPL

* **Five Presentation Axes:** Gauge, Degree, Carrier, Coefficient, Observer-Norm.
* **Homological Perturbation Lemma (HPL):** Transfers deformations across normalized contractions $(i, r, h)$ with transferred differential:
  $$\delta_D = r(1 - \delta h)^{-1} \delta i$$
  Fails closed (emits loss ledger) when $(1 - \delta h)$ is non-invertible.

---

## 8. Domain-Facing Appendix: Candidate Residual Solver Roles

The following eight roles are a candidate decomposition for domain-facing
projection-obstruction work. The list is neither forced by OEOS nor proved
complete. Each role remains subject to its own mathematical imports, evidence,
and falsifiers:

```text
+----------------------------------------------------------------------------------------------------+
| 1. Primitive Projection Obstruction Proposer (Role A)                                              |
|    - Object: O_{p,F}                                                                               |
|    - pure_transform: Identity on carrier                                                           |
|    - observation_maps: Returns pairs (x, x') where p(x)=p(x') but F(x)!=F(x')                      |
|    - Output: Indicator cochain of O_{p,F} with cardinality / weighted l1 valuation                 |
+----------------------------------------------------------------------------------------------------+
| 2. Normal Residual Rate Proposer (Role A)                                                          |
|    - Object: n_e = Q_e L_e                                                                         |
|    - pure_transform: Local product retraction Pi                                                   |
|    - observation_maps: Extracts normal component on each covering edge                             |
|    - Output: Residual 1-cochain of rates nu_e for short-time defect bounds                         |
+----------------------------------------------------------------------------------------------------+
| 3. Induced Cochain Assembly Proposer (Role A)                                                      |
|    - Object: Observation family {q_e}                                                              |
|    - pure_transform: Identity                                                                      |
|    - observation_maps: O: (n_e) |-> omega in C^1 (sole producer of cochain that Phi_1 values)      |
+----------------------------------------------------------------------------------------------------+
| 4. Phi_1 Quotient Minimizer (Role B - Functional Kernel)                                           |
|    - Object: omega in C^1                                                                          |
|    - Valuation: Computes Phi_1(omega) = inf_alpha ||omega - d_0 alpha||_1                          |
|    - Invariant: Never proposes alpha; values only. Exactness witness is separate licensed payload. |
+----------------------------------------------------------------------------------------------------+
| 5. Retraction Defect Proposer + Phi_ret Valuator (Role A + Role B Pair)                            |
|    - Object: epsilon = 1 - ir in End^0(C^bullet)                                                   |
|    - Proposer (Role A): Emits endomorphism cochain epsilon                                         |
|    - Valuator (Role B): Computes Phi_ret(epsilon) = inf_h ||epsilon - (dh + hd)||                  |
+----------------------------------------------------------------------------------------------------+
| 6. Homological Perturbation Transfer Proposer (Role A)                                            |
|    - Object: Normalized contraction (i, r, h) + perturbation delta                                 |
|    - pure_transform: Applies HPL formula delta_D = r(1 - delta h)^{-1} delta i                     |
|    - observation_maps: Residual of transferred differential; fails closed on non-invertibility     |
+----------------------------------------------------------------------------------------------------+
| 7. Gauge / Presentation-Change Proposer (Role A - Higher Package)                                  |
|    - Object: Five axes (gauge, degree, carrier, coefficient, observer-norm)                         |
|    - pure_transform: Rewrites residual sorts or observation maps across multicategory terms         |
|    - Naturality: Acts as the bulk residual optimizer across subsequent proposers                   |
+----------------------------------------------------------------------------------------------------+
| 8. Short-Time Defect Density Proposer (Role A - Quantum-Host Package)                              |
|    - Object: Finite Hamiltonian + product initial state                                            |
|    - pure_transform: Time-t product evolution                                                      |
|    - observation_maps: Extracts D_e(t) and verifies D_e(t) >= nu_e t - 24 g^2 t^2                  |
+----------------------------------------------------------------------------------------------------+
```

> **Scope Note:** Morse deformations, primal-dual continuum solvers, and
> domain-specific PDE packages are possible extensions. No theorem here shows
> that these eight roles completely close projection obstruction.

---

## 9. Adversarial Multi-Color Assessment (Gap Analysis)

| Perspective | Core Evaluation & Findings | Required Remediation |
| :--- | :--- | :--- |
| **Red Team**<br>(Isolation & Leakage) | Current solver crates combine candidate generation, $\Phi_1$ scoring, and beam selection in single loops. Engine and Pipeline still contain loop logic. $\Phi_1=0$ soft license risk. | Hard surgical split into Proposer, Valuator, and Strategy roles. Enforce explicit repair differential $\alpha$ and exactness witness for licensing. |
| **Green Team**<br>(Residual Math Fit) | Carrier maps cleanly to residual cochains; Observable Kernel maps to PO-000 projection residual; Functional Kernel maps to $\Phi_1 = \|d^0 \omega - \delta\|_1$. | Free multicategory added to Kernel; Retraction defect $\varepsilon$ and $\Phi_{\text{ret}}$ integrated; Residual monoid absorb demoted to reducer. |
| **Blue Team**<br>(Ownership Boundaries) | `omega_engine/crates` currently conflates host infrastructure, mathematical kernels, and domain solvers in monolithic crates. | Move CAS/sandbox/process to OEOS; keep pure residual packages and free multicategory in Kernel; push domain equations to Application profiles. |
| **White Team**<br>(Residual Honesty) | $\Phi_1 = 0$ risks auto-minting licenses; `AuthorityEffect: None` declared in headers but not yet checked by compiler gates. | Enforce that only the Evaluator/Licensing Boundary mints licenses. Attach explicit non-claims to every residual package. |
| **Pink Team**<br>(The Bold Claim) | "Cohomology is the code of the universe" is a research attitude, not a verifiable kernel claim. | Keep grand claims outside `AuthorityEffect: None`. Inside the Kernel, permit only finite, falsifiable residual statements. |

---

## 10. Domain Specialization Matrix (DDD / Clean Architecture)

| Layer | Bounded Context | Typical Artifacts | Interaction with OEOS |
| :--- | :--- | :--- | :--- |
| **Application Layer** | **Physics Domain** | Hamiltonian Cochains, Regge Geometries, Lattice Fields | Defines observable probes; requests optimization runs through OEOS host ports. |
| **Application Layer** | **Chemistry Domain** | Molecular Graphs, SMILES Encodings, Reaction Networks | Uses CAS storage for molecular databases; invokes pure graph transforms. |
| **Application Layer** | **Biology Domain** | Genomic Sequences, Variant Graphs, Protein Structures | Submits sequence cochains to OEOS worker pool. |
| **Application Layer** | **OEARS (Research)** | Research Plans, Lean 4 Proof Modules, LaTeX Papers | Requests bounded compiler and receipt-persistence effects through OEOS ports. |
| **Application Layer** | **Woland (Optimizer)** | Prompt Representations, Search Frontiers, Trajectories | Evaluates prompt optimization manifolds using kernel functionals. |
| **Kernel Core** | **Omega Engine** | Carriers, Packages, Observables, Functionals, Licenses | Pure mathematical logic; zero I/O; 100% deterministic execution. |
| **Host System** | **OEOS** | CAS Store, Process Schedulers, Thread Pools, Sandboxes | Supplies memory, disk, network, sandboxing, and execution composition. |

---

## 11. Whole-System Execution Lifecycle Specification

Only step 2 and host persistence effects in step 7 are OEOS responsibilities.
The remaining steps retain their inward application, mathematical, evidentiary,
governance, or Engine ownership.

```text
[1. Application Profile Setup]
       |  (Configures domain graph & target functional)
       v
[2. OEOS Process & Memory Allocation]
       |  (Initializes passive carrier in memory / CAS)
       v
[3. Residual Strategy & Package Proposer (Role C -> Role A)]
       |  (Free multicategory term proposal & pure_transform execution without Phi calculation)
       v
[4. Observable Extraction -> Obstruction Valuation (Stage 3 -> Role B)]
       |  (Computes exact Delta_Phi, Phi_ret, and curvature Gamma_2 into ValuationReceipt)
       v
[5. Evaluator Verdict -> Licensing Boundary Minting (Stage 5 -> Stage 6)]
       |  (Requires explicit repair differential alpha and exactness witness)
       v
[6. Engine Atomic Commit (Stage 7)]
       |  (CAS pointer swap: St -> St+1 under ActionLicense)
       v
[7. Append-Only Trace Logging & Replay Verification (Stage 8)]
       |  (Persists inwardly authored receipt bytes via OEOS CAS)
       v
[8. Strategy selects next Proposer until Delta_Phi < Epsilon or Budget Exhausted]
```

---

## 12. Conclusion

If implemented and independently verified, the proposed **strict unidirectional dependency**, **three pure residual roles (Proposer, Valuator, Strategy)**, and eight-stage boundary are intended to establish that:

1. Host concerns (I/O, memory allocation, process lifecycles) never leak into mathematical derivations.
2. Mathematical optimization ($\Phi_1$ decay, $\Phi_{\text{ret}}$ minimization) remains completely isolated from candidate generation and domain-specific applications.
3. An accepted state transition must be cryptographically bound, independently verifiable, and deterministically replayable while retaining `AuthorityEffect: None`; this remains a proof and implementation obligation.

---

## 13. Comprehensive Governance Verdict, Reality vs. Target, and Implementation Directives

### 13.1 Governance Concern: Strict Type Barriers & No Shared Bases
A host capability and a kernel `ActionLicense` are distinct, closed types with strictly separated semantics. They must **never share a common base class, interface, or trait** that would permit accidental widening, polymorphism, or dynamic coercion.
* **Host Capability:** Authorizes an enumerated physical machine operation within a bounded resource quota under a declared key-custody profile.
* **Kernel `ActionLicense`:** An inward governance artifact certifying that a typed mathematical state transition has satisfied all monotonicity and exactness witness obligations.
* **Non-Widenability:** No shared root class or common trait can exist between these two hierarchies in code.

---

### 13.2 Host Claims: Requirements vs. Reality (Profile Verification Status)
CAS (write-once SHA-256), process manager with hard-kill deadlines, sandbox profiles (Windows/POSIX/container), atomic temporary-to-target writers, and integrity-bound capabilities under key-custody profiles are all correctly marked as **proposed requirements**, not current runtime reality.

* **Red Team Warning:** Language must never slip into unqualified statements such as "the system does X," which would lead future readers to treat specifications as existing implementations.
* **Blue Team Guidance:** Every host claim carries an explicit verification line: `Verification status: not yet independently verified for profile P`. Platform-specific profile verifications must always be preferred over universal guarantees (especially regarding TOCTOU filesystem races).

---

### 13.3 Diagram vs. Text Priority
The six visual JPG diagrams (`oeos_base_objects.jpg`, `oeos_seven_layers.jpg`, `oeos_layer1_infra.jpg`, `oeos_layers2_3_math.jpg`, `oeos_layers4_5_val.jpg`, `oeos_layers6_7_commit.jpg`) serve exclusively as **orientation aids**.
* **Normative Priority:** The written text is more precise and controls over the diagrams on all matters of ownership, boundaries, and type obligations.
* **Ownership Labelling:** Diagrams are interpreted with explicit ownership partitions: `"OEOS only"`, `"Kernel"`, `"Application"`, and `"Governance"`, preventing visual category errors.

---

### 13.4 Alignment with Residual Algebra Consolidation Work
The ongoing no-shim consolidation of pure residual algebra into [`omega_engine/crates/residual_algebra`](../../../../../omega_engine/crates/residual_algebra) is the architectural direction controlling this specification. Completing that move (and deleting the operations copy plus any nested duals) is a **mandatory prerequisite** for Role A, Role B, and Role C claims to become non-aspirational. Until then, §6 describes an active target that the repository is progressively realizing.

---

### 13.5 Summary Verdict and Recommended Corrections

**Overall Assessment:** Conceptually strong Clean Architecture posture. The three residual roles, the capability firewall, the exactness-witness non-implication, and strict host-vs-kernel ownership provide the necessary defensive boundaries. To harden this specification from paper architecture into binding enforcement, the following directives govern:

#### Highest-Priority Corrections:
1. **Status Reconciliation:** Reconcile `Accepted` architectural decisions with `Proposed` runtime targets under the August 12 four-ownership baseline.
2. **Reality vs. Target Posture:** Explicitly maintain declared verification statuses across all host and solver claims.
3. **Residual Algebra Consolidation:** Finish the `residual_algebra` no-shim consolidation in `omega_engine/crates/` and purge duplicate duals so Role A/B/C language has a single, authoritative home.
4. **Mechanical Architecture Linters:** Convert non-role rules and the `Capability` $\leftrightarrow$ `ActionLicense` firewall into mechanical static-analysis checks and compilation barriers.
5. **Ownership Labeling on Waist Stages:** Label every execution stage and residual object with its exact owner so OEOS cannot accidentally absorb or claim the mathematical waist.
6. **Thin Multicategory Interpretation:** Keep free multicategory term evaluation thin, bounded, and fail-closed.
7. **Open Research Catalogue:** Treat the eight residual solver roles as an open research catalogue, not a closed mathematical basis.

#### Preserved Core Invariants (Preserve Without Dilution):
* **Host capability $\neq$ `ActionLicense`:** No conversion, coercion, or shared base type.
* **$\Phi$-blind `pure_transform`:** Morphisms never evaluate loss or select successors.
* **Exactness witness obligation:** $\Phi_1 = 0$ never auto-mints an `ActionLicense` without explicit differential witness $\alpha$.
* **Residual monoid absorb demotion:** Confined to Observable aggregation or post-commit reducer.
* **Domain applications live outside the Kernel:** Physics, Chemistry, Biology, and Swarm layers remain pure clients.
* **`AuthorityEffect: None`:** No unverified authority is minted by architecture documents or diagnostics alone.
