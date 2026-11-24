# External Lean 4 and Rust Sources for Omega Codex

- **AuthorityEffect:** None.
- **Status:** Living research radar and blueprint catalog (add new repositories, papers, and crate evaluations as they appear).
- **Last verified:** `2026-11-24` (live GitHub API metadata, SPDX licenses, directory layouts, and direct browser inspection of `https://pequalnp.com/`).
- **Purpose:** Track permissive-license external Lean 4 and Rust codebases as **inspiration, proof blueprints, and candidate quarantined external-host bridges** across Omega Codex's `P = NP` (`OWE-51`) program and wider DAG domains—without diluting Omega Codex's zero-Mathlib core (`S0_lean_core_host`, Lean `4.33.0`, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) or misattributing external work.

---

## 1. Intake Policy: Inspiration, Licensing, and Core Isolation

Every external repository listed here enters Omega Codex through one of two strictly separated tracks, always preserving upstream copyright notices, license terms, and provenance:

1. **Track A — Blueprint-to-Core Reconstruction (`S0_lean_core_host`, Lean `4.33.0`, zero Mathlib, `[propext, Quot.sound]`):**
   - Inspect an external Lean 4 theorem or Rust algorithm to understand its structural decomposition, edge cases, and helper lemmas.
   - Reconstruct the finite or constructive core independently in zero-Mathlib Lean `4.33.0` (avoiding `Classical.choice` and `noncomputable` wrappers where constructive elimination suffices) or pure deterministic Rust.
   - Record explicit attribution and scope differences between the external Mathlib statement and the Omega Codex core reconstruction (see `experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean` as the reference pattern).
2. **Track B — Quarantined External-Host Bridge (`lean4/ExternalHosts/` pattern):**
   - For genuinely Mathlib-heavy or real/complex-analytic obligations (`OWE-59` real Shannon entropy, `OWE-61` complex $U(d)$ trace-distance supremum, continuous `QFT`/`BQP`, asymptotic `IP`/`PCP`/`BPP`), pin the external dependency in an isolated Lake workspace under `lean4/ExternalHosts/` with explicit `SUPPLIED_HOST_TERMS` and axiom accounting, keeping `S0_lean_core_host` untouched.
3. **License Fence:**
   - **Green (direct reuse / reference / bridge with attribution):** `Apache-2.0`, `MIT`, `MIT OR Apache-2.0`, `BSD-3-Clause`.
   - **Amber (read-only inspiration / explicit review before linking):** `LGPL-3.0` (e.g., `mhogrefe/malachite`).
   - **Red (do not copy code; ideas/literature reference only unless license is clarified):** `NOASSERTION` / source-available commercial (e.g., `symbolica-dev/symbolica`) or `NONE` / unlicensed (e.g., `ToposInstitute/lean-poly`, `sinhp/Poly`).

---

## 2. External Lean 4 Repositories

### 2.1 Computation, Complexity, `P = NP`, and Barriers

| Repository | License | Toolchain / Deps (Verified `2026-11-24`) | Observed Modules & Concrete Artifacts | Value for Omega Codex (`P = NP` & DAG) | Recommended Track |
|---|---|---|---|---|---|
| [`brilliant-hq/pequalnp-proofs`](https://github.com/brilliant-hq/pequalnp-proofs) · Dashboard: [pequalnp.com](https://pequalnp.com) | `Apache-2.0` | Lean `4.36.0` + Mathlib `fc4f59e577` (blueprint commit `2b6fa22c8415`) | `PEqualNP/Defs/` (`Classes`, `Oracle`, `AffinePlane`, `HeptadCover`, `Expanders`, `Peelable`, `ProofComplexity{,Bit,Chain,General,Lift,Lin,LinK,Moment,PC,ResK,Restrict}`, `Search{CP,RUP,SoS}`, `Gct`, `SyntacticMultilinear`, `ReadK`, `Pebble`); `Library` (`120` files: Cook–Levin `L-lib-031`, 3-SAT `L-lib-032`, Ladner `L-lib-019`, Algebrization query evasion `L-lib-063`–`077`, Natural Proofs `L-lib-035`/`074`/`086`/`087`); `ProofComplexity` (`73`); `Gct` (`102`); `MetaComplexity` (`120`); `CircuitLowerBounds` (`29`). Author-recorded live dashboard snapshot on `2026-11-24T07:15Z`: `1,477/2,676` checked lemmas, `10` refuted counterexamples, `P vs NP` still open. | **High for `OWE-51` & `29_computation/`:** Barrier blueprints (Algebrization, Natural Proofs, Ladner), `Res(+)`/`PC`/`SoS` proof complexity complementing `CountDeriv` (`DER-44988`), and `AffinePlane`/`HeptadCover`/`Peelable` adjacent to `witnessed_difference_erasure/` (`DER-44977`–`44989`). Note: `Defs/Oracle.lean` uses `open Classical in noncomputable`, whereas Omega Codex's `OracleTapeBGS` (`DER-44987`) is choice-free. **First blueprint already reconstructed in core Lean `4.33.0`:** `AlgebrizationQueryEvasion.lean` (from `L-lib-063` at `2b6fa22c8415`). | **Track A** (finite combinatorics, Algebrization, Natural Proofs, `Peelable`, `ProofComplexity`); **Track B** (Mathlib GCT / asymptotic barriers) |
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier) *(supersedes `complexitylib`)* | `Apache-2.0` | Lean `4.36.0-rc2` + CSLib + Mathlib | `CslibFrontier/Computability/{Automata, BlumComplexity, BranchingProgram, BusyBeaver, Catalytic, CellProbe, Circuit, Communication, Complexity, DecisionTree, Distributed, GenericRAM, Interactive, Kolmogorov, Languages, LocallyDecodable, LogSpaceDerandomization, MCSP, Machines, PCP, Pebbling, PolyTime, PostCorrespondence, Probabilistic, PropertyTesting, QueryComplexity, RAM, Reduction, Streaming, TreeEval, USTCON, WordRAM}`; `Crypto/{Game, Primitives, Protocols}` (`Interactive` includes `Sumcheck`, `GKR`, `AuxZK`, `ThreeMove`, `ToIP`; `Distributed` includes `Paxos`, `Byzantine`, `AsyncByzantine`, `ChandyLamport`, `VectorClock`, `FailureDetectors`). | **Highest overall coverage of Omega Codex's 8-domain audit gaps (`from_u0_to_computation/paper.md` §6):** directly addresses Domain 2 (`Automata`/`Languages`), Domain 3 (`PSPACE`, `NL`, `PH`, `PCP`, `Savitch`), Domain 5 (`Kolmogorov`), and **Domain 8** (`Interactive`/`Sumcheck`/`ZKP`, `Probabilistic`/`BPP`, `Distributed` consensus & vector clocks—currently `MISSING` in Omega Codex). | **Track A** (finite Sumcheck, 3-move ZKP, 1-step consensus / vector-clock primitives); **Track B** (full `PCP`, `IP`, `BPP`, `PSPACE`) |
| [`leanprover/cslib`](https://github.com/leanprover/cslib) | `Apache-2.0` | Lean 4 + Mathlib (`847`★, active `2026-11-24`) | `Cslib/Computability/{Automata, Circuit, Distributed, Encoding, Languages, Machines, QueryComplexity, URM}`; `Algorithms`, `Crypto`, `Foundations`, `Logics`, `Probability`. | Upstream canonical Computer Science Library for Lean 4; cleaner, more stable interfaces than `cslib-frontier` once modules graduate. Useful for aligning definitions of automata, circuits, and encoding bridges. | **Track A / Track B** (long-term upstream reference) |
| [`anthropics/formal-math`](https://github.com/anthropics/formal-math) | `Apache-2.0` | Lean `4.33.0-rc2` / `4.33.1` + Mathlib (`773`★) | Self-contained Palomar-format Lake projects: `eth/` (deterministic TM `#k-SAT`), `vp-vnp/` (algebraic circuits), `3sum-apsp/` (word RAM fine-grained complexity, Alman–Vassilevska Williams `arXiv:2610.06783`), `zeta23/`. | **Toolchain-adjacent (`v4.33.1` vs. Omega Codex `v4.33.0`)** and demonstrates the **Palomar verification envelope** (`Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml`). Per `from_u0_to_computation/paper.md` §7.3, `eth/` and `vp-vnp/` mathematical claims remain `REPORTED / UNCHECKED` pending external peer review and local specification audit against `StandardTapeClasses` (`DER-16233`). | **Audit reference** (Palomar envelope + specification audit only until externally certified) |

### 2.2 Quantum Information, Quantum Circuits, and Physics

| Repository | License | Toolchain / Deps (Verified `2026-11-24`) | Observed Modules & Concrete Artifacts | Value for Omega Codex (Quantum, Physics & Wider DAG) | Recommended Track |
|---|---|---|---|---|---|
| [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib) *(absorbs `HEPLean/PhysLean` and [`Timeroot/Lean-QuantumInfo`](https://github.com/Timeroot/Lean-QuantumInfo), `MIT`)* | `Apache-2.0` | Lean `4.36.0` + Mathlib (`881`★, active `2026-11-24`) | `QuantumInfo/{Capacity, Channels, ClassicalInfo, Entropy, Measurements, Operators, ResourceTheory, States}`; `Physlib/{ClassicalFieldTheory, CondensedMatter, Cosmology, Electromagnetism, FluidDynamics, LatticeQFT, Particles, QFT, QuantumMechanics, Relativity, SpaceAndTime, StatisticalMechanics, StringTheory, Thermodynamics}`. | **Primary external physics & QI hub:** directly relevant to `OWE-59` (real Shannon / von Neumann entropy), `OWE-61` (`QcEntropySink`, channels, trace distance), `IMG-09` (thermodynamics / Landauer), plus Omega Codex's `10_finite_qm_core/`, LGGR / `LatticeQFT`, `SpaceAndTime`, and `Relativity` derivations. | **Track B** (`ExternalHosts` bridge for real/complex analysis & channels); **Track A** (finite channel/state combinatorics) |
| [`google-deepmind/formal-quantum-computation`](https://github.com/google-deepmind/formal-quantum-computation) | `Apache-2.0` | Lean `4.35.0` + Mathlib (`53`★, commit `489edc7039aa`, `2026-11-17`) | `QuantumComputation/{Algorithms/{Grover, Hadamard, QFT}, Circuits, Primitives, QuantumHoareLogic, Registers}`; `QuantumComputationSpecs`. | **Direct match for Domain 6 gaps (`from_u0_to_computation/paper.md` §6):** `QFT` (`Algorithms/QFT/{States,Operators,QFT,Verification}.lean`), general $n$-qubit `Grover`, uniform `Circuits`/`Registers` (`OWE-60`, `TFQ-2616`, `TFQ-2617`), and Quantum Hoare Logic for verified quantum programs. **Finite algebraic QFT slice already reconstructed in core Lean `4.33.0`:** `CyclotomicQFT.lean` (from `Algorithms/QFT/` at `489edc7039aa`). | **Track A** (dyadic/cyclotomic finite `QFT` blueprint); **Track B** (continuous `BQP` / QHL bridge) |
| [`inQWIRE/LeanQuantum`](https://github.com/inQWIRE/LeanQuantum) | `MIT` | Lean 4 + Mathlib (`28`★, pushed `2026-07-14`) | `Quantumlib` (standard gate set, multi-qubit Pauli operators with phase tracking, stabilizer codes, proof tactics). | Directly adjacent to Omega Codex's `BookedPhase` (`DER-9800`–`9818`) and `CheapPhases` (`DER-9820`–`9824`) Pauli/Clifford/stabilizer formalizations. | **Track A** (stabilizer & Pauli-phase blueprint) |

### 2.3 Pure Mathematics, Category Theory, Entropy, Conjectures, and Automation

| Repository | License | Toolchain / Deps (Verified `2026-11-24`) | Observed Modules & Concrete Artifacts | Value for Omega Codex (DAG Spine, Entropy, Operads, Proof Automation) | Recommended Track |
|---|---|---|---|---|---|
| [`teorth/pfr`](https://github.com/teorth/pfr) | `Apache-2.0` | Lean 4 + Mathlib (`246`★, active `2026-11-23`) | Polynomial Freiman–Ruzsa (Marton's conjecture) over $\mathbb{F}_2^n$ with extensive finite Shannon entropy inequalities and submodularity/Ruzsa distance machinery. | Directly inspires finite $\mathbb{F}_2^n$ entropy/submodularity lemmas (`SourceCoding` `DER-501`–`502`, `OWE-59`, `OWE-4849` rational entropy enclosure) and $\mathbb{F}_2$-linear structure (`DER-193`, `DER-44983`). | **Track A / Track B** (finite entropy & $\mathbb{F}_2^n$ blueprints) |
| [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) | `Apache-2.0` | Lean 4 + Mathlib (`1,396`★, active `2026-11-23`) | Curated catalog of formalized open mathematical conjectures using standardized Palomar-compatible statement schemas. | Pattern reference for cleanly separating `OPEN` obligation statements (`OWE-*`) from proof attempts and auditing statement fidelity. | **Pattern reference** |
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) | `Apache-2.0` | Lean 4 (`4,622`★, active `2026-11-24`) | Canonical Mathlib library (algebra, graph theory, homological algebra, category theory, computability, analysis). | Reference implementation for quarantined `ExternalHosts` bridges and mathematical API conventions; **never imported into `S0_lean_core_host`**. | **Track B only** |
| [`leanprover-community/aesop`](https://github.com/leanprover-community/aesop) & [`leanprover-community/duper`](https://github.com/leanprover-community/duper) *(plus built-in Lean 4 `grind`)* | `Apache-2.0` | Lean 4 (`420`★ / `121`★, active Nov 2026) | White-box proof search (`aesop`), higher-order superposition prover (`duper`), and native Lean 4 `grind` congruence/e-matching tactic. | Proof-engineering acceleration for repetitive finite case-splits and equational reasoning; core `grind` already exists in Omega Codex's pinned Lean `v4.33.0` (`Lean/Elab/Tactic/Grind.lean`) without Mathlib, so basic evaluation does not require waiting for `v4.36`. | **Tooling evaluation** |
| [`mo271/FormalBook`](https://github.com/mo271/FormalBook), [`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), [`fpvandoorn/carleson`](https://github.com/fpvandoorn/carleson), [`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT) | `Apache-2.0` | Lean 4 + Mathlib (active Nov 2026) | Large-scale community blueprint formalizations (combinatorics/number theory, analytic number theory, harmonic analysis, modularity/algebraic geometry). | Blueprint-management methodology (dependency graphs, modular lemma decomposition, LeanBlueprint workflow) and classical combinatorial/analytic reference lemmas. | **Methodology / reference** |
| [`sinhp/Poly`](https://github.com/sinhp/Poly) & [`ToposInstitute/lean-poly`](https://github.com/ToposInstitute/lean-poly) | **`NONE` (No license file — Red)** | Lean 4 + Mathlib | Polynomial functors (`Poly`), lenses, and categorical wiring diagrams. | Conceptually adjacent to Omega Codex's operad/presentation-transport and `UCode`/`WCodeSuccession` (`DER-14200`–`14201`) layers; **ideas/reading only—do not copy code** unless an explicit open-source license is added upstream. | **Read-only inspiration (Red license)** |

---

## 3. External Rust Crates & Proof-Checking Engines

Omega Codex uses pure Rust (`code/rust/`) for exact rational certifiers, DAG/terms verification, rewriting/solver checks, and finite witness generation. The crates below are curated for **exact arithmetic, certificate checking, equality saturation, simplicial homology, LP/SAT solving, and quantum simulation**.

### 3.1 Rewriting, Equality Saturation, SAT/SMT & Formally Checked Certifiers

| Repository / Crate | License | Verified Status (`2026-11-24`) | Capabilities | Value for Omega Codex (`code/rust/` & DAG) |
|---|---|---|---|---|
| [`egraphs-good/egglog`](https://github.com/egraphs-good/egglog) & [`egraphs-good/egg`](https://github.com/egraphs-good/egg) | `MIT` | `894`★ (`2026-11-24`) / `1,870`★ | Equality saturation + Datalog (`egglog`) and e-graph rewrite engine (`egg`). | **High inspiration for rewriting & normal forms:** directly illuminates multiway causal invariance (`MultiwayCausalInvariance.lean`, `DER-89`), constraint closure, normal-form chase confluence, and automated witness-patch discovery (`witnessed_difference_erasure/`). |
| [`pulseengine/ordeal`](https://github.com/pulseengine/ordeal) | `Apache-2.0` | Active `2026-11-22` | Pure-Rust certificate-checked QF_BV SMT solver: untrusted SAT/SMT search + dependency-free **LRAT proof checker** (CompCert / Lean-checked verification pattern). | **Exact architectural twin of Omega Codex's receipt discipline:** untrusted solver generates a compact checkable proof certificate, sovereign minimal certifier verifies it fail-closed. Relevant to `ReachCertificate`, `witnessed_difference_erasure` UNSAT certs, and `OWE-11000`. |
| [`chrjabs/rustsat`](https://github.com/chrjabs/rustsat) | `MIT` | `75`★ (`2026-11-21`) | Modular Rust SAT traits, CNF/cardinality/pseudo-Boolean encodings, and solver adapters. | Clean encoding/solver-harness patterns for testing finite NAE-3-SAT, `AG(2,3)`, linear-hypergraph gadgets, and $\Phi_1$ SAT reductions without hand-rolling CNF encoders. |
| [`c-cube/batsat`](https://github.com/c-cube/batsat) | `MIT` *(verified in `src/batsat/Cargo.toml` and `LICENSE`; GitHub API SPDX shows `NOASSERTION`)* | `32`★ (`2026-05-05`) | Pure-Rust MiniSat-style CDCL solver with DRAT proof emission. | Permissive MIT pure-Rust reference for incremental SAT solving and DRAT proof generation. |

### 3.2 Exact Arithmetic, Sparse Linear Algebra, LP, and Graph Engines

| Repository / Crate | License | Verified Status (`2026-11-24`) | Capabilities | Value for Omega Codex (`code/rust/` & DAG) |
|---|---|---|---|---|
| [`cmpute/dashu`](https://github.com/cmpute/dashu) & [`rust-num/num-rational`](https://github.com/rust-num/num-rational) | `Apache-2.0` (dual `MIT`) | `147`★ (`2026-10-18`) / `154`★ | Pure-Rust arbitrary-precision integers and exact rationals (zero C/GMP FFI). | Direct foundation for exact rational arithmetic, Gaussian elimination / Farkas certificates (`OWE-4748`), exact $\Phi_1$ rational LP verification (`DER-12910`), and rational entropy bounds (`OWE-4849`). |
| [`mhogrefe/malachite`](https://github.com/mhogrefe/malachite) | **`LGPL-3.0` (Amber)** | `589`★ (`2026-11-24`) | Very fast pure-Rust bignum/rational algorithms. | Study algorithms or evaluate LGPL-3.0 linking requirements before depending directly; prefer `dashu`/`num-rational` for strict MIT/Apache-2.0 crates. |
| [`rust-or/good_lp`](https://github.com/rust-or/good_lp) | `MIT` | `469`★ (`2026-11-02`) | Ergonomic LP/MILP modeling frontend across solver backends (default features enable `coin_cbc`, which requires native C++ CBC; pure-Rust operation requires `--no-default-features --features microlp`). | Rapid prototyping of primal-dual LP formulations (e.g., $\Phi_1$ over $\mathbb{Q}$, LGGR LP certificates `OWE-8111`) before exporting exact rational primal-dual witnesses to Omega Codex's exact certifier. |
| [`petgraph/petgraph`](https://github.com/petgraph/petgraph), [`sparsemat/sprs`](https://github.com/sparsemat/sprs), [`sarah-quinones/faer-rs`](https://github.com/sarah-quinones/faer-rs), [`dimforge/nalgebra`](https://github.com/dimforge/nalgebra) | `Apache-2.0` / `MIT` | `4,062`★ / `657`★ / `2,588`★ / `4,817`★ | Graph algorithms, sparse CSC/CSR matrices, high-performance dense/sparse linear algebra. | DAG traversal, expander spectral diagnostics (`DER-44989`), sparse incidence/cochain operators, and prototyping before exact rational/integer certification. |
| [`symbolica-dev/symbolica`](https://github.com/symbolica-dev/symbolica) | **`NOASSERTION` (Source-available / commercial — Red)** | `1,015`★ (`2026-11-23`) | Computer algebra, exact rational matrices, polynomial reconstruction. | **Do not copy or embed** without commercial/license review; listed only to flag its non-permissive license explicitly. |

### 3.3 Homology, Tensor Networks, Quantum Simulation, and Distributed Consensus

| Repository / Crate | License | Verified Status (`2026-11-24`) | Capabilities | Value for Omega Codex (`code/rust/` & DAG) |
|---|---|---|---|---|
| [`tomchaplin/lophat`](https://github.com/tomchaplin/lophat) | `MIT` | `6`★ (`2026-10-15`) | Lock-free persistent homology on arbitrary filtered chain complexes. | Directly relevant to Omega Codex's simplicial/cochain obstruction layers (`DER-12910`, `DER-16208`, `CountDeriv`, coboundary/homology computations). |
| [`tensor4all/tensor4all-rs`](https://github.com/tensor4all/tensor4all-rs) | `MIT` | `33`★ (`2026-11-24`) | Tensor trains, Quantics Tensor Trains, and Tree Tensor Networks in Rust. | Directly adjacent to `CountDeriv` treewidth/contraction lower bounds (`DER-44988`), finite quantum state contractions, and exact vs. approximate tensor-network studies. |
| [`qevedo/qevedo-simulator`](https://github.com/qevedo/qevedo-simulator) | `MIT` | Active `2026-11-22` | Rust quantum simulator with stabilizer, MPS, and near-Clifford backends. | Reference architecture for testing stabilizer/Clifford + CCZ / T-gate boundary behavior alongside `BookedPhase` (`DER-9800`–`9818`) and `CheapPhases` (`DER-9820`–`9824`). |
| [`circlefin/malachite`](https://github.com/circlefin/malachite) | `Apache-2.0` | `465`★ (`2026-10-19`) | Modular Byzantine Fault Tolerant (BFT) consensus engine in Rust *(distinct from `mhogrefe/malachite` bignums)*. | Concrete engineering reference for **Domain 8** distributed consensus models when designing finite consensus obstruction lemmas in Omega Codex. |

---

## 4. Concrete Blueprint Pipeline (Next 6 Months)

1. **Completed (`2026-11-24`):**
   - Reconstructed **Aaronson–Wigderson (2009) Lemma 4.3 (Query Evasion on the Boolean Cube)**—inspired by `brilliant-hq/pequalnp-proofs` (`PEqualNP.Library.L063` / `Helpers.QueryEvasion` at commit `2b6fa22c8415`, `Apache-2.0`; logged in [`pequalnp_and_external_lean_2026_11_24_receipt.md`](../experiments/computation/from_u0_to_computation/sources/pequalnp_and_external_lean_2026_11_24_receipt.md))—as a fully constructive, zero-Mathlib, zero-`Classical.choice` core Lean `4.33.0` module in [`experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean`](../experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean).
   - Reconstructed the **Finite Cyclotomic Quantum Fourier Transform (`QFT`)**—inspired by `google-deepmind/formal-quantum-computation` (`Algorithms/QFT/{States,Operators,QFT,Verification}.lean` at commit `489edc7039aa`, `Apache-2.0`)—as a zero-Mathlib, choice-free (`[propext, Quot.sound]`) core Lean `4.33.0` module (`64` theorems, `24` zero-axiom) covering arbitrary-$N$ `CyclotomicRing` scaled unitarity & Parseval, arbitrary-$N$ Shor period-comb interference, arbitrary-$n$ product-state factorization, and $n = 1, 2, 3$ gate compilations over `Int`/`Z[i]`/`Z[zeta_8]` in [`experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean`](../experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean).
2. **Next Core Lean `4.33.0` Blueprints (Track A):**
   - **Natural Proofs finite core** (inspired by `pequalnp-proofs` `L-lib-035`/`L-lib-074` + `RRDistinguisher`): finite truth-table largeness + distinguisher advantage bound over integer counts (`0` floats, `0` `Classical.choice`).
   - **Domain 8 entry slice** (inspired by `cslib-frontier` `Interactive/Sumcheck.lean` & `Distributed/VectorClock` or `AsyncByzantine`): finite Sumcheck soundness over `DecField F` (reusing `PolyExpr` from `AlgebrizationQueryEvasion.lean`!) and a 1-step asynchronous consensus obstruction.
   - **General-$n$ QFT synthesis & continued-fraction order-finding post-processing** extending `CyclotomicQFT.lean`.
3. **Candidate Quarantined External-Host Bridges (Track B):**
   - `physlib` `QuantumInfo` for `OWE-59` (real entropy) and `OWE-61` (`QcEntropySink` complex trace-distance supremum).
   - `cslib-frontier` for asymptotic `PCP`, `IP`, and `BPP` comparisons against `StandardTapeClasses` (`DER-16233`).

---

## 5. How to Add New Sources to This Document

When adding a newly discovered Lean 4 or Rust source, record:

1. **Exact canonical repository URL** (and dashboard/preprint link if separate).
2. **Verified SPDX license** (explicitly flagging `LGPL`, `NOASSERTION`, or `NONE` before any code is copied).
3. **Pinned Lean toolchain / Mathlib dependency** (or Rust MSRV / pure-Rust vs. FFI status) and **date verified**.
4. **Observed module list** from direct repository inspection (not secondhand blog summaries).
5. **Exact Omega Codex DAG mapping** (`OWE-*`, `DER-*`, `IMG-*`, or `from_u0_to_computation` domain number) and **Track A vs. Track B** intake classification.

---

## 6. Claim Hygiene Summary

1. **What this catalog supports:** Direct GitHub API inspection on `2026-11-24` (plus live browser inspection of `pequalnp.com`) confirms the listed URLs, SPDX licenses, toolchains, last-push dates, and top-level/sub-directory module trees for each external Lean 4 and Rust repository, and maps them to concrete Omega Codex DAG obligations and `from_u0_to_computation` audit gaps.
2. **What this catalog does not support:** Listing an external repository does not audit its individual theorem bodies, axiom footprints, or definition faithfulness, does not certify any external `ETH` or `VP vs VNP` claim (`REPORTED / UNCHECKED`), and does not resolve `OWE-51` (`P` vs. `NP`).
3. **Narrowest defensible claim:** Permissively licensed external Lean 4 and Rust repositories already expose active formalizations and algorithms across complexity barriers, proof complexity, interactive/distributed computation, quantum circuits/information, exact arithmetic, equality saturation, and persistent homology that can inform Omega Codex via either zero-Mathlib core reconstructions (Track A) or quarantined `ExternalHosts` bridges (Track B).
4. **Next tests needed:** Audit each remaining candidate module line-by-line before porting or bridging, next targeting `pequalnp-proofs` (`L-lib-074` Natural Proofs) and `cslib-frontier` (`Interactive/Sumcheck.lean`), extending `CyclotomicQFT.lean` to general-$n$ recursive circuit synthesis, and benchmarking core `grind` directly on pinned Lean `v4.33.0`.
