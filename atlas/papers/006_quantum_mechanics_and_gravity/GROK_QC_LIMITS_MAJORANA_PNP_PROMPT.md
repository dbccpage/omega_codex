# Grok Research Prompt: Obstructions to Microsoft Majorana Hardware, Scalable Quantum Computing, and `P = NP` vs Classical Solvers

**AuthorityEffect:** None. This prompt requests finite, typed mathematical constructions, explicit **Terms**, failure-mode taxonomies, and falsifiable empirical or complexity gates. It does not claim any hypothesis below is established.

**Context & Repository Grounding**

You are analyzing three linked technical questions inside `atlas/papers/006_quantum_mechanics_and_gravity/`:

1. **Majorana / Microsoft Qubit Diagnostics (`005_majorana`):**
   - Prose & claim ledgers: `005_majorana/the_majorana_problem.md`, `005_majorana/microsoft_majorana_problem.md`, `005_majorana/README.md`, `005_majorana/README.md`, `005_majorana/majorana_research_dag.md`
   - Canonical Rust crate: `code/rust/sciences/physics/quantum_physics/majorana/` (`engine_majorana`)
   - Canonical Lean 4 modules: `fm/lean/Sciences/Physics/Quantum/Majorana/` (`Core.lean`, `GinAndKitaev.lean`, `ReadoutControls.lean`, `ReadoutObstructions.lean`, `TorusDistance.lean`, `ExactWitnesses.lean`, `EvaluatorControls.lean`, `TetronHomology.lean`), plus `fm/lean/Math/Tfqm/IsingMajoranaBraiding.lean`
2. **Sign Problem, Finite QM, MUB, & Continuum Bounds (`006_quantum_mechanics_and_gravity/`):**
   - `002_sign_problem_meron/`, `003_sign_problem_hubbard/`, `004_sign_problem_fermions/` (cluster/meron cancellation, SU(2) adjoint real determinant, containerless sign pushforward)
   - `006_mub/` (`derivations_dag.json`, `quantitative-gap/gate1b_char0_replay.py`)
   - `010_theory_of_finite_quantum_mechanics/` (`paper.md` §9.4 containerless frontier, observer regimes `L1`/`L2`)
3. **Program Research DAG:** `atlas/papers/006_quantum_mechanics_and_gravity/qc_limits_and_classical_solvers_dag.json` & `.md`

---

## Ground Rules for Your Response

1. **Terms discipline:** Every theorem, complexity bound, or physical boundary has force only **on terms** (explicit hypotheses `holds_on` shared between the theoretical claim and the experimental or computational record). Never assume implicit hardware, continuum, or oracle containers.
2. **Finite rational core:** Express discrete invariants, cochain residuals, LP dual gaps, and error budgets using exact integers and rationals (`Int`, `Nat`, `Fraction`), never floating-point claims masquerading as proof.
3. **Claim discipline:** Keep distinct:
   - What is **already established** on declared finite carriers;
   - What **additional physical, device, or complexity Terms** are required to establish an impossibility or scalability ceiling;
   - What **explicit countermodels or empirical witnesses** would falsify the ceiling;
   - No hype or unbounded-scope verbs without explicit declared hypotheses and formal scope.

---

## Task Specification: Three Coupled Research Inquiries

### Part 1 — Branch H1: What Is Needed to Show MS Majorana Readout / Tetron Scaling Fails as an Engineering Route?

Review what the repository already shows on finite carriers:

- **M-R1 (Kitaev ring ambiguity, `ReadoutObstructions.lean` & `majorana_fock_algebra.rs`):** For every $L \ge 2$, the on-site ring $(t, \Delta, \mu) = (0, 0, -1)$ and intersite ring $(1/2, 1/2, 0)$ share identical single-particle spectra ($L$ copies of $+1$) and $A_s^2 = -I_{2L}$ at both twists, while carrying opposite Pfaffian boundary-parity products ($\nu = +1$ vs $-1$); gap-closing at $(2t, 2\Delta, 2\mu, s) = (1, 1, -2, 1)$ kills the scaled Pfaffian.
- **M-R2 & M-R3 ($2\times 2$ torus syndrome blindness & radius 0, `TorusDistance.lean`):** On the 8-edge periodic torus, 32 closed records collapse into 8 coboundary classes with 4 distinct loop sectors; face syndromes alone cannot separate trivial from nontrivial loop classes (`DETECTOR_INADEQUATE`), and minimum nontrivial closed weight is $2$ ($\lfloor(d-1)/2\rfloor = 0$).
- **M-R4 & QM_212-C17 (`Core.lean`):** Over $\mathbb{F}_2$, $\ell^1$ and $\ell^2$ weights coincide definitionally (`rfl`), supplying no metric separation gap; unconstrained $\Phi_1$ cochain repair is NP-hard (`QM_212-C15`).
- **Open-system & continuum fences (`ReadoutControls.lean`, `ReadoutObstructions.lean`, `README.md`):** Unconstrained non-Markovian / sub-Ohmic Lindblad crosstalk and quasi-particle poisoning grow defect lower bounds strictly monotonically with braid time and channel count $M(M-1)/2$; QSP $\theta = 0$ response is blind to phase $\varphi$; clamped-nuclei continuum electronic structure is QMA-hard with promise gap $b - a \ge 1$.

**Answer these 4 concrete questions for H1:**

1. Which **additional device-level Terms** (filling `M-R6`: physical device Hamiltonian + bath spectrum, non-local two-loop parity correlator, carrier-to-Fock identification) are strictly needed to bridge our algebraic readout blindness (`M-R1`, `M-R2`) into a hard physical bound on InAs–Al nanowires / tetron interferometry?
2. Derive a tight **correlated quasiparticle poisoning + sub-Ohmic $1/f$ flux noise + gap-disorder** scalability threshold: at what disorder-to-gap ratio $\sigma_V / \Delta_0$, parity-switch rate $\gamma_{\text{qp}} \tau_{\text{braid}}$, and loop-readout SNR does topological protection cease to yield exponential error suppression with wire length $L$?
3. What exact **Anderson / disordered Andreev bound state (ABS) indistinguishability game** makes an experimental protocol unable to certify topological MZMs from trivial ABS without independent non-local bulk-gap + boundary-twist witnesses?
4. Name the exact **falsifying experiment** (positive empirical control) that would defeat H1 and force revision of the negative verdict.

---

### Part 2 — Branch H2: What Would Establish That Fault-Tolerant Quantum Computing Cannot Scale to Cryptographic/Chemical Utility?

Move beyond vendor hardware to the physics of **arbitrary fault-tolerant quantum computers (FTQC)**:

1. Standard threshold theorems (Aharonov–Ben-Or, Kitaev, Knill–Laflamme–Zurek) depend on **independence/locality Terms** (exponential spatial/temporal noise decay, bounded crosstalk correlation length, constant-time classical decoding without thermodynamic bottleneck, stabilized ancilla factory supply). Precisely enumerate which **physical Terms** of the fault-tolerance threshold fail if:
   - correlated non-Markovian bath modes (sub-Ohmic $1/f$ / cosmic-ray bursts) violate independent Pauli channel assumptions (`pauli_noise.rs`, `noise_mc.rs`, `ReadoutControls.lean`);
   - classical decoder latency (`QM_212-C15`, unconstrained $\Phi_1$ cochain decoding) grows faster than logical gate cycle time at code distance $d$ as factory magic-state distillation (`IsingMajoranaBraiding.lean` octahedron puncture mass) compounds overhead;
   - finite phase/amplitude observer resolution (`010_theory_of_finite_quantum_mechanics`, `booked_phase` / `MUB` observer-indexed Terms) bounds distinguishable unitary precision per physical control wire, capping coherent circuit volume $N \cdot D \le C(\text{energy, cooling power, control bandwidth})$.
2. Formulate a **resource-accounting conservation law / scaling inequality** relating physical qubit count $N$, logical code distance $d$, cryogenic cooling capacity $P_{\text{cool}}$, syndrome-decoder throughput $B_{\text{dec}}$, and correlated burst rate $\lambda_{\text{burst}}$ such that exceeding a critical target circuit depth stops net error suppression cleanly.
3. Explicitly specify what **new physical or observer-indexed axiom/law** (beyond standard unitary QM in infinite-dimensional Hilbert space) would be needed to make such a no-scalability obstruction a theorem rather than an engineering difficulty, and state what empirical scaled fault-tolerant benchmark (`d=7 -> d=15 -> d=31` logical error decay) falsifies H2.

---

### Part 3 — Branch H3: `P = NP` vs Classical Solvers for QC-Target Problems Without Quantum Hardware

Split this branch strictly into **H3a (`P = NP`)** and **H3b (Classical Tractability Without `P = NP`)**:

#### H3a (`P = NP` — Direct Complexity Separation Requirements)

1. Identify what any candidate polynomial-time solver for an NP-complete canonical target (e.g., 3-SAT, or unconstrained $\Phi_1$ cochain coset-weight decoding in `lp_dual.rs` / `QM_212-C15`) would have to satisfy to cross the three known **complexity barriers**:
   - **Relativization** (Baker–Gill–Solovay),
   - **Natural Proofs** (Razborov–Rudich),
   - **Algebrization** (Aaronson–Wigderson).
2. In this repository's `lp_dual.rs` + finite cochain duality framework: LP relaxation closes odd-parity cuts on small planar/toric grids when gap $= 0$, while integrality gaps open on general graphs. Specify precisely what algebraic/structural collapse (e.g., total unimodularity / extended formulation / exact polynomial-size SDP hierarchy) is forbidden by known lower bounds unless `P = NP`, and what a **constructive witness protocol** (verifier-checkable poly-time solver + adversarial mutation kill suite) must deliver instead of heuristic scaling benchmarks.

#### H3b (Solving BQP-Motivated Targets Classically Without `P = NP`)

Even if `P != NP` (so generic combinatorial optimization and generic clamped-nuclei ground states remain intractable classically as well as for BQP unless `NP \subseteq BQP`):

1. Map the major problem classes claimed for quantum advantage against classical exact/dequantized obstructions in this repo:
   - **Factoring / Discrete Log (Hidden Subgroup):** Would BQP failure + classical failure here leave RSA safe without implicating `P = NP`? What classical structure would sub-exponential/poly-time lattice or number-field sieves have to improve?
   - **Fermionic / Condensed-Matter Simulation (`002_sign_problem_meron`, `003_sign_problem_hubbard`, `004_sign_problem_fermions`):** Classify which Hamiltonians admit sign-free meron/cluster decompositions or Jordan–Wigner / Pfaffian / tensor-network contraction in classical polynomial time vs which retain the Troyer–Wiese NP-hard sign obstruction for BOTH Monte Carlo and heuristic ansatzes.
   - **Combinatorial & Linear-Algebraic Workloads:** Distinguish QMA-complete local Hamiltonian problems from dequantizable low-rank / bounded-entanglement regimes.
2. Produce a clean **decision matrix** comparing: `(Quantum FTQC succeeds, Quantum fails & P != NP, Quantum fails & P = NP)` across concrete benchmark observables and falsifiers.

---

## Required Output Format

Deliver a structured technical memorandum with:

1. **Exact Hypothesis Register** (`H1`, `H2`, `H3a`, `H3b`) listing `(Required New Terms, Already Mechanized Core in Repo, Minimal Missing Bridge Lemma, Falsifying Experiment/Counterexample)`.
2. **Formal Mathematical Definitions & Exact Rational Inequalities** ready for direct translation into Lean 4 (`Init`-only Core) and Rust (`num-rational`, zero `f64` in core invariants).
3. **Executable Experiment & Falsifier Queue** mapped to node IDs in `qc_limits_and_classical_solvers_dag.json` and `005_majorana/majorana_research_dag.json`.

---

## Task state after 14 December 2026

The sentences in Parts 1–3 are the questions. They are not theorems. In particular, this file does not establish identical spectra as an eigenvalue list, "8 coboundary classes," a joined repair radius, monotone open-system bounds, a cease-point ratio, a threshold theorem, or `P` versus `NP`. The separation of those sentences from the opened proofs is the register [qc_limits_hypothesis_register.md](qc_limits_hypothesis_register.md). This section does not replace that register and does not change node statuses in [qc_limits_and_classical_solvers_dag.json](qc_limits_and_classical_solvers_dag.json).

What was computed, and where:

- Length-2 Pfaffian products \(+1\) and \(-1\), the 8-edge enumeration (32 closed records, 8 coboundary records, 4 loop classes, minimum nontrivial weight 2), the `quarter` / `sixteenth` exposure split, and the two M-R6 refusals are imported from `005_majorana` and recorded again by `007_quantum_computing/code/qc_computation.py`. `QC-H1-03` stays open on the named missing tuple and, separately, on `bridge_lemma`. `QC-H1-GATE` is open because `quarter` is dominated and `sixteenth` is not. No laboratory witness is stored.
- The declared H2 accounts were recomputed: decoder margins \(-8\) and \(0\) on `d2Burst` and `d2Idle` with equal cooling margins; 15 slots and no stop on `d31Idle`; stop on `d7Heavy`; cooling \(-19\) and decoder \(1500\) on `coolShort`. Distance 15 is not an account. `QC-H2-GATE` stays open. The phase-resolution half of `QC-H2-03` was not derived. The octahedron mass was not recomputed.
- The three-bit certificate plant accepts one input and rejects the flip and each conjunct split. The three barrier names return `NOT_DERIVED`. `QC-H3A-02` was not run.
- The unique-mark classical scan for domains 1 through 6 is `EXACT_FINITE_CHECK`. The quantum-query half is `NOT_DERIVED`. The factoring half stays open: `factoring_in_p(None)` returned false and no polynomial record was checked. The one Hadamard image, computed by applying the one gate \(K\), is `EXACT_FINITE_CHECK`. `QC-H3B-01` was not run.
- Three regime cells with absent witnesses are `OPEN`. `mub6_status(3)` is refused. The MUB sub-check is `NOT_DERIVED`. DAG node `QC-ROOT-01` stays `ESTABLISHED_ON_DECLARED_TERMS` and was not re-proved. `QC-SYNTH-01` stays `OPEN`. `QC-ROOT-02` was not run.

The manuscript for these checks is [007_quantum_computing/paper.md](007_quantum_computing/paper.md), with the ledger [007_quantum_computing/paper_claim_ledger.md](007_quantum_computing/paper_claim_ledger.md).

Separately, [005_majorana/paper.md](005_majorana/paper.md) §8 records independent calculations of definitions stated by Erickson Tjoa, *FermionicLean* (Apache-2.0). He is not a coauthor, he did not approve the manuscript, and the proofs were not imported. That section is not a device claim and not a discharge of any open node above.
