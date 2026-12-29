# Program Research DAG: Majorana Engineering Limits, Scalable QC Obstructions, and Classical Solvers / `P = NP`

**AuthorityEffect:** None. This DAG tracks prerequisite structure across declared **Terms**, formal finite-carrier obstructions, open physical/complexity bridge obligations, and explicit falsifier gates under `atlas/papers/006_quantum_mechanics_and_gravity/`. Edges denote prerequisite dependencies (`depends_on`), not logical implication or completed closure.

- **Machine-checked JSON graph:** [qc_limits_and_classical_solvers_dag.json](ANA-302-QM-COMPUTATION/dag/qc_limits_and_classical_solvers_dag.json) (moved to `atlas/ANA-302-QM-COMPUTATION/dag/` in the 2026-12-27 consolidation)
- **Hypothesis register:** consolidated into this file — see [Hypothesis register (consolidated)](#hypothesis-register-consolidated) (formerly the separate file `qc_limits_hypothesis_register.md`, deleted after coverage; see the coverage ledger below)
- **Dedicated Majorana DAG:** [majorana_research_dag.md](005_majorana/majorana_research_dag.md) ([majorana_research_dag.json](005_majorana/majorana_research_dag.json))

---

**Consolidation (2026-12-27, base `968a382a`):** The hypothesis register (`qc_limits_hypothesis_register.md`, blob `22aac509`) is consolidated into this file as [Hypothesis register (consolidated)](#hypothesis-register-consolidated) below; its text is carried verbatim (headings shifted one level) and no hypothesis status was promoted or edited. The machine-checked JSON was updated to schema 1.4.0 to carry the register data and moved to `atlas/ANA-302-QM-COMPUTATION/dag/qc_limits_and_classical_solvers_dag.json`. Every pre-existing node and edge of this DAG survives unchanged (16 nodes, 21 `depends_on` edges; the JSON mirrors both exactly). Register-vs-DAG conflicts are flagged, not resolved, in [Conflicts flagged in consolidation](#conflicts-flagged-in-consolidation-not-resolved). The register file and the old JSON path are deleted only under the deletion ledger (`atlas/documentation/qc_limits_consolidation/DELETION_LEDGER.md`), abort-if-differ on the base blob SHAs.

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
| `QC-SYNTH-01` | Synthesis | `OPEN` | Combined decision matrix `(FTQC works, FTQC fails & P != NP, FTQC fails & P = NP)` | [Hypothesis register](#hypothesis-register-consolidated) |

---

## Claim Hygiene Summary

1. **What this DAG supports:** Explicit separation between finite-carrier results already checked in Lean 4 / Rust and the open physical-device, FTQC-threshold, and complexity Terms needed to adjudicate `H1`, `H2`, `H3a`, and `H3b`.
2. **What it does not support:** It does not establish hardware impossibility for MS Majorana or general FTQC, nor does it assert `P = NP` or solve generic sign-problem/QMA-hard instances.
3. **Narrowest defensible claim:** Any negative verdict on Majorana hardware (`H1`), scalable FTQC (`H2`), or positive verdict on classical NP solving (`H3a`) requires discharging explicit named physical Terms or complexity barriers recorded on the downstream `OPEN` nodes above.
4. **Next test needed:** The finite checks that were run are in [qc_limits_hypothesis_register.md](#hypothesis-register-consolidated) §5–§6 and `007_quantum_computing/code/qc_computation.py`. They do not close `QC-H1-03`, `QC-H1-GATE`, `QC-H2-GATE`, `QC-H3A-02`, `QC-H3B-01`, or `QC-SYNTH-01`. No cease-point ratio was derived. Node statuses in the JSON were not edited.

---

## Hypothesis register (consolidated)

**Provenance:** The text under this heading is the former file `qc_limits_hypothesis_register.md` (base blob `22aac5091c1ebfe3f8dc21dc4dbee23298e661ee` at `968a382a`), carried verbatim with headings shifted one level. Nothing was promoted, renumbered, or silently edited; where the register's wording conflicts with this DAG's annotations, the conflict is flagged in the next section, not resolved here. The register's own references to its sections (§1–§6) now point at the subsections below.

### Source title: Hypothesis register: Majorana readout, FTQC accounts, and classical targets

**AuthorityEffect: None.** H1, H2, H3a, and H3b are not established. A theorem below has force only on the hypotheses named with it. Integer equalities are not device thresholds. A sufficient comparison on one carrier is not a necessary condition for every error model. No float below is used as a proof.

This file revises the register next to `qc_limits_and_classical_solvers_dag.json`. It does not add a second memorandum.

### 1. Hypothesis register

#### H1 — MS Majorana readout / tetron scaling as an engineering route

| Field | What is held |
| --- | --- |
| Claim ID and status | H1 · QC-H1-GATE · Open |
| Required new terms | M-R6 in `005_majorana/README.md` under Open readout terms: (1) a physical Hamiltonian and an environment in which both boundary conditions are implemented and the relative ground-state parity is resolved, with a stated uncertainty; (2) two loop parities, not the face syndrome alone; (3) an identification of the device degrees of freedom with the declared finite carrier. A positive bulk-gap integer and a twist in \(\{+1,-1\}\) are gates of `algebraic_parity_or_refuse` before the Pfaffian products. They are not hypotheses of `kernel_blocks_linear_decoder` or `augmented_probe_separates`. No opened file derives a numerical ratio \(\sigma_V/\Delta_0\), a product \(\gamma_{\mathrm{qp}}\tau_{\mathrm{braid}}\), or an SNR at which topological protection ceases. That cease-point is an open obligation. |
| Already mechanized core | Separate declarations, not one result. `ReadoutObstructions.lean::kitaev_ring_equal_sq_all_L` states skew-symmetry and the square equal to diagonal \(-1\) and off-diagonal \(0\), for `onsiteA (m+2)` and `intersiteA m s` at both `s = 1` and `s = -1`, for every `m`. `kitaev_ring_parity_product_separates_all_L` states the on-site Pfaffian product is \(+1\) and the intersite product is \(-1\). `kitaev_ring_3_gap_closing_pfaffian_zero` states `pfaffian 3 (kitaevScaled3 1 1 (-2) 1) = 0`, and the scaled products \(64\) and \(-64\). `torus_syndrome_detector_inadequate` states `d1 zeroE8 = d1 col0LoopE8 = zeroV4`, distinct `loops`, and that the column loop is not a coboundary. `torus_no_syndrome_only_decoder` states no function of `d1` alone recovers `loops` on every closed record. `TorusDistance.lean::closed_record_count` is \(32\), `coboundary_record_count` is \(8\), and `four_loop_classes_inhabited` says each of the four `Bool × Bool` loop pairs occurs on some closed record. `nontrivial_closed_min_weight_two` says no nontrivial closed record has weight \(0\) or \(1\), and some has weight \(2\). `repair_radius_zero` is the separate identity `(2 - 1) / 2 = 0` and does not mention that carrier. `Core.lean::f2_weight_l1_l2_coincide` is `rfl` of one fold with itself. `disorder_gap_degradation_lower_bound` is `delta_0 - sigma_v > 0` when `delta_0 > sigma_v`. `transfer_defect_lower_bound_pos` is `gamma_qp * braid_time > 0` when both factors are positive. `non_markovian_transfer_defect_pos` is `coupling_alpha * braid_time > 0` on its structure. `sub_ohmic_exponent_shift` is `p_sub + 2 > p_ohm + 2` when `p_sub > p_ohm`. `multiterminal_crosstalk_channels_pos` is `M * (M - 1) / 2 > 0` for `M ≥ 4`. `ReadoutObstructions.lean::qsp_zero_theta_phase_blind` is `qspResponse f 0 phi1 = qspResponse f 0 phi2` for `qspResponse f theta phi = theta * f phi`. `ReadoutControls.lean` envelope checks are `f 1 = 5 > 3`, `f 2 = 12 = 12`, and `f 3 = 31 > 27`, with `f T = 4 + T^3` and comparison \(3T^2\). `ExactWitnesses.lean` section 3: `kernel_blocks_linear_decoder` states that if `M` agrees then `D ∘ M` agrees, and `augmented_probe_separates` states that if `P` differs then the pair `(M, P)` differs. The paragraph under this table states those two congruences. They are not `odd_parity_cut_weak_duality`, which is section 2 of that file. `ReadoutControls.lean::first_coord_kernel` and `second_coord_separates` are the coordinate split of the two declared pairs `(1,0)` and `(1,1)`. |
| Minimal missing bridge | A lemma that takes a filled M-R6 record and returns a bound on an InAs–Al wire. `finite_readout.py::m_r6_bridge_or_refuse` does not supply that lemma: `None` slots are named, and three non-`None` placeholders still raise `MissingReadoutTerm(("bridge_lemma",))`. |
| Falsifying experiment | Node `QC-H1-GATE` / `MAJ-14`. A laboratory record, on the three M-R6 terms, whose non-local bulk gap and boundary twist are in the same record, in which independent two-loop twist-parity readout separates the boundary twists and verifies exponential logical-error suppression with wire length on the stated device terms. That record is not computed here. |

The Anderson / ABS indistinguishability statement that is actually in the opened files is only this: if `M rho_topo = M rho_abs` then every `D ∘ M` agrees; if a probe `P` differs, the pair `(M, P)` differs; on the declared pairs the first coordinate of the difference is \(0\) and the second is \(-1\). `finite_readout.py::algebraic_parity_or_refuse` computes Pfaffian products only after a positive int bulk-gap witness and a twist in \(\{+1,-1\}\), and raises `MissingReadoutTerm` naming `nonlocal_bulk_gap` or `boundary_twist` when either is absent, non-positive, or not that twist. The gap magnitude is not read as \(\sigma_V/\Delta_0\). None of these certify or refute a laboratory Andreev state.

#### H2 — Fault-tolerant scale to a named circuit

| Field | What is held |
| --- | --- |
| Claim ID and status | H2 · QC-H2-GATE · Open |
| Required new terms | To compare a device with a particular threshold theorem, specify that theorem’s noise and locality hypotheses and test them against the measured noise. For the proposed engineering account also specify the crosstalk range, the decoding deadline, and the ancilla or magic-state supply required by the chosen circuit. Also a finite observer resolution tied to cooling power and control bandwidth, if that cap is to be a theorem. |
| Already mechanized core | `pauli_noise.rs::correlated_cluster_couplings` returns exact rational mode-pair coefficients or a `NoiseError` (invalid qubit count, negative budget). It does not state an independence hypothesis. `noise_mc.rs` is an IID Bernoulli toy on planar grids; its header says it is not a physical threshold theorem and not decoder latency, and `bernoulli` takes an `f64`. `IsingMajoranaBraiding.lean::magic_state_punctures_octahedron` states `blochL1NormScaled MagicTState > 1000`; the stabilizer value in the same definition is `1000`. It does not state a distillation overhead in physical qubits. `repair_limit.rs::repair_capacity_t` is `(d - 1) / 2` with saturating subtraction. `repair_capacity_from_distance(0)` returns an error; `repair_capacity_bound(0)` is `0`. Those two are not the same function. `QcLimitsSchedules.lean::repairSlots` is Nat division `(d - 1) / 2`. The slot count, decoder margin, cooling margin, and strict stop are in §3. `010_theory_of_finite_quantum_mechanics/paper.md` states observer conditions H1–H5 for an \(\ell^1\) seminorm on edge-indexed projections. Those labels are not the hypotheses H1–H3b of this register, and that paragraph does not state \(N \cdot D \le C(\text{energy, cooling power, control bandwidth})\). |
| Minimal missing bridge | A calibrated model connecting the account integers to a measured cryostat, decoder and burst process, together with evidence that crossing the derived bound stops net error suppression on those terms. Section 3 computes the account for specified integers. |
| Falsifying experiment | Node `QC-H2-GATE`. A reproducible below-break-even logical-error curve across distances \(7\), \(15\), and \(31\) meeting the gate’s monotone exponential-suppression criterion, with decoder power and burst errors accounted for. The three-distance comparison tests that engineering criterion on the declared regime. This file does not run that experiment. `d = 15` is not an account in `qc_limits_schedule.rs`. `d7Heavy` and `d31Idle` are arithmetic carriers in that file, not this measurement. |

#### H3a — What a polynomial claim would still have to clear

| Field | What is held |
| --- | --- |
| Claim ID and status | H3a · QC-H3A-GATE · Open |
| Required new terms | Node `QC-H3A-01` asks how a proposed proof interacts with relativization, natural proofs and algebrization. Applicability depends on the method. The Razborov–Rudich barrier concerns a class of circuit lower-bound arguments under a hardness assumption. A uniform polynomial-time algorithm for an NP-complete decision problem, with a proof of correctness and running time on every input, would establish `P = NP`. |
| Already mechanized core | `F2WitnessTrichotomy.lean` (header and the content list that follows it) describes `separator_sound`, `classify`, and the chain law `D1 D0 = 0`. It does not state those three barriers. `ExactWitnesses.lean::odd_parity_cut_weak_duality` states `Dw * sum y ≤ Dy * sum w` for every cut list, edge list, and weight function that meet the cut inequalities and the edge inequalities. `lp_dual.rs::certify_coset_weight_lp_dual`, in the tests opened with the function: the \(3\times 4\) column asserts duality gap \(0\), exact gap \(0\), lower bound \(3\), and coset weight \(3\); the \(3\times 4\) row asserts lower bound \(4\), coset weight \(4\), and `lp_certifies_exact`, and does not assert `duality_gap` or `exact_gap`; the coboundary built there asserts lower bound \(0\), coset weight \(0\), and `lp_certifies_exact`, and does not assert those two gap fields; the \(6\times 6\) column at budget \(16\) asserts duality gap \(0\), exact gap \(0\), lower bound \(6\), coset weight \(6\), and `coset_search_exact` false. The \(3\times 3\) test rejects a corrupted cycle list and rejects budget \(0\). The `lp_dual.rs` header separates that GF(2) coset problem from the naive unconstrained \(\ell^1\) dual \(d_0^\top z = 0\) over \(\mathbb{Q}\). `ReadoutControls.lean::MajoranaCosetWeightImport` scans `List.range 16`. The coset is `[1, 6, 10, 13]` with weights `[1, 2, 2, 3]`. The namespace comment names an NP-hard import; the theorems are that enumeration. Ledger row QM_212-C15 states that \(\Phi_1\) over GF(2) is the minimum-weight coset representative, that is syndrome decoding, and is NP-hard in general. That row does not say unconstrained. `005_majorana/README.md` uses unconstrained for a general \(\Phi_1\) repair fence and cites QM_212-C15. The adjective is the README's. The row is not a reduction formalized in the tests above. |
| Minimal missing bridge | For a route via syndrome decoding, connect the verifier to the general NP-complete decision problem and prove that a uniform polynomial-time procedure returns the correct decision for every instance. Correctness on the tested torus families gives evidence only on those families. No opened source says total unimodularity is forbidden. Total unimodularity of one matrix family would be a sufficient integrality condition for some LPs. It is not shown here to be necessary. |
| Falsifying experiment / counterexample | Node `QC-H3A-GATE`. `QcLimitsSchedules.lean::certificateHolds` accepts `(1, true, true, false, false)`. It rejects that same claim on `(false, false, false)`. It rejects `(1, false, true, false, false)`, where the weight matches and the parity does not, on `(true, false, false)`. It rejects `(1, false, true, true, false)`, where the parity matches and the weight does not, on `(true, true, false)`. Relative to the accepted plant, `(true, true, false)` flips the middle bit once. `evenWeight` is true on `(false, false)` and on `(true, true)`, and false on `(true, false)`. One passing plant checks that input only. It establishes neither polynomial running time on arbitrary inputs nor how a proposed proof relates to a complexity barrier. |

#### H3b — Classical targets without a `P = NP` claim

| Field | What is held |
| --- | --- |
| Claim ID and status | H3b · QC-H3B-01, QC-H3B-02 · Open |
| Required new terms | A separate classification term for each family. Sign-free meron structure, attractive or half-filled Hubbard determinant structure, a frustrated spin-glass family, and a factoring family are not one term. Failure of a quantum device on one family does not move another family into `P`. |
| Already mechanized core | `004_sign_problem_fermions/paper.md` §7 states the Troyer–Wiese claim as a family reduction: \(\beta J \ge N\ln 2 + \ln(12N)\), thermal-energy cases below \(E_{\mathrm{threshold}}+J/2\) and above \(E_{\mathrm{threshold}}+J\), from a 3-dimensional Ising spin glass to a thermal expectation, with the explicit model \(-\sum J_{ij}\sigma_i^x\sigma_j^x\). A deterministic polynomial evaluation of \(\langle E\rangle\) in \(V\) and \(1/\epsilon\) would imply `P = NP` on that reduction. The same section says this is not a proved reduction to the Hubbard model and not a claim that every fermionic Hamiltonian is intractable. `004_sign_problem_fermions/paper.md` Part VI, Lemma 2.4 says that if some \(I_i = 1\) the orbit sum is zero. The proof uses Assumption 2.1, constant absolute weight on the orbit, and Assumption 2.2, the character law. Independent flips index the orbit. The paper says equal weight does not follow from the clusters being disjoint. Section 6.5 is a separate finite record: staggered Gross-Neveu on \(T^2\) (\(L_x = 4\), \(L_t = 4\), 16 sites), Dirac phases \(\eta_x = +1\) and \(\eta_t = (-1)^x\), character \((-1)^{N_M/2}\), and \(Z = 150\). Section 6.6 is a separate finite record: closed meron strings on \(T^3\) (\(6 \times 6 \times 6\)), winding parity and Gauss linking, and \(Z = 310\). Those two \(Z\) values were not recomputed here. `003_sign_problem_hubbard/paper.md` states non-negative auxiliary-field weights for the repulsive model at half filling \(z = 1\) on bipartite graphs, and for the attractive model \(U < 0\) a square weight on the geometries where the propagation matrices agree, including geometrically frustrated clusters under that spin symmetry. The abstract names mask \(15721\) on the 4-site ring with 4 time slices at fugacity \(z = 2\), with a positive up determinant and a strictly negative down determinant, and mask \(1281\) on the 3-site frustrated triangle at \(z = 1\). Those masks were not recomputed in this pass. `bqnf.rs::route_packet` routes invalid complexes to `ClosureFailure`, disjoint supports to `SplitBrainRefusal`, a positive closure defect to `OpenSignObstruction`, and zero residual or an involution witness to `ExactRepair`. A positive defect does not move the disjoint branch. `005_majorana/README.md` states a QMA-hardness fence for clamped-nuclei continuum Coulomb Hamiltonians with promise gap \(b - a \ge 1\), citing two external pdfs. That sentence is the note's fence. It is not a theorem of `QcLimitsSchedules.lean`. `010_theory_of_finite_quantum_mechanics/paper.md` §9.4 TFQM-49 is the uniform poly-size construction over \(\{\mathrm{NOT}, \mathrm{CNOT}, \mathrm{Toffoli}, H, S\}\) with amplitudes in \(\mathbb{Z}[i, 1/\sqrt{2}]\) and registers \(Q = 2^{16n}\), together with the shift-overlap identity, the scalar coefficients for quarter-success reflection (`openai_279_exact_quarter_amplification`), the nonzero residual coefficient outside \(p=1/4\) (`openai_279_non_quarter_residual`; a residual component also needs a nonzero bad vector), the dyadic-completion identity, and the zero-sum-free carrier statements. TFQM-51 says uniform classical factoring and `OWE-51` (`P` vs `NP`) remain outside finite witness descent. A separate sentence says a suitable factoring reduction and its size remain open. |
| Minimal missing bridge | A classical polynomial algorithm for integer factoring, or a proved sign obstruction for a named Hamiltonian outside the family and the symmetry hypotheses above. Neither is computed here. Shor's algorithm failing, or a quantum device failing, would not by itself put factoring in `P` and would not by itself decide `P` versus `NP`. |
| Falsifying experiment | Node `QC-H3B-02`. A checked polynomial classical factoring record would change the factoring row's classical status. It would still not, by itself, decide every NP language unless a reduction in that direction is supplied. A sign-free algorithm for the Troyer–Wiese family at the stated \(\beta\) and precision would be a different record from one finite Hubbard mask. Neither record is produced here. |

### 2. Prompt sentences that the opened statements do not establish

The prompt's M-R1 sentence says the on-site ring \((t,\Delta,\mu)=(0,0,-1)\) and the intersite ring \((1/2,1/2,0)\) share \(L\) copies of the single-particle energy \(+1\). `kitaev_ring_equal_sq_all_L` does not quantify those parameter triples and does not list eigenvalues. The file header glosses the square as identical spectra. `005_majorana/README.md` puts "\(L\) copies of \(1\)" in the prose reading of the pairings. That eigenvalue list is the note, not the theorem.

The prompt's M-R2 sentence says \(32\) closed records collapse into \(8\) coboundary classes. The opened theorems say \(32\) closed records and \(8\) coboundary records. They do not say "\(8\) coboundary classes." Four loop pairs are inhabited; `loops` returns `Bool × Bool`, so there are at most four.

The prompt's M-R3 sentence joins the weight-\(2\) enumeration and \(\lfloor(d-1)/2\rfloor = 0\). Those are `nontrivial_closed_min_weight_two` and `repair_radius_zero`. The second does not mention the 8-edge carrier. `MAJ-06` stays `ESTABLISHED_ON_DECLARED_TERMS`. Its title says nontrivial closed weight \(2\) gives repair radius \(0\), and the same title states scalable-grid distance \(\min(\mathrm{rows},\mathrm{cols})\). That title is not `nontrivial_closed_min_weight_two` and not the identity `(2 - 1) / 2 = 0`. Ledger row QM_212-C14, marked CODE_DEMO, states torus distance \(\min(\mathrm{rows},\mathrm{cols})\), cylinder distance \(\mathrm{rows}+1\), and disk none, with per-class minimum weights \(3\), \(4\), and \(7=3+4\) on the \(3\times 4\) torus. That code-demo sentence is not `nontrivial_closed_min_weight_two` and not `(2 - 1) / 2 = 0`.

The prompt's M-R4 sentence says \(\ell^1\) and \(\ell^2\) weights coincide by `rfl` and that this supplies no metric separation gap. The opened theorem is `rfl` of one fold with itself. It does not define a second metric. Ledger row QM_212-C17 states a stronger non-claim, \(\lVert v\rVert_p^p = \mathrm{wt}(v)\) for every \(p\) on \(\{0,1\}\) entries. That row is not the `rfl` theorem. The two were not collapsed.

The prompt's open-system sentence says non-Markovian, sub-Ohmic, and quasiparticle-poisoning defect lower bounds grow strictly monotonically with braid time and with channel count \(M(M-1)/2\). The opened positivity lemmas state that a product or a difference is positive under a positive hypothesis. They do not state monotonic growth in braid time. The three displayed envelope differences are 2, 0 and 4. They also fail a strictly increasing comparison on those three inputs.

The prompt asks for the disorder-to-gap ratio, the parity-switch product, and the loop SNR at which protection ceases. No opened derivation produces those three numbers. They stay an open obligation. The carriers in §3 are sufficient comparisons on declared integers. They are not that cease-point.

`QcLimitsSchedules.lean` and `qc_limits_schedule.rs` already state the cleared exposure inequality and the H2 margins. This pass does not add a second Lean file or a second Rust crate. The new Python functions compute the cleared pair and the M-R6 refusal. They do not define an SNR line. `qc_computation.py` recomputes the same H2 integer margins and the `quarter` / `sixteenth` split. It has no SNR field. `evaluate_nodes` assigns a status string only on the §5 rows that name that string. "Not re-proved" and "Not run" are not those returns. It does not edit a DAG status field.

### 3. Formal definitions and exact inequalities

Symbols for one `ClearedCarrier`, matching `QcLimitsSchedules.leftCleared` and `rightCleared` (`delta0`, `sigmaV`, `gammaNum`, `gammaDen`, `tauNum`, `tauDen`, `length` in that file). All are non-negative integers. A `bool` or other non-int is `TypeError`. A negative int is `ValueError`.

\[
\begin{align*}
\mathrm{residual} &= \Delta_0 - \sigma_V,\\
\mathrm{left} &= \mathrm{residual}^{L}\cdot(\gamma_{\mathrm{den}}\cdot\tau_{\mathrm{den}}),\\
\mathrm{right} &= (\gamma_{\mathrm{num}}\cdot\tau_{\mathrm{num}})\cdot\Delta_0^{L}.
\end{align*}
\]

`exposure_dominated` holds only when \(\mathrm{residual} > 0\), \(\Delta_0 > 0\), \(\gamma_{\mathrm{den}}\tau_{\mathrm{den}} > 0\), and \(\mathrm{left} \le \mathrm{right}\). The cleared pairs are `(4, 8)` for `quarter` (true) and `(16, 8)` for `sixteenth` (false). Setting `tau_den` to 8 in `quarter` gives `(8, 8)` and passes. With `sigma_v = 3` in `quarter`, the signed residual is −1 and the pair is `(−4, 8)` at length 3. The positive-residual guard rejects it. On `zero_gamma`, `zero_tau`, and `closed_gap` the computed pair still satisfies \(\mathrm{left} \le \mathrm{right}\), and the predicate is false. On `length_zero` the pair does not satisfy \(\mathrm{left} \le \mathrm{right}\), and the predicate is false. Zero-denominator arithmetic is therefore not domination. The inequality is not necessary for every other error model, and it is not sufficient for the predicate once a guard fails.

The Rust schedule states the same comparison with `Rational` before clearing denominators, and returns `None` from `cleared_exp_and_exposure` when the residual is not positive or a denominator is zero. That `None` is not domination. The Lean file also has a separate SNR predicate, true when `snrDen = 0` or `snrNum ≤ snrDen`, and a stop that is the disjunction of no positive residual, exposure domination, and that SNR line. The declared line is \(1\). It is a term of that schedule, not a measured nanowire threshold, and the new Python carrier has no SNR field.

Symbols for one `H2Account` in `QcLimitsSchedules.lean` and `qc_limits_schedule.rs`: \(N\) is `n`, \(d\) is `d`, \(B_{\mathrm{dec}}\) is `bDec` / `b_dec`, \(\lambda_{\mathrm{burst}}\) is `lambdaBurst` / `lambda_burst`, \(\mathrm{depth}\) is `depth`, \(P_{\mathrm{cool}}\) is `pCool` / `p_cool`. Slot count is \(\lfloor\max(d-1,0)/2\rfloor\) on `Nat` in Lean and `repair_capacity_t` in Rust. The decoder margin is

\[
B_{\mathrm{dec}}\cdot\lfloor\max(d-1,0)/2\rfloor - (N\cdot d)\cdot(\lambda_{\mathrm{burst}}\cdot\mathrm{depth}).
\]

The cooling margin is \(P_{\mathrm{cool}} - N\cdot\mathrm{depth}\). The sufficient stop is either margin strictly negative. In Rust the stop is `None` when the slot count does not convert, not a bool. Either disjunct can fail while the other holds: the opened Rust tests give cooling margin \(-19\) and decoder margin \(1500\) on `coolShort`, decoder margin \(-8\) on `d2Burst` (slots \(0\)), decoder margin \(0\) on `d2Idle` (stop false, because the comparison is strict), slots \(15\) and stop false on `d31Idle`, and stop true on `d7Heavy`. These are not a measured \(d = 7 \to 15 \to 31\) decay.

The parity plant, already in both schedules: weight is the number of true bits among three booleans, parity is their xor, and `certificateHolds` requires both the weight and the parity to match the claim. `evenWeight` is a different predicate on two bits.

### 4. Decision matrix

Columns are the three regimes the prompt names. A cell is Open, Supplied, or Refuted only for that regime. A source can support a different sentence without filling the cell. No cell below is Supplied or Refuted.

| Target | Quantum FTQC succeeds | Quantum fails and P ≠ NP | Quantum fails and P = NP |
| --- | --- | --- | --- |
| Factoring / discrete log | Open. TFQM-49 is that finite dyadic gate-set construction and its listed identities, including the quarter-success coefficients and the nonzero residual coefficient outside \(p=1/4\), not one identity, and not a device record that FTQC succeeded. | Open. TFQM-51 says uniform classical factoring and `OWE-51` remain outside finite witness descent. A suitable factoring reduction and its size remain open. One failed device would not prove `P ≠ NP`. | Open as an empirical regime. Under the column’s `P = NP` hypothesis, polynomially bounded, efficiently checkable factor and discrete-log witnesses can be recovered in polynomial time by prefix search (for discrete log, on a specified finite group with efficient verification and a bounded exponent). This conditional consequence requires no reduction from every NP language to factoring. |
| Sign-problem Hamiltonians | Open. No opened FTQC simulation record succeeds or fails on these families. | Open as a joint claim. The Troyer–Wiese paragraph is a worst-case family statement under the \(\beta\) and the two thermal-energy separations in §1, for a spin Hamiltonian, not a quantum-device failure and not mask \(15721\) or mask \(1281\). Meron cancellation and attractive \(U < 0\) non-negativity stay conditional on the symmetries in §1. | Open. A polynomial sign solver for every model is not in the opened files. The family statement says such a deterministic solver would imply `P = NP`. That implication was not discharged, and it is not this column's joint claim. |
| Local Hamiltonian versus dequantizable low-rank | Open. The README QMA fence is a clamped-nuclei promise \(b - a \ge 1\) citing external pdfs, not an FTQC success or failure. | Open. QM_212-C15 states that GF(2) minimum-weight coset / syndrome decoding is NP-hard in general. That is not a proof that quantum failed and `P ≠ NP`. The README's word unconstrained is not in that row. Duality gap \(0\) and exact gap \(0\) on the \(3\times 4\) column and the \(6\times 6\) column in §1 are not a low-rank dequantization theorem. The \(3\times 4\) row and the coboundary assertions in §1 do not state those gap fields. No dequantization theorem was opened. | Open. Those two column gaps are not an extended formulation for every binary code, and no opened source says total unimodularity is forbidden. |

### 5. Executable queue

Node ids below occur in `qc_limits_and_classical_solvers_dag.json` or `005_majorana/majorana_research_dag.json`. A status word here is a string `evaluate_nodes` returns only on the row that names that string. "Not re-proved" and "Not run" are separate statements. Rows `QC-H2-01` and `QC-H3B-02` do not copy the pair counts, the unique-mark scan, or the one-gate identities that the 007 ledger records. The `QC-H3A-GATE` row does not copy the plant inputs. That non-copy does not apply to the `margins_ok` conjuncts or the `coolShort` margins, which this table still states. DAG `status` fields were not edited.

| Node | Executable comparison | What would falsify the reading of that comparison |
| --- | --- | --- |
| `QC-H1-01`, `MAJ-04` | Not re-proved. The square and the Pfaffian products stay in `ReadoutObstructions.lean`. Separately, `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for `L2_pfaffian_products` only when the triple it computed passes the comparison in that function. Ledger row QC-H1-01 records that comparison. The function does not read the ledger. That string is not "Not re-proved." `algebraic_parity_or_refuse` computes the two products after the gap and twist witnesses and refuses when either witness is absent. | A carrier inside those theorems' quantifiers on which the stated square or the stated products fail. Filling the gap integer with two different positive values is not a spectrum theorem. |
| `QC-H1-02`, `MAJ-05`, `MAJ-06` | Not re-proved. Counts and the weight enumeration stay in `TorusDistance.lean` and `torus_closed_split`. `repair_radius_zero` does not mention that carrier. Separately, `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for `eight_edge_enumeration` only when the split it computed passes the comparison in that function. Ledger row QC-H1-02 records that comparison. The function does not read the ledger. That string is not "Not re-proved" and not "8 coboundary classes." | A single function of `d1` that recovers `loops` on **every** closed record would contradict the decoder theorem. The zero and column-loop records already demand different outputs for the same input. A nontrivial closed record of weight below \(2\) would contradict the distance enumeration. Joining that weight to the arithmetic identity `(2-1)/2 = 0` would be a different claim. |
| `QC-H1-03`, `MAJ-12`, `MAJ-13` | `evaluate_nodes` assigns `OPEN` for `three_slots_absent` only when the missing tuple is the three names, and `OPEN` for `placeholders_still_lack_a_bridge` only when the missing tuple is `("bridge_lemma",)` (ledger rows QC-H1-03-slots and QC-H1-03-bridge). A different tuple is `CHECK_FAILED`. One `None`, which those two calls do not make, names only that slot. Neither `OPEN` is an InAs–Al bound. | A bridge lemma, absent from the opened files, that maps a checked device record to an InAs–Al bound. The placeholders are not that record. |
| `QC-H1-GATE`, `MAJ-14` | `evaluate_nodes` assigns `OPEN` for `no_laboratory_record` only when `exposure_dominated(quarter)` is true and `exposure_dominated(sixteenth)` is false (ledger row QC-H1-GATE). If either boolean flipped, the status would be `CHECK_FAILED`. That `OPEN` is not a laboratory record. `left ≤ right` on `zero_gamma` is not domination. | The laboratory length record in the H1 row. Also any reading of `quarter` as the ratio at which protection ceases. |
| `QC-H2-01` | `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for `unordered_terminal_pairs` only when all three values it returned pass the comparison in that function. Ledger row QC-H2-01 records that comparison. The function does not read the ledger. The octahedron puncture mass was not recomputed. | Reading the value at one \(M\) as the value at every \(M\), or reading the pair count as `blochL1NormScaled`. |
| `QC-H2-02` | `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for `declared_account_margins` only when `margins_ok` holds. The `d2Burst` and `d2Idle` decoder margins, their equal cooling margins, and those two stops are only part of that conjunction. It also requires `repair_slots` on `d31Idle` equal to 15, `h2_sufficient_stop` on `d31Idle` false, and `h2_sufficient_stop` on `d7Heavy` true. A burst/idle match with a different `d31` or `d7` result is `CHECK_FAILED`. Ledger row QC-H2-02 records that conjunction. `noise_mc.rs` says it is not decoder latency. | Any failed conjunct of `margins_ok`, including equal decoder margins on `d2Burst` and `d2Idle`. Not a proof that every correlated bath violates a named threshold theorem. |
| `QC-H2-03` | The cooling half recomputes `coolShort` cooling margin \(-19\), decoder margin \(1500\), and stop true. `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for that half. `phase_precision_ceiling(None)` raises `NotDerived` with reason `no_phase_resolution_in_this_module`, and that half is `NOT_DERIVED`. | An identification of \(P_{\mathrm{cool}}\) and \(N\cdot\mathrm{depth}\) with a measured cryostat. Not provided. The phase half is not that identification. |
| `QC-H2-GATE` | `named_accounts_for_distance(15)` raises `NotDerived` with reason `d_15_is_not_an_account`. `evaluate_nodes` assigns `OPEN` only when that reason matches. The detail stores the `d7Heavy` and `d31Idle` stops. Those stored stops do not assign `OPEN`. The 15 slots and those stops are conjuncts of `QC-H2-02`'s `margins_ok`, not of this status. | The \(d = 7 \to 15 \to 31\) record. `d = 15` is not an account. The two stops are not that record. |
| `QC-H3A-01` | `barrier_status(name, None)` raises `NotDerived` with reason `relativization`, `natural_proofs`, or `algebrization`, one identifier per call. A caller-supplied object raises `NotDerived` with reason `relativization_caller_object_not_checked`, `natural_proofs_caller_object_not_checked`, or `algebrization_caller_object_not_checked`, and is not checked. `evaluate_nodes` assigns `NOT_DERIVED` for the three `None` calls. The name `P_EQUALS_NP` raises `ValueError`. | A formalized evasion or a formalized obstruction of one named barrier. Not in this slice. |
| `QC-H3A-02`, `MAJ-09` | Not run. `evaluate_nodes` returns no status for this node. The opened `lp_dual` tests report the gaps and weights in §1. Weak duality is the Lean inequality for every cut list, edge list, and weight function that meet its cut and edge hypotheses. `MajoranaCosetWeightImport` is a separate 16-label enumeration; its coset is `[1, 6, 10, 13]`. | A general-graph positive integrality gap is not in those tests. Finding one would be a new instance. A claim that total unimodularity is forbidden is not a reading of these files. |
| `QC-H3A-GATE` | `evaluate_nodes` assigns `FINITE_PLANT_ONLY` for `three_bit_plant` only when `plant_ok` holds. `plant_ok` is the accepted plant, the rejected flip, and the two rejected conjunct splits. It does not call `even_weight`. Those four outcomes are §1 and ledger row QC-H3A-GATE. The `even_weight` cases are §1 and `007_quantum_computing/paper.md`. They are not part of `plant_ok`, and ledger row QC-H3A-GATE does not record them. The detail tuple stores `even_weight(False, False)` and `even_weight(True, False)` only. `even_weight(True, True)` is not in that tuple. The Lean file was not re-run. | A verifier that accepts the stale certificate on the flipped plant, or a claim that every mutation of every predicate fails. |
| `QC-H3B-01` | Not run. `evaluate_nodes` returns no status for this node. `route_packet` order in §1, and the Troyer–Wiese, meron, and Hubbard sentences, stay the separate family and symmetry statements in §1. They were not recomputed as one determinant. | A packet on which a positive closure defect changes the disjoint route, inside this `route_packet` order. Or a reading of mask \(15721\) as the Troyer–Wiese theorem. |
| `QC-ROOT-01` | `mub6_status(None)` raises `NotDerived` with reason `no_mub_derivation`. `mub6_status(3)` raises `NotDerived` with reason `proposed_value_is_not_a_derivation`. `evaluate_nodes` assigns `NOT_DERIVED` for the `None` call. The DAG status stays `ESTABLISHED_ON_DECLARED_TERMS`. This run did not re-prove that node. | A derivation, in this module, of a value of \(\mathrm{MUB}(6)\). The refusal does not state \(\mathrm{MUB}(6)=3\). |
| `QC-ROOT-02` | Not run. `evaluate_nodes` returns no status for this node. Ledger row FL-COV-01 in `005_majorana/paper_claim_ledger.md` is the one-, two-, and three-mode Jordan–Wigner check. That row does not discharge this node. | A prose label is not a run of the finite Fock or Ising algebra. |
| `QC-H3B-02` | Four checks, not one result. `evaluate_nodes` assigns `EXACT_FINITE_CHECK` for `unique_mark_classical_queries_n4` only when the scan it computed passes the comparison in that function. Ledger row QC-H3B-02-query records that comparison. The function does not read the ledger. `factoring_in_p(None)` returns false, and that half is `OPEN` (ledger row QC-H3B-02-factor records the returned false). A device-failure flag does not change the returned false. The one-gate half is `EXACT_FINITE_CHECK` only when the image it computed passes the comparison in that function. Ledger row QC-H3B-02-sim records that comparison. `quantum_query_lower_bound(4)` is `NOT_DERIVED` (ledger row QC-H3B-02-quantum). Domain 0 raises `ValueError` before that refusal. | A checked polynomial factoring record would change only the factoring half. It would not, by itself, decide `P` versus `NP`. The classical scan is not the quantum-query refusal, and the one gate is not Gottesman–Knill. |
| `QC-SYNTH-01` | `regime_row((None, None, None))` is `("OPEN", "OPEN", "OPEN")`. `one_verdict` refuses to collapse those three cells. `evaluate_nodes` assigns `OPEN` for `three_open_cells` only when the cells are that triple. The matrix in §4 has no Supplied or Refuted cell. | Collapsing the three cells, or the three matrix columns, into one verdict. |

### 6. Commands that check the schedules

From the repository root, for the files that already existed:

- `elan run leanprover/lean4:v4.33.0 lean -DwarningAsError=true fm/lean/Sciences/Physics/Quantum/Majorana/QcLimitsSchedules.lean`
- `cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_majorana --lib qc_limits_schedule`

The Python check from the repository root runs with either command below.

- `PYTHONPATH=atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python python -m pytest atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python/omega_engine_majorana/tests/test_finite_readout.py -q`
- `$env:PYTHONPATH = "atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python"; python -m pytest atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python/omega_engine_majorana/tests/test_finite_readout.py -q --tb=short`

That pytest computes the cleared pair and the M-R6 refusal. The node statuses in §5 are recomputed by:

- `$env:PYTHONPATH = "atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python;atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/code"; python -m pytest atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/code/tests/test_qc_computation.py -q --tb=short`

Neither pytest checks a device, a fault-tolerance theorem, or `P` versus `NP`. DAG status fields were not edited.

No loose module was moved. `code/python/omega_engine_majorana/` was not deleted. `pyproject.toml` was not rewritten.

---

## Conflicts flagged in consolidation (not resolved)

- **CF-1 — status conflict, `QC-H3B-01`.** Register §1 entry H3b states "Claim ID and status: H3b · QC-H3B-01, QC-H3B-02 · Open", and the register header states H1, H2, H3a, and H3b are not established, while the Node Register above (and the JSON) carries `QC-H3B-01` as `ESTABLISHED_ON_DECLARED_TERMS`. Neither status was edited in this consolidation.
- **CF-2 — "unconstrained" Φ₁ wording.** The Node Register / JSON `holds_on` text for `QC-H2-02` and `QC-H3A-02` uses "unconstrained" for the Φ₁ repair problem. Register §1 (H3a) establishes that ledger row QM_212-C15 does not say "unconstrained"; the adjective is `005_majorana/README.md`'s. The DAG text is carried unchanged and the conflict is flagged here.
- **CF-3 — `QC-H1-01` spectrum gloss.** The node title and the JSON `holds_on` speak of equal spectra / the eigenvalue list {+1}^L. Register §2 ¶1 establishes that `kitaev_ring_equal_sq_all_L` does not quantify the parameter triples and does not list eigenvalues; the eigenvalue list is the `005_majorana/README.md` prose reading, not the theorem.
- **CF-4 — `QC-H1-02` joined statements.** The node title joins the weight-2 enumeration with "distance-2 zero radius". Register §2 ¶¶2–3 establishes that `nontrivial_closed_min_weight_two` and `repair_radius_zero` are separate statements, that `repair_radius_zero` does not mention the 8-edge carrier, and that the theorems state 8 coboundary records, not "8 coboundary classes".
- **CF-5 — scope distinction, gate vs mechanized core.** The register header states the hypotheses H1, H2, H3a, H3b are not established, while the DAG carries the mechanized-core nodes `QC-H1-01`, `QC-H1-02`, `QC-H2-01` (and, per CF-1, `QC-H3B-01`) as `ESTABLISHED_ON_DECLARED_TERMS`. The register itself draws this distinction (gate claim open; mechanized core established on declared Terms); for H1 and H2 the gate nodes are `OPEN` in both surfaces. Flagged so neither surface is read as overriding the other.

---

## Coverage ledger

Register unit → location in this consolidated file (and in the JSON at `atlas/ANA-302-QM-COMPUTATION/dag/qc_limits_and_classical_solvers_dag.json`, schema 1.4.0). "Verbatim" means the register text is carried character-for-character in the register section above (headings shifted one level) and, for the JSON units, in the named JSON field.

| Register unit | Location in consolidated DAG .md | Location in JSON 1.4.0 |
|---|---|---|
| Preamble (AuthorityEffect; revision note) | Hypothesis register (consolidated), head | `schema_note`; statuses carried in `hypotheses` |
| §1 H1 table (5 fields) + post-table Anderson/ABS paragraph | Register §1, H1 | `hypotheses.H1` (5 fields verbatim) |
| §1 H2 table (5 fields) | Register §1, H2 | `hypotheses.H2` |
| §1 H3a table (5 fields) | Register §1, H3a | `hypotheses.H3a` |
| §1 H3b table (5 fields) | Register §1, H3b | `hypotheses.H3b` |
| §2 ¶1 (M-R1 eigenvalue list) | Register §2 ¶1 | `prompt_sentences_not_established` S2-1; conflict CF-3 |
| §2 ¶2 (M-R2 coboundary records) | Register §2 ¶2 | S2-2; conflict CF-4 |
| §2 ¶3 (M-R3 separate statements) | Register §2 ¶3 | S2-3; conflict CF-4 |
| §2 ¶4 (M-R4 rfl vs QM_212-C17) | Register §2 ¶4 | S2-4 |
| §2 ¶5 (monotonic growth not stated) | Register §2 ¶5 | S2-5 |
| §2 ¶6 (cease-point numbers not derived) | Register §2 ¶6 | S2-6 |
| §2 ¶7 (schedule custody; statuses not edited) | Register §2 ¶7 | S2-7 |
| §3 blocks 1–8 (ClearedCarrier, H2Account, parity plant) | Register §3 | `formal_definitions` (8 entries, verbatim) |
| §4 decision matrix (3 targets × 3 regimes, all Open) | Register §4 | `decision_matrix` |
| §5 intro + 16 node rows | Register §5 | per-node `executable_queue` (comparison + falsifier verbatim) |
| §6 commands + closing custody lines | Register §6 | — (commands live in the .md only) |

DAG survival: all 16 pre-existing nodes and all 21 `depends_on` edges of the base DAG are present unchanged in the Node Register and mermaid graph above; the only edits to pre-existing DAG text are the two header link bullets, the `QC-SYNTH-01` evidence link target, and the Claim Hygiene §4 link target (each now pointing at a live location), plus the consolidation note. No node status was edited.
