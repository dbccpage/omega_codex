# QC-H1-03 owner recovery — Disorder-ABS / QP poisoning device Terms (M-R6)

AuthorityEffect: None. Fetched 2026-12-15 via GitHub `get_file_contents`, sequentially, no 429.
Repo: `dbccpage/omega_codex` (default branch; SHAs below are blob SHAs).

## Sources actually read (direct)
1. `atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/majorana_research_dag.json` (blob 89ff52a7) — schema 1.3.0, MAJ-01..11 ESTABLISHED_ON_DECLARED_TERMS, MAJ-12/13/14 OPEN.
2. `fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean` (blob b1956b16, 117 lines, Core Lean 4.33.0, zero Mathlib).
3. `atlas/papers/006_quantum_mechanics_and_gravity/qc_limits_hypothesis_register.md` (blob 13ed6595).
4. `atlas/papers/006_quantum_mechanics_and_gravity/qc_limits_and_classical_solvers_dag.md` (blob 82be6dc7).
5. `atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/README.md` (blob 9157162e) — fetched because register locates exact M-R6 there (§ Open readout terms).

Owners named in (3)/(1) but NOT directly read this pass (statements below are register-supplied, not recomputed/re-read): `Core.lean`, `ReadoutObstructions.lean`, `ExactWitnesses.lean`, `TorusDistance.lean`, `QcLimitsSchedules.lean`, `finite_readout.py`, `TetronHomology.lean`, Rust `pauli_noise.rs`/`noise_mc.rs`/`dual_observer.rs`.

## Exact M-R6 statement (README, verbatim substance)
"**M-R6** is open. Three terms are empty.
1. Device terms. A physical Hamiltonian and an environment in which both boundary conditions are implemented and the relative ground-state parity is resolved, with a stated uncertainty.
2. Readout terms. Two loop parities, not the face syndrome alone.
3. Carrier terms. An identification of the device degrees of freedom with the declared finite carrier."

Fence vs task formulation: the task's holds_on (experimental nanowire/tetron Hamiltonian; bath spectral density sub-Ohmic 1/f + QP rate gamma_qp; disorder variance sigma_V; non-local boundary-twist parity correlator replacing local conductance peaks) is NOT verbatim M-R6 in any fetched file. It is a synthesis of MAJ-12 + MAJ-13 + MAJ-10/register cease-point language. Do not cite it as the atlas statement.

## Node decomposition in atlas
- `QC-H1-03` (parent DAG): OPEN, "Physical device Hamiltonian + ABS disorder + non-local two-loop Terms (M-R6)"; deps QC-H1-01, QC-H1-02 (both ESTABLISHED_ON_DECLARED_TERMS); evidence = Majorana DAG + ReadoutControls.lean. Downstream: QC-H1-GATE.
- `MAJ-12` OPEN open_bridge, M-R6 Term 1 (Device): physical Hamiltonian, bath spectrum, disorder distribution; holds_on = "Measured nanowire gap, sub-gap ABS density, QP poisoning rate gamma_qp, and non-Markovian noise PSD"; deps MAJ-04, MAJ-10; evidence README + TetronHomology.lean.
- `MAJ-13` OPEN open_bridge, M-R6 Terms 2&3 (Readout & Carrier): non-local two-loop parity correlator + Fock identification; holds_on = "Simultaneous boundary-twist and two-loop interferometric readout SNR above disorder-ABS confusion threshold"; deps MAJ-05, MAJ-06, MAJ-12; evidence README + dual_observer.rs.
- `MAJ-14` OPEN decision_gate: holds_on = explicit rational scaling inequality in L, gamma_qp, sigma_V/Delta_0, loop SNR vs experimental tetron benchmarks; deps MAJ-09/11/13.
- `MAJ-10` ESTABLISHED_ON_DECLARED_TERMS (dep of MAJ-12): open-system non-Markovian/sub-Ohmic/disorder/M(M-1)/2 crosstalk defect bounds + QSP theta=0 blindness; holds_on = positive QP poisoning, Lindblad drag, sigma_V < Delta_0, theta=0 terms. Title overstates: register §2 says opened lemmas are positivity only, no monotonic growth in braid time.

## Existing Lean owners / theorems relevant
### Directly read: ReadoutControls.lean (all `decide`/`rfl`, finite controls only)
- `MajoranaOpenEvidenceAdequacy`: topo=(1,0), andreev=(1,1); `diff_is_zero_neg_one`: readingDiff=(0,-1); `first_coord_kernel`: firstCoord diff=0, firstCoord topo=andreev=1; `second_coord_separates`: secondCoord topo=0 != 1=andreev. This is the entire ABS-indistinguishability content in this file: a declared integer pair split, no device/ABS model.
- `MajoranaOpenLindbladTransferEnvelope`: f(T)=4+T^3 vs 3T^2; `envelope_at_one` 5>3, `envelope_at_two` 12=12, `envelope_at_three` 31>27, `envelope_positive`, `defect_zero_below_envelope`. Differences 2,0,4 — not monotone, not a poisoning bound.
- `TetronFourModeCounts`: modeCount=channelCount=4, islandCount=1; counts/eulerChar=1/bettiArithmetic=0/cornerParity/fourNeTwo. Arithmetic only.
- `MajoranaCosetWeightImport`: coset=[1,6,10,13], weights [1,2,2,3], min_weight_one, kernel=[0,7,11,12] (16-label enumeration; NP-hard is namespace comment/import, not theorem).
- `MajoranaLegacyCarrierRetraction`: d0=id, d1=0; all_cocycle/all_exact/no_closed/window_no_closed. Trivial control.

### Register-supplied owners (not re-read; verify before building on)
- `ExactWitnesses.lean` §3: `kernel_blocks_linear_decoder` (M rho_topo = M rho_abs => every D∘M agrees), `augmented_probe_separates` (P differs => (M,P) differs). Register: this + (1,0)/(1,1) split is ALL the Anderson/ABS indistinguishability in opened files; "None of these certify or refute a laboratory Andreev state."
- `Core.lean`: `disorder_gap_degradation_lower_bound` (delta_0 - sigma_v > 0 when delta_0 > sigma_v — subtraction positivity, no ratio/threshold); `transfer_defect_lower_bound_pos` (gamma_qp * braid_time > 0, both positive); `non_markovian_transfer_defect_pos` (coupling_alpha * braid_time > 0); `sub_ohmic_exponent_shift` (p_sub+2 > p_ohm+2 when p_sub>p_ohm); `multiterminal_crosstalk_channels_pos` (M(M-1)/2 > 0, M>=4); `f2_weight_l1_l2_coincide` (rfl).
- `ReadoutObstructions.lean` (QC-H1-01/02 core): `kitaev_ring_equal_sq_all_L`, `kitaev_ring_parity_product_separates_all_L` (+1/-1), `kitaev_ring_3_gap_closing_pfaffian_zero`, `torus_syndrome_detector_inadequate`, `torus_no_syndrome_only_decoder`, `qsp_zero_theta_phase_blind` (qspResponse f theta phi = theta * f phi).
- `QcLimitsSchedules.lean` + register §3 `ClearedCarrier`: residual=Delta_0-sigma_V, left=residual^L*(gamma_den*tau_den), right=(gamma_num*tau_num)*Delta_0^L; `exposure_dominated` iff residual>0, Delta_0>0, gamma_den*tau_den>0, left<=right. Cleared pairs quarter (4,8) true, sixteenth (16,8) false. Sufficient comparison on declared integers; SNR predicate line=1 is a schedule term, "not a measured nanowire threshold". Not necessary for every error model.
- Python `finite_readout.py`: `algebraic_parity_or_refuse` (Pfaffian products only after positive-int bulk-gap witness + twist in {+1,-1}; else MissingReadoutTerm naming nonlocal_bulk_gap/boundary_twist; gap magnitude not read as sigma_V/Delta_0); `m_r6_bridge_or_refuse` (None slots named; three non-None placeholders still raise MissingReadoutTerm(("bridge_lemma",))).

## Proved vs empirical
Proved (finite, declared Terms only): Pfaffian twist separation all L>=2; torus syndrome blindness/no syndrome-only decoder; coordinate kernel split (1,0)/(1,1); kernel-blocks-decoder / augmented-probe separation as abstract congruences; positivity of delta_0-sigma_v, gamma_qp*tau, alpha*tau under positivity hypotheses; cleared-integer exposure comparison.
NOT proved / empirical-absent: any device Hamiltonian/bath/disorder instance; sigma_V/Delta_0, gamma_qp*tau_braid, or loop-SNR cease-point (register: "No opened file derives" any of the three; "That cease-point is an open obligation"); ABS density, noise PSD, correlated (non-IID) poisoning statistics; boundary-twist implementation + relative parity resolution with uncertainty; two-loop correlator SNR above ABS-confusion threshold; carrier identification; exponential logical-error suppression vs L. No laboratory record exists in packet.

## Atlas packet availability
Present (per README/register pointers): 005_majorana README/paper.md/paper_claim_ledger.md/majorana_research_dag.{md,json}/inventory/audit, code/python/omega_engine_majorana + tests, readout_replay.py/.rs, lean4/ paper copies; parent qc_limits DAG md+json, hypothesis register; 007_quantum_computing/code/qc_computation.py + tests (evaluate_nodes assigns OPEN for QC-H1-03 only on exact missing-tuples; ledger rows QC-H1-03-slots/-bridge).
Absent: filled M-R6 record (three slots empty), bridge lemma, device data packet, cease-point derivation. Placeholders explicitly do not count.

## Exact residual obligation (QC-H1-03)
Discharge = supply, in one checked record: (1) device Term — named nanowire/tetron Hamiltonian + environment (bath PSD incl. sub-Ohmic/1/f component, gamma_qp with correlation structure, disorder distribution sigma_V, measured gap/ABS density) implementing BOTH boundary conditions with relative ground-state parity resolved at stated uncertainty; (2) readout Term — simultaneous non-local boundary-twist / two-loop parity correlator (not face syndrome, not local conductance peak) with SNR quantified against the disorder-ABS confusion threshold on those same Terms; (3) carrier Term — identification of device DOF with declared finite carrier; PLUS the bridge lemma mapping that filled record to a bound on an InAs-Al wire (register minimal missing bridge), including derived cease-point values/inequality in sigma_V/Delta_0, gamma_qp*tau_braid, loop SNR. Until then QC-H1-03/MAJ-12/MAJ-13 stay OPEN and no hardware verdict (either direction) is supported. Falsifier/gate (QC-H1-GATE/MAJ-14) additionally needs exponential logical-error suppression vs wire length in the same record.
