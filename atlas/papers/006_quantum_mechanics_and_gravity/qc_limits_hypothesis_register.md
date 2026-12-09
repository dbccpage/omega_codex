# Hypothesis register: Majorana readout, FTQC accounts, and classical targets

**AuthorityEffect: None.** Nothing below is a proof of a hardware impossibility, of `P = NP`, or of `P ≠ NP`. Each arithmetic bound holds only on the carriers named with it. A sufficient comparison is not written as a necessary one.

Checked schedules:

- Lean 4.33.0, Init only: `fm/lean/Sciences/Physics/Quantum/Majorana/QcLimitsSchedules.lean`
- Rust, `num_rational::BigRational` through `engine_number_theory::Rational`, no `f64` in that module: `code/rust/sciences/physics/quantum_physics/majorana/qc_limits_schedule.rs`
- Sign-packet routes already implemented by `route_packet`: `code/rust/sciences/physics/quantum_physics/fermion_sign_problem/qc_target_class.rs`

## 1. Hypothesis register

### H1 — MS Majorana readout / tetron scaling as an engineering route

| Field | What is held |
| --- | --- |
| Required new terms | The three open terms in `finite_readout_program.md` (Claim M-R6): (1) a physical Hamiltonian and an environment in which both boundary conditions are implemented and the relative ground-state parity is resolved, with a stated uncertainty; (2) two loop parities, not the face syndrome alone; (3) an identification of the device degrees of freedom with the declared finite carrier. The disorder ratio, the parity-switch product, and the loop SNR in the schedule below are further arithmetic terms. They are not those three device terms. |
| Already mechanized core | Separate statements, not one result. `kitaev_ring_equal_sq_all_L` states skew-symmetry and `A² = -I` (diagonal image `-1`, off-diagonal `0`) for both pairings and both twists `s ∈ {+1,-1}`, for every `m`. `kitaev_ring_parity_product_separates_all_L` states the on-site Pfaffian product is `+1` and the intersite product is `-1`. `kitaev_ring_3_gap_closing_pfaffian_zero` states the scaled 3-site Pfaffian at `(1,1,-2,1)` is `0`, and the two scaled products `64` and `-64`. `torus_syndrome_detector_inadequate` states that `zeroE8` and `col0LoopE8` both have `d1 = 0`, distinct loop pairs, and the column loop is not a coboundary. `torus_no_syndrome_only_decoder` states no function of `d1` alone recovers `loops` on every closed record. `nontrivial_closed_min_weight_two` is the weight-2 enumeration on that 8-edge carrier. `repair_radius_zero` is the separate arithmetic identity `(2 - 1) / 2 = 0` and does not mention that carrier. `f2_weight_l1_l2_coincide` is `rfl` of one fold with itself. `qsp_zero_theta_phase_blind` states `qspResponse f 0 phi1 = qspResponse f 0 phi2` for `qspResponse f theta phi = theta * f phi`. `kernel_blocks_linear_decoder` states that equal measurements stay equal after any function of the measurement. `augmented_probe_separates` states that a probe which differs makes the paired readout differ. `first_coord_kernel` and `second_coord_separates` are the coordinate split of the two declared pairs `(1,0)` and `(1,1)`. `disorder_gap_degradation_lower_bound` states `delta_0 - sigma_v > 0` when `delta_0 > sigma_v`. `transfer_defect_lower_bound_pos` states `gamma_qp * braid_time > 0` when both factors are positive. `multiterminal_crosstalk_channels_pos` states `M * (M - 1) / 2 > 0` for `M ≥ 4`. `sub_ohmic_exponent_shift` states `p_sub + 2 > p_ohm + 2` when `p_sub > p_ohm`. |
| Minimal missing bridge | A lemma that would take a filled M-R6 record (device Hamiltonian, bath spectrum, two-loop correlator, carrier identification) and return a bound on an InAs–Al wire. No such lemma is in the files opened here. The new predicate `h1SufficientStop` does not fill M-R6. |
| Falsifying experiment | Node `QC-H1-GATE` / `MAJ-14`: a laboratory record, on stated device terms, in which the two loop parities separate the boundary twists and the logical error falls as wire length grows. That record is not computed here. On the arithmetic schedule, `h1SufficientStop quarter = true` and `h1SufficientStop sixteenth = false`: exposure `1/4` meets `(1/2)^3`, and exposure `1/16` does not. |

The schedule does not state a universal ratio at which topological protection ceases. For these carriers, with `Δ₀ > 0`, `Δ₀ > σ_V`, and `γ_den * τ_den > 0`,

\[
(\Delta_0 - \sigma_V)^L \cdot \gamma_{\mathrm{den}} \cdot \tau_{\mathrm{den}} \le \gamma_{\mathrm{num}} \cdot \tau_{\mathrm{num}} \cdot \Delta_0^L
\]

is sufficient for `expDominatedByExposure`. It is not necessary for every other error model. `noPositiveResidual` (`Δ₀ = 0` or `Δ₀ ≤ σ_V`) is a different predicate: on `closedGap` it is true, the SNR line is false, exposure domination is false, and `h1SufficientStop` is true. `snrNotAboveDeclaredLine` (`snr_den = 0` or `snr_num ≤ snr_den`) is a third predicate: on `lowSnr` it is true, the residual predicate is false, the exposure denominators stay positive, exposure domination is false, and `h1SufficientStop` is true. A zero `gammaDen`, a zero `tauDen`, and `length = 0` on the quarter integers are not exposure domination. A zero `snrDen` trips the SNR line. The declared SNR line is `1`. It is not a measured nanowire threshold.

`finite_readout_program.md` says the prose reading of those pairings is that the positive single-particle energies are `L` copies of `1`. That sentence is in the note. It is not the statement of `kitaev_ring_parity_product_separates_all_L`.

The Anderson / ABS game already written, and only on its types, is: if `M rho_topo = M rho_abs` then every `D ∘ M` agrees (`kernel_blocks_linear_decoder`); if a probe `P` differs, the pair `(M, P)` differs (`augmented_probe_separates`); on the two declared pairs, the first coordinate of the difference is `0` and the second is not (`first_coord_kernel`, `second_coord_separates`). That does not certify or refute a laboratory Andreev state.

### H2 — Fault-tolerant scale to a named circuit

| Field | What is held |
| --- | --- |
| Required new terms | Terms that are not the positivity lemmas above: an independence or finite-correlation hypothesis for the noise; a bound relating decoder throughput `B_dec` to one logical cycle; an ancilla or magic-state supply term; a finite observer resolution tied to cooling power and control bandwidth. `magic_state_punctures_octahedron` states `blochL1NormScaled MagicTState > 1000` where the stabilizer value is `1000`. It does not state a distillation overhead in physical qubits. |
| Already mechanized core | The positivity lemmas listed under H1. `repair_radius_zero` is the arithmetic identity `(2 - 1) / 2 = 0`. It does not name a carrier. `repair_capacity_t` / `repair_capacity_bound` in `repair_limit.rs`, `t = floor((d-1)/2)`. `QcLimitsSchedules.repairSlots` is that same `Nat` division: `0` on `d2Burst` and `15` on `d31Idle`. It is not a new distance theorem. The opened `lp_dual.rs` tests report duality gap `0` and a matching coset weight on the 3×4 column, row, and coboundary they build, and on the 6×6 column they build with budget `16`. |
| Minimal missing bridge | A law, outside finite unitary arithmetic, that would turn an engineering account into a no-scalability theorem. The account below is not that law. |
| Falsifying experiment | Node `QC-H2-GATE`: a reproduced logical-error comparison at distances `7`, `15`, and `31` with the decoder energy and the burst count included in the same record. This file does not run that experiment. `h2SufficientStop d31Idle = false` and `h2SufficientStop d7Heavy = true`. `h2SufficientStop coolShort = true` because the cooling margin is negative and the decoder margin is not. |

On an `H2Account` the sufficient stop is

\[
B_{\mathrm{dec}}\cdot\lfloor(d-1)/2\rfloor - (N \cdot d)\cdot(\lambda_{\mathrm{burst}}\cdot\mathrm{depth}) < 0
\]

or

\[
P_{\mathrm{cool}} - N\cdot\mathrm{depth} < 0.
\]

Either disjunct can fail while the other holds: on `coolShort`, `coolingMargin = -19` and `decoderMargin = 1500`. On `d2Burst` the decoder margin is `-8` with `repairSlots = 0`; on `d2Idle` the decoder margin is `0` with the same slot count, and `h2SufficientStop d2Idle = false` because the stop is strict `< 0`. A positive burst count is not interchangeable with a zero burst count on these two accounts. Neither comparison is claimed for every `(N, d, λ)`. The Rust margin is a `Rational`. A slot count that does not convert is `None`, and the stop is `None` rather than a bool.

### H3a — What a polynomial claim would still have to clear

| Field | What is held |
| --- | --- |
| Required new terms | The node `QC-H3A-01` names relativization, natural proofs, and algebrization and is `OPEN`. Its evidence path includes `F2WitnessTrichotomy.lean`. The opened header of that file describes an F2 separator / gauge / syndrome trichotomy (`separator_sound`, `classify`, chain law). It does not state Baker–Gill–Solovay, Razborov–Rudich, or Aaronson–Wigderson. Those three barriers are not discharged here. |
| Already mechanized core | `odd_parity_cut_weak_duality` is weak duality for one cleared odd-cut packing: from the cut inequalities and the edge inequalities it concludes `Dw * sum y ≤ Dy * sum w`. `TFQ-1157` states the Berlekamp–McEliece–van Tilborg 1978 coset-weight claim as an imported assumption and says no reduction is formalized; the 2×4 enumeration is one matrix. `candidate_gauge_is_upper_bound` is `rfl` of the weight of one gauge candidate. The `lp_dual.rs` tests cited under H2 show gap `0` on those grids. They do not exhibit a positive integrality gap on a general graph. |
| Minimal missing bridge | A polynomial-time procedure that, on every binary matrix it claims, returns a coset weight the existing verifier accepts, together with an explicit account of the three barriers. Total unimodularity of one matrix family is a sufficient integrality condition for some LPs. It is not shown here to be necessary, and it is not shown here to be forbidden. |
| Falsifying experiment / counterexample | Node `QC-H3A-GATE`. On `(true, false, false)`, `certificateHolds 1 true` is true. After flipping the first bit it is false. The claim `(1, false)` fails on that same unflipped plant (weight matches, parity does not) and fails on `(true, true, false)` (parity matches, weight does not). `evenWeight` is true on `(false, false)` and on `(true, true)`, and false on `(true, false)`. A solver that survived a declared kill suite would still not, by itself, be a relativizing or non-natural proof. |

### H3b — Classical targets without a `P = NP` claim

| Field | What is held |
| --- | --- |
| Required new terms | A separate classification term for each family: sign-free meron or attractive auxiliary-field structure; a frustrated or clamped-nuclei family; a factoring or discrete-log family. Failure of a quantum device on one family does not move another family into `P`. |
| Already mechanized core | `route_packet` checks validity, then disjoint supports, then a positive closure defect, then zero residual or an involution witness. On the packets in `qc_target_class`, non-disjoint defect `0` is `ExactRepair`, non-disjoint defect `1` is `OpenSignObstruction`, and both disjoint packets are `SplitBrainRefusal`. That shared disjoint route is not `OpenSignObstruction`. A positive closure defect is not sufficient for every packet to leave the disjoint branch. `audit_kitaev_chain_majorana` refuses `L < 2`, and `bond_list_flag_matches_sets` returns that same error at `L = 0` and `L = 1`. On `L = 2` the wrapper is `Ok(true)`, and a separate recomputation checks that `is_boundary_isolated` equals the test that each unpaired mode is absent from `bulk_bonded_modes`. That flag is the bond-list partition in that function. It is not M-R6 and it is not `h1SufficientStop`. The Hubbard fixture rows labeled `frustrated_2x3_repulsive_doped` and `frustrated_3x3_repulsive_doped` store `average_sign` `"1"`, `negative_fields_count` `0`, and `attractive_square_root_protected` `false`. In `evaluate_hubbard_determinants`, that last flag is `all_attractive_protected && attractive`, so the `false` value on those rows follows the `attractive = false` input. Those rows are not a negative-weight witness. `005_majorana/README.md` states a QMA-hardness fence for clamped-nuclei continuum Coulomb Hamiltonians with promise gap `b - a ≥ 1`, citing two external pdfs. That sentence is the note's fence. It is not a theorem of `QcLimitsSchedules.lean`. |
| Minimal missing bridge | A classical polynomial algorithm for integer factoring, or a proved sign obstruction for a named Hamiltonian outside the packets above. Neither is computed here. Shor's algorithm failing, or a quantum device failing, would not by itself put factoring in `P` and would not by itself decide `P` versus `NP`. |
| Falsifying experiment | Node `QC-H3B-02`. A classical factoring record whose cost is polynomial would change the factoring cell below. A mask set whose computed `negative_fields_count` is positive would be a different cell from the fixture rows above. Neither record is produced here. |

## 2. Decision matrix

Cells say what the opened checks decide. They do not identify the three columns.

| Observable | Quantum record succeeds | Quantum record fails, and no `P = NP` claim | A `P = NP` claim is also in play |
| --- | --- | --- | --- |
| Two-loop Majorana parity versus length | Would falsify H1 only as an empirical record on M-R6 (`QC-H1-GATE`, `MAJ-14`). Not computed. | The finite Pfaffian and syndrome statements stay on their carriers. `h1SufficientStop` can be false (`sixteenth`) or true (`quarter`) without a device theorem. | Not implied. The schedule does not mention SAT. |
| Logical error at `d = 7, 15, 31` | Would falsify H2 only as that measured curve (`QC-H2-GATE`). Not computed. | `d31Idle` does not trip the account; `d7Heavy` does. The account is not a threshold theorem. | Not implied. Decoder margin is not a SAT solver. |
| Odd-cut LP on the tested grids | Not a quantum-hardware result. | Gap `0` on the 3×4 and 6×6 instances named above. | A gap of `0` on those instances is not an extended formulation for every binary code. |
| One 3-bit parity plant | Not a quantum result. | One stale certificate fails one flip; even weight survives a double flip. | This plant is not 3-SAT and not a polynomial-time decision of `P` versus `NP`. |
| `route_packet` defect | Not a quantum-hardware result. | Defect moves the non-disjoint route and does not move the disjoint route. | Routing one packet is not NP-hardness and not its negation. |
| Factoring / discrete log | A BQP implementation would not decide `P` versus `NP`. | Classical failure at one size does not prove RSA safe for every modulus. No sieve improvement is computed. | A polynomial classical factoring algorithm would put that language in `P`. It would still not, by itself, be a proof about every NP language unless a reduction in that direction is supplied. None is supplied here. |
| Fixture Hubbard rows named above | Not a quantum simulation certificate. | `average_sign` is `"1"` and the negative-field count is `0` on those stored rows, including the two `frustrated_*` labels. | Those rows do not show the Troyer–Wiese obstruction and do not show `P = NP`. |

## 3. Executable queue

Node ids below occur in `qc_limits_and_classical_solvers_dag.json` or `005_majorana/majorana_research_dag.json`. No other id is used. There is no node in those files whose title is an Anderson ABS protocol or a `d = 15` logical-error table; those obligations stay on `QC-H1-03`, `MAJ-12`, `MAJ-13`, and `QC-H2-GATE`.

| Node | Executable comparison | What would falsify the reading of that comparison |
| --- | --- | --- |
| `QC-H1-01`, `MAJ-04` | Not re-proved. The Pfaffian and `A²` theorems stay in `ReadoutObstructions.lean`. | A carrier inside those theorems' quantifiers (`m : Nat`, both twists) on which the stated products or the stated square fail. |
| `QC-H1-02`, `MAJ-05`, `MAJ-06` | Not re-proved. The weight-2 enumeration stays on the 8-edge carrier. `repair_radius_zero` is `(2 - 1) / 2 = 0` and does not mention that carrier. | A closed record on that same carrier whose class is a function of `d1` alone, or a nontrivial closed weight below `2`. |
| `QC-H1-03`, `MAJ-12`, `MAJ-13` | `h1SufficientStop closedGap = true` with only `noPositiveResidual` true. `h1SufficientStop lowSnr = true` with only `snrNotAboveDeclaredLine` true. | Filling M-R6 with a measured Hamiltonian, bath, two-loop correlator, and carrier map. The inequalities do not accept or reject that record. |
| `QC-H1-GATE`, `MAJ-14` | `leftCleared quarter ≤ rightCleared quarter` with positive gap, and the sixteenth cleared pair goes the other way. `h1SufficientStop quarter = true`. `h1SufficientStop sixteenth = false`. | The laboratory length record in the H1 row. Also any schedule in the same definition whose cleared comparison disagrees with a claimed universal ratio. |
| `QC-H2-02` | `repairSlots d2Burst = 0`, `decoderMargin d2Burst = -8`, `decoderMargin d2Idle = 0`, and `h2SufficientStop d2Idle = false`. | An account in this definition with positive burst and zero burst and equal margins. Not a proof that every correlated bath violates a named threshold theorem. |
| `QC-H2-03` | `coolingMargin coolShort = -19` and `decoderMargin coolShort = 1500`. `h2SufficientStop coolShort = true`. | An identification of `P_cool` and `N * depth` with a measured cryostat. Not provided. |
| `QC-H2-GATE` | `repairSlots d31Idle = 15`. `h2SufficientStop d31Idle = false`. `h2SufficientStop d7Heavy = true`. | The `d = 7 → 15 → 31` record. `d = 15` is not a separate node and is not a computed account. |
| `QC-H3A-01` | No barrier proof is run. The opened trichotomy file is the F2 classifier described above. | A formalized evasion or a formalized obstruction of one named barrier, which this repository slice does not contain. |
| `QC-H3A-02` | Existing `lp_dual` tests (not re-run as a new lemma) report gap `0` on the grids named above. | A general-graph positive gap is not in those tests. Finding one would be a new instance, not a reading of these schedules. |
| `QC-H3A-GATE` | `certificateHolds 1 true` is true on `(true, false, false)` and false after one flip. The two conjunct-split rows fail. `evenWeight` is true on `(false, false)` and `(true, true)`, and false on `(true, false)`. | A verifier that accepts the stale certificate on the flipped plant, or a claim that every mutation of every predicate fails. |
| `QC-H3B-01` | `route_packet` terminals in `qc_target_class`: `ExactRepair`, `OpenSignObstruction`, and `SplitBrainRefusal` on the four packets named above. The Hubbard fixture numbers are the stored rows, not a new determinant. | A packet on which a positive defect changes the disjoint route, inside this `route_packet` order. Or a mask set with a positive negative-field count. |
| `QC-H3B-02` | No factoring witness is executed. | A checked polynomial factoring record, or a checked sub-exponential sieve improvement. Absent. |
| `QC-SYNTH-01` | The H1 stop, the H2 stop, and the parity plant are three comparisons. `h1_sufficient_stop(sixteenth)` is false. `h2_sufficient_stop(d7_heavy)` is `Some(true)`. | Collapsing those columns into one verdict. |

## 4. Commands that check the schedules

From the repository root, after the toolchain and the Rust workspace are the ones already pinned:

- `elan run leanprover/lean4:v4.33.0 lean -DwarningAsError=true fm/lean/Sciences/Physics/Quantum/Majorana/QcLimitsSchedules.lean`
- `cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_majorana --lib qc_limits_schedule`
- `cargo test --offline --manifest-path code/rust/Cargo.toml -p tfqm_fsp --lib qc_target_class`

Those commands check the comparisons in the named files. They do not check a device, a fault-tolerance theorem, or `P` versus `NP`.
