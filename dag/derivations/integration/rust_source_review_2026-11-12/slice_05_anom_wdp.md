# Slice 05_anom_wdp: legacy crate `omega_wdp`

- Source: `anomalon/omega_engine/crates_rs/omega_wdp/src` at revision cdbd787a9f (read-only). No files from the TFQM repo are in this slice.
- File list: 173 files, 87,249 lines.
- Read status: 26 of 173 files read in full (12,854 of 87,249 lines). 147 files (74,395 lines) were NOT read; they are listed under "Not read" and carry no verdict. Verdicts for the 26: PORT-NOW 8, FILLS-GAP 5, REFERENCE 5, SKIP 6, SUSPECT 2.
- Paths below are relative to `omega_wdp/src`.

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| lib.rs | Module map and two end-to-end smoke tests (triangle Φ₁ = 3, Betti (1,1), Cabello flag, W10–W18 fixtures) | Exact (BigRational) | none (index only) | SKIP (crate root) | Doc lines 11–16 say the crate re-implements no engine mathematics: Φ₁, Γ₂, coboundaries, Betti and rank live in `omega_functional`, `omega_homology`, `linear_algebra`, `omega_solvers`, `omega_holonomy`. Most modules here are wrappers. Tests check computed values, not literals. |
| types.rs | `AuthorityEffect` one-variant enum; SHA-256 and Blake3 hex digests | n/a | none | SKIP (plumbing) | Test at 99–108 asserts `Ok(1).is_ok()` and `Err(..).is_err()` on literals, under a header "Mutation Accounting: killed=6". SUSPECT as a test: it checks nothing in the file. The same template appears in about 50 files of this crate. |
| difference.rs | Same/Different on strings; presentation map fibers, blind spots (fibers of size ≥ 2), separability; query decision delegated to `omega_category_theory::finite_report_query` | Exact (string equality) | `wdp/core.py`, `wdp/sameness_and_refinement.py`; Lean `WitnessedDifference/Difference.lean`, `PrimitiveDifference.lean` | REFERENCE | Small and correct. The decoder-or-collision decision is in another crate. Lines 172–256 are a generated "BoundaryRecord" template with no mathematics (see note on templates below). |
| cochains.rs | Named finite 2-complex; edge-keyed rational cochains; exact potential for an exact 1-cochain by rank test `c ∈ im(d0)` | Exact (BigRational) | `wdp/cochains.py` (d0, d1, d2, nilpotence); DAG cochain nodes; Lean `CochainTransport.lean` | PORT-NOW (`wdp/cochains.py`), partial | The Rust owns only the carrier and `solve_potential`; d0/d1 and `d1 d0 = 0` come from `omega_homology::graph_carrier`, Φ₁ from `omega_solvers::solver_lp_phi1_quotient`. The Python has `d2_matrix` and `d1_operator_norm_1to1`, which this file does not. Tests are real: triangle (1,1,−2) gives Φ₁ = 0, (1,1,1) gives 3, potential replayed edge by edge, disconnected carrier pinned values. Test line 594–595 asserts `q(0) == q(0)` (a literal against itself) for "gamma2_unfilled". |
| obstruction.rs | Weighted L1 distance of a 1-cochain to im(d0) with primal potential, residual and dual circulation; certificate re-verified before return | Exact (BigRational) | `wdp/obstruction.py` (`exact_quotient_l1`, `verify_quotient_certificate`); `po/dual_certifier.py`; Lean `ProjectionObstruction/DualWitness` | PORT-NOW (`wdp/obstruction.py`) | The LP itself is `omega_solvers::solver_lp_exact_simplex::solve_weighted_l1_projection`; the verifier is `omega_functional::phi1::Phi1Functional::verify_exact_certificate`. Port those two with it or the file is a shell. Missing cochain entries default to 0 (lines 143–147, 307), silently. Tests: exact case 0, 3-cycle 3 with dual all 1, weighted chord 2. Real checks. |
| amplitude_bridge.rs | Transport u^a with u = (3+4i)/5 on an oriented graph; path amplitude and holonomy; gauge conjugation; common-phase test for amplitude pairs; readouts N(z₁+z₂) and its square; square-root test in Q(i); (3+4i)^n mod 5 | Exact (Gaussian rationals over BigRational; i64 exponents with overflow checks) | `wdp/quantum_supplements/amplitude_bridge.py`; Lean `WitnessedDifference/AmplitudeBridge.lean` | PORT-NOW (`quantum_supplements/amplitude_bridge.py`) | The Rust and the Python do not compute the same things. Python `quad_readout` is Σ|zᵢ|² (no interference); Rust `readout_quadratic` is N(z₁+z₂) (line 413). Python checks q² ≠ 20; Rust tests whether (1+Re u)/2 = 4/5 is a rational square (line 449). Python holonomy adds three fractions; Rust multiplies phases. The Rust is the fuller statement. "u^n ≠ 1 for all n ≥ 1" (line 515) rests on (3+4i)² ≡ 3+4i mod 5; the function evaluates one n at a time and the for-all is the doc's argument, which is correct. No tests in this file. |
| connection.rs | U(1) connection with unit Gaussian-rational phases; gauge transform; row-sum bound on the difference of two connection Laplacians and the doubled gap-shrinkage bound | Exact (BigRational) | Lean `ProjectionObstruction/GaugeRigidity`, `OperatorNorm`; `wdp/chapters/ch05_quantum_carriers.py` | REFERENCE | Holonomy and Laplacian are `omega_holonomy`. The bound uses \|Re\|+\|Im\| ≥ modulus and max row sum ≥ spectral norm for Hermitian H: sound, and stated as conditional on a caller-supplied gap (lines 40–42). Tests check holonomy 3/5+4/5i is gauge invariant and validation refusals. |
| fenchel_duality.rs | Labels each edge saturated or not from the dual circulation of the Φ₁ LP | Exact | `wdp/standalone_calculi/dual_witness_lps.py`; Lean `DualWitness` | SKIP (wrapper; duplicate of obstruction.rs through a second solver entry) | Line 121–122: an edge with ψ_e strictly inside capacity and an edge with zero residual are both called `GaugeInactive`; the status is read from ψ only, not from the residual, so the doc "residual > 0, psi = c" (line 29) is not what is checked. `WeightedComplex::new` panics on bad input (lines 74–81). |
| po000_projection_obstruction.rs | Wraps `omega_functional::projection_leakage::evaluate_projection_leakage`; shape check | Exact | `po/core.py`; Lean `ProjectionObstruction.lean` | SKIP (wrapper) | No mathematics here. `verify` is recompute-and-compare. Test checks only matrix shapes. The leakage computation to port is in `omega_functional`. |
| genesis_construction.rs | Replays an event history from the literal `<>` through `omega_ooutwire_primitives::admission::step`, cross-checks a second (dedup) model at every prefix, then reads admitted instances as simplices and asks `omega_homology` for Betti numbers | Exact (integers) | `wdp/genesis_bridges/genesis_construction.py` (alias of `vacuum_inscription.deterministic_replay`); Lean `WitnessedDifference/Beginning.lean` | PORT-NOW (`genesis_bridges/genesis_construction.py`), depends on other crates | The admission step and the homology are in other crates. This file is the replay loop and the refusals (rules or requirements present → no incidence reading, line 243). No tests in the file except the literal template at 348–357. |
| examples/balance_preserving_edits.rs | Prints JSON for seven fixed edit cases (add term, add/remove assertion, identify, fill) with a preserved/obstructed verdict from `genesis_balance_transition` | Exact (BigInt) | `wdp/standalone_calculi/balance_edits.py`; Lean `BalancePreservingEdits.lean` | SKIP (example driver) | The Python `cycle_add_balanced` only tests `cycle_sum == 0`; the real computation is in `genesis_balance_transition.rs`. |
| guarded_chain_transport.rs | For n ≤ 4 start/finish pairs under a capacity: enumerates the event cell complex and the task cell complex (ordered partitions with block size ≤ capacity), builds integer chain maps p, i and a homotopy H by filling cycles in acyclic carriers, checks the chain-equivalence identities, and transports a sphere cycle/cocycle pair when capacity = n − 1 | Exact (i64 chains, checked overflow; i128 pairing) | DAG TFQ-0639 (Gb14 guarded chain transport), TFQ-0641 (schedule topology), DER-57; `wdp/genesis_bridges/guarded_chain.py`, `schedule_topology.py` | FILLS-GAP (TFQ-0639, TFQ-0641, DER-57) | The Python `guarded_chain.py` only computes (v1+v2)−v2. This file is the real construction, but boundaries, contractions and `verify_chain_equivalence` are in `omega_homology` (`permutohedral`, `integral_chain_equivalence`, `finite_poset`). `verify_transport` re-enumerates cells and never calls the constructor (lines 899–910). Line 947 sets `projection_inclusion_is_identity: true` as a literal; it is justified only if `verify_chain_equivalence` checks p∘i − id = ∂K + K∂ and K = 0 is enforced at 913–921. Check that in `omega_homology` before relying on it. Line 946 `checked_matrix_identities: 4 * degrees` is a formula, not a count of checks run. No tests in this file. |
| guarded_chain_transport/sparse.rs | The same p, i, H computed column by column on request, with caches and limits; a checker that a supplied chain b has ∂b = z and ∂z = 0 | Exact (i64 chains) | DAG TFQ-0665 (Sc18 sparse chain transport), DER-48; `wdp/standalone_calculi/sparse_chain.py` | FILLS-GAP (TFQ-0665), loosely | The Python `sparse_chain.py` is a geometric-sum formula and DER-48 is about L1/L∞ operator norm bounds; neither is what this file computes. The match is by name only. Doc line 103: "Only MinimumSweepV2 has the stated polynomial basis-image support bound" is a claim about `omega_homology::permutohedral`, not checked here. No tests in this file. |
| distinct_image_completion.rs | Given source image R, repair image B and observer kernel K in Qⁿ: the dimensions of R∩K, K∩B, T = R∩K∩B; the least number of added observer rows for four targets (raw dim(R∩K); quotient dim K − dim(K∩B); joint dim K − dim(K∩B) + dim T; realizable quotient dim(R∩K) − dim T); rows attaining each; a checker; least-cost row subset from a shelf of ≤ 16 by exhaustive search | Exact (BigRational) | DAG TFQ-0666 (Sc19 distinct image completion kernel defect), TFQ-0571 (sharp observer completion); `wdp/standalone_calculi/distinct_image.py`; `wdp/observer_completion.py`; Lean `WitnessedDifference/ComponentCompletion.lean` area | PORT-NOW (`standalone_calculi/distinct_image.py`) | The mathematics is in this file; only rref, kernel, image, inverse come from `linear_algebra::exact_field::elimination`. I rederived the four counts by hand and the joint construction (lines 391–399): they are right. The Python `quotient_row_kernel_defect` returns `len(rows)`, which is not a kernel defect. `check_completion` verifies sufficiency and a rank-`sharp` lower certificate; that the count is a minimum rests on the lower-certificate rule being a correct lower bound, which is argued in the doc, not proved in code. No tests in this file. |
| empirical_repair.rs | Least minimax L1 move of observed context frequencies to a compatible (non-signalling-consistent) family, by exact LP with dual replay; iid sampling tolerances per context pair | Exact (BigRational) | DAG TFQ-0667 (Sc20 empirical repair integer primal-dual duality); `wdp/standalone_calculi/empirical_repair.py`; Lean `ComponentRepair.lean` | FILLS-GAP (TFQ-0667) | The LP builder is `omega_finite_probability::marginal_compatibility::repair_program`, the solver `omega_solvers::solver_lp_standard_form`. Tests are real: three one-measurement contexts with outcomes 0,1,2 give radius 4/3 and repaired 1/3 each; forged radius and zeroed dual are rejected; PR-box table has radius 0. The sampling bound test (400 trials, radius 1/10 → failure ≤ 1/2) depends on a formula in the other crate. |
| relational_retention.rs | Builds a labelled branching transition system with reports; requires the report comparison to be an equivalence; returns the bisimulation quotient and reachability classification | Exact (finite sets) | DAG DER-35, TFQ-0668 (Sc21 strong bisimulation); `wdp/standalone_calculi/relational_retention.py`; Lean `RetentionAndRefusal.lean` | SKIP (wrapper) | Bisimulation and succession classification are `omega_category_theory::finite_relational`. This file validates inputs. Tests: fork a→b, a→c gives blocks [0,1,1]; a non-transitive tolerance is refused. Real checks of the other crate. |
| prime_algos/finite_routing.rs | Checks a supplied cochain map between two diagnostic packets (windows equal, ω' = F₁ω, optional coordinate-inclusion shape); guards a value edit by a Γ₂ increase budget; picks a terminal label from a 3-row policy table; checks a declared fixed point of a finite next-state map | Exact (BigRational) | DAG TFQ-0674 (Sc27 finite routing stationary fixed points); `wdp/standalone_calculi/finite_routing.py`, `prime_triad_router.py` | REFERENCE | Policy and contract checking over `coda::diagnostic_routing`, `linear_algebra::finite_cochain_map`, `omega_policy::trichotomy`. The Python `fixed_point_stationary` returns its input unchanged; neither side computes a fixed point, the Rust only checks `next[state] == state` (line 213–216). No tests in the file. |
| witnessed_reasoning.rs | Checks a step-by-step proof in a finite definite Horn theory, and checks a Boolean countermodel (facts true, rules respected, goal false) | Exact (indices, booleans) | `wdp/standalone_calculi/witnessed_reasoning.py` (788 lines); Lean `HornSoundnessTransfer.lean`; Lean `WitnessedDifference` Horn files | PORT-NOW (`standalone_calculi/witnessed_reasoning.py`) | Self-contained, 115 lines of logic, no other crate needed. It checks certificates only; it does not search for a proof or a countermodel (forward chaining is not here). No tests in the file besides the template. |
| genesis_future_compression.rs | Enumerates every source-25 state with ≤ 3 terms and total count ≤ 4, applies a fixed action alphabet, and refines states by equal result mark, balance row and offers to horizon 2; a clipped report (counts capped at 2) with a decoder that recovers one capped count from the signed sum | Exact (u8 counts, BigInt sums) | DAG TFQ-0664 (Sc17 native future compression automata quotient), TFQ-0575; `wdp/standalone_calculi/future_compression.py`, `wdp/genesis_bridges/observer_future_compression.py` | FILLS-GAP (TFQ-0664) | Needs `genesis_source_execution::Source25State` (perform, is_enabled, result_mark, balance_record). The partition refinement (lines 268–319) is a bounded Moore-style refinement, written here. `decode_clipped` recovers a count only when exactly one entry is capped (line 403); with two or more it keeps the cap 2 and relies on the final consistency check to refuse. `occurrences` is always the literal 0 or 1 (lines 467, 488). No tests in the file besides the template. |
| observer_adapter_completeness.rs | Types 12 sorts, 13 partial operations and 3 relations of an observer as finite tables and pushes them through a sort-wise quotient; refuses when two elements of one fibre have different images | Exact (finite tables) | DAG DER-59, TFQ-0638 (Gb13 unique factorization); `wdp/genesis_bridges/adapter_completeness.py`; Lean `WitnessedDifference` observer-adapter files | REFERENCE (wrapper) | The descent criterion is `omega_category_theory::finite_partial_structure::descend`; port that first. Tests are real: for each of 13 operations a 3-point table with a merged fibre is refused with `OperationConflict`; a partial `Terminal` table descends to `[Some(0), None]`; a forged receipt is rejected. `verify_against` is recompute-and-compare (line 246). |
| proposal_admission_bridge.rs | Decides whether an admission decision is a function of a record (evaluation only, or evaluation+decision) and returns the decoder or the colliding pair; applies "commit only if Passed and Admit"; replays Moore-machine histories and checks a claimed final-state list | Exact (finite tables) | DAG TFQ-0626 (Gb01 proposal admission fiber constancy); `wdp/genesis_bridges/proposal_admission.py`; Lean `AdmissionReplay.lean` | REFERENCE (wrapper) | Same owner crate (`finite_partial_structure`, `finite_moore`, `finite_history_context`). No tests in the file except the literal template at 326–335. |
| gauge_classification.rs | Polyhedral gauge max\|aᵢ·x\|; passivity J(Tx) ≤ J(x) on supplied test vectors; mixed norms Σ cₑ‖ωₑ‖₂ and Σ cₑ‖ωₑ‖₁; single-cycle quotient min_w·‖Σωₑ‖₁; operator-norm column bound; edge orbits under supplied permutations by union-find; "countermodels CE1–CE5"; axioms H1–H5 | Mixed: exact BigRational, except ‖·‖₂ which is `omega_functional::observer_gauge::rational_l2_approx` (a rational approximation of a square root, lines 260–262, 407) | `gauge_selection/gs000_coord_additivity.py`, `gs001_m_compatible.py`, `gs002_so_k.py`, `gs003_observer_geometries.py`; DAG TFQ-0602, TFQ-0603, TFQ-0604, TFQ-0605; Lean `ProjectionObstruction/GaugeRigidity` | SUSPECT (target of PORT-NOW `gauge_selection/`) | Literals presented as checks: (1) `evaluate_countermodels_ce1_to_ce5` returns the literal `true` for CE2, CE3, CE5 (lines 646, 648, 652); CE1 is `2 != 4` and CE4 is `2 < 4` (lines 644, 650), which do not test an L2 norm or a concave power. (2) `CountermodelsCE1toCE5::evaluate` returns six literal `true` (lines 731–741), and its field names give CE2–CE5 different meanings from the function at 635. (3) `ObserverAxiomsH1toH5::standard` is all literal `true`, including `forces_coordinatewise_l1` (lines 670–681). (4) `solve_mixed_vector_phi21` sets `satisfies_capacity_bounds: true` and `max_divergence_l2: 0` as literals (lines 422–423), and its "dual flow" is the unnormalised circulation c on every edge (line 414); for c = (1,1) that has norm √2 > 1, so the stated capacity bound is false for the witness it returns. `vertex_count` is set to the edge count (line 420). (5) `verify_edge_uniformity_collapse` (619–626) only tests that the weights are all equal. (6) `compute_edge_orbits` does not check that the supplied permutations are automorphisms. Tests: `test_so_k_mixed_norm_duality` (900–920) and the witness in `test_order_reversal…` (886–896) build structs from literal `true` and assert them back. Sound parts worth porting: `single_cycle_quotient_rational` (337–379, real refusals, tested with value 4), `compute_operator_norm` (483–522, tested with value 2), polyhedral ball invariance on extreme points (186–197). `TransformationMonoid::new` and `ConvexPolyhedralGauge::evaluate` panic on bad shapes. |
| covering_edge_descent.rs | On a finite poset diagram of rational restriction matrices: diamond defect r_{b1,a}r_{c,b1} − r_{b2,a}r_{c,b2}; completion along declared chains; curvature K_{c,b,a} = r_{b,a}r_{c,b} − r_{c,a}; twisted coboundaries d0, d1; the identity d1 d0 s = K s; the operator identity r_{b,a}K_{d,c,b} − K_{d,c,a} + K_{d,b,a} − K_{c,b,a}r_{d,c} = 0; commutator K T − T K form; split r = r̂ + A; 2×2 link matrices over Q(ζ₈) with triangle holonomy | Exact (BigRational matrices; `Cyc8` from `omega_number_theory::cyclotomic`) | `po/covering_edge.py` (188 lines); DAG TFQ-0601 (Po001 covering edge descent), TFQ-0614; Lean `ProjectionObstruction/Presheaf`, `Curvature` | PORT-NOW (`po/covering_edge.py`) | The mathematics is in this file; it needs only a rational matrix type and `Cyc8`. I checked the two identities by expansion: d1 d0 s = (r_{b,a}r_{c,b} − r_{c,a})s_c and δ₂K = 0 both hold for any restrictions, as the doc says. Weak points: (1) `verify_tetrahedral_bianchi` (675–682) multiplies W₀₁₂W₀₂₃W₀₁₃†W₁₂₃† with W₁₂₃ based at vertex 1 and the others at vertex 0, with no transport to a common base point; for non-commuting link matrices this product need not be the identity, so the name "Bianchi identity" is stronger than the code. It returns the product and asserts nothing. (2) `verify_covering_leg_curvature` ignores `b` (569) and does not check that the two legs are covering edges. (3) `evaluate_d2_boundary` returns two expressions that are equal by the cocycle identity but does not compare them. (4) `DistinctionCollapseLedgerCED::record_collapse` is the declared formula 2m (608), not a computation. (5) Matrix ops panic through `unreachable!` on shape mismatch (129–162). No tests in the file besides the template. The doc (lines 13–14) says the Bell gluing distance stays in a Python solver outside this crate. |
| retention.rs | Finite deterministic labelled memory packet (states, inputs, update, report, report comparison); depth-k tree comparison; minimal behavioural quotient under exact report equality, or under the comparison when it is transitive; property vector (nontrivial, reversible, observable, tolerance, minimal); eight fixed two- and three-state fixtures CM1–CM8 | Exact (finite sets) | DAG DER-36, DER-39, TFQ-0541, TFQ-0669 (Sc22 retention choices); `wdp/standalone_calculi/retention_choices.py`, `wdp/chapters/ch03_symmetry_retention.py`; Lean `RetentionAndRefusal.lean`, `WitnessedDifference/BehavioralQuotient.lean` | FILLS-GAP (DER-36, DER-39, TFQ-0541) | Partition refinement and minimality are `omega_category_theory::finite_moore`; this file builds the machine and the fixtures. `compute_behavioral_quotient` refuses a non-transitive comparison (371–385) instead of closing it. `are_equivalent` symmetrises the comparison silently (155–161). Tests are real: CM4 has 1 block under tolerance and 2 under exact equality; a forged label order is rejected; a,b,c with a~b, b~c is refused. The "independence" test (688–724) checks each fixture's property bits, not that the eight fixtures realise every combination. |
| bridges.rs | Path-period difference of a closed rational 1-cochain as a one-way obstruction to homotopy; check that a declared triangle face exists and its boundary sum is zero; an 18-point, 9-block incidence parity count; Sorkin I₃ for P = (Σψ)² on three rationals; determinant of the 2×2 identity; string conversion to a HoTT path record | Exact (BigRational, integers) | `wdp/genesis_bridges/foundational_bridges.py`; Lean `WitnessedDifference/CabelloParity.lean`, `ContextParityCertificates.lean`; DAG IMG-01 | SUSPECT (Cabello part); the rest REFERENCE | (1) `verify_cabello_18ray_parity` (364–405): the doc at 348–351 says it "exhibits 18 unnormalized rays" in R⁴ in 9 orthogonal tetrads. No vectors appear and no orthogonality is computed. The function counts an index table: 9 blocks of 4, each index in exactly 2 blocks, 9 odd. I checked the table: each of 0..17 does occur twice. Whether this table is the incidence of Cabello's actual rays is not checked. `total_ray_parity` (392) is 36 mod 2, always 0. (2) `verify_sorkin_i3_cancellation` (410–427) evaluates an algebraic identity that is zero for every input; it uses real ψ and (Σψ)², not complex amplitudes. (3) `AlgebraicNonFactorableWitness::bell_basis` (439–448) is det of the identity matrix, a literal. Sound and careful: `evaluate_path_homotopy` refuses a non-closed cochain (236–252), reports `None` when the period is zero, and says so in the doc; `verify_kan_horn_filling` does not let a zero defect stand in for a missing face (338). Tests check those behaviours for real. `IdentityPathWitness` is string bookkeeping only (doc line 49–50 says so). |
| presheaf.rs | Glues local string-valued reports over a finite cover of a finite set when they agree on overlaps, else returns the first disagreeing point; function restriction; verifiers that recompute; pass-through to `omega_category_theory::finite_report_descent` for general presheaves | Exact (finite sets and strings) | DAG DER-43, TFQ-0678 (Sc31 observer descent sheaf separated gluing), TFQ-0588; `wdp/standalone_calculi/observer_descent.py`, `wdp/chapters/ch11_intersubjective_descent.py`; Lean `WitnessedDifference/Descent.lean` | PORT-NOW (`standalone_calculi/observer_descent.py`) | Self-contained for the function sheaf (lines 107–268). Doc lines 7–8 state it does not settle the constrained or partial-transport case. Line 209–210 maps a missing value to the empty string; unreachable in practice because domains are checked first (171). Tests are real: gluing on a two-set cover, obstruction at x1 with A vs B, forged global section and forged receipt rejected, empty cover glues to the empty function. |

## Notes that apply to many files

- **Generated template blocks.** 77 files carry an 86-line `BoundaryRecord<hex>` struct with `try_admit(admitted_items, capacity_bound)` and a 26-line (4 files: 32-line) test for it; 50 files carry a 10-line `l4_mutation_checks_<hex>` test that asserts `Ok(1).is_ok()` and `Err(..).is_err()`. Together 9,148 of the 87,249 lines. They contain no mathematics and do not touch the module they sit in. Each sits under a header "Mutation Accounting: killed=6, survived=0", which is not supported by anything in the file. I read the record block and its test in full in `difference.rs` and `cochains.rs` and the mutation test in `types.rs`; in the other files I located the blocks mechanically (same start marker, same length) and did not re-read them. Verdict for all of them: SKIP, and the "killed=6" header is SUSPECT as a claim.
- **`CheckedInvariantExt_<hex>`** (about 25 lines at the top of many files) turns `unwrap` into `unreachable!`. It is a panic path, not an error path.
- **Where the mathematics is.** By the crate's own doc (`lib.rs` 11–16) and by what I read, this crate mostly presents named carriers to other crates. The files read here call into: `omega_solvers` (`solver_lp_phi1_quotient`, `solver_lp_exact_simplex`, `solver_lp_standard_form`), `omega_functional` (`phi1`, `l1_seminorm`, `observer_gauge`, `projection_leakage`), `omega_homology` (`graph_carrier`, `permutohedral`, `integral_chain_equivalence`, `finite_poset`, `declared_incidence`, `simplicial`), `omega_holonomy`, `linear_algebra` (`exact_field::elimination`, `image_kernel`, `finite_cochain_map`), `omega_category_theory` (`finite_moore`, `finite_relational`, `finite_partial_structure`, `finite_report_query`, `finite_report_descent`), `omega_finite_probability::marginal_compatibility`, `omega_number_theory::cyclotomic`, `omega_ooutwire_primitives`. A port of a file marked PORT-NOW or FILLS-GAP needs the named owner module from those crates (other slices).
- **Python side.** Many `code/python/src/wdp/genesis_bridges/*.py` and `standalone_calculi/*.py` modules are 7 to 20 lines and compute much less than the Rust file of the same name. Seen directly: `guarded_chain.py` is (v1+v2)−v2; `distinct_image.py` returns `len(rows)`; `finite_routing.py` returns its input; `relational_retention.py` returns its boolean argument; `sparse_chain.py` is a geometric sum; `balance_edits.py` tests `cycle_sum == 0`. For these, "port the Python to Rust" and "take the legacy Rust" give different results. That choice is the owner's.
- In a few files long source lines were cut at 150–220 characters when displayed (doc lines 6–7 of `gauge_classification.rs`; some one-line statements in `covering_edge_descent.rs` and `po000_projection_obstruction.rs` were shown whole). No code line that carries a finding was cut.

## Not read

147 files, 74,395 lines. Reason: the slice is about 87,000 lines, which is more than one reviewer run can read in full, and the attempt to split it across helper agents was refused by the session limit on concurrent agents. I read the files most likely to match the Python being ported and stopped while I could still write this report. Nothing below was opened beyond its name and line count, so none of these has a verdict. The only information about them is the module doc in `lib.rs`, quoted in the group notes; that is the source describing itself, not a review.

The split I prepared for the remaining work is in the scratchpad and can be handed to further reviewers as is: part lists `C:\Users\a343o\AppData\Local\Temp\claude\5c5c460c9bb20e9e\7562e5a1-3d45-4547-8e1a-30af4fd8e5fb\scratchpad\s05parts\p01.txt` to `p09.txt` (each 5,500 to 10,900 lines, by directory), a sub-brief `sub_brief.md` in the same folder, and `notread.txt` (this list, tab-separated with line counts). The part lists still contain some of the 26 files already read.

Suggested order for the unread files, by likely value to the port (from names and DAG titles only):

1. Same-name Python or DAG node exists: `genesis_balance_transition.rs` (TFQ-0672, DER-71), `genesis_gauge_result.rs` (TFQ-0632, DER-47), `genesis_marked_result.rs` (TFQ-0633, DER-64), `genesis_guarded_history.rs` (TFQ-0640, DER-42), `genesis_source_execution.rs`, `genesis_primitive_execution.rs` (TFQ-0630, DER-45), `genesis_observer.rs` (TFQ-0635, DER-44), `legacy_observer_adapters.rs` (TFQ-0636), `policy_observer_adapter.rs` (TFQ-0637), `self_reference_adapter.rs` (TFQ-0647, DER-68), `observer.rs`, `functional_classification.rs` (DER-69), `tolerance_retention.rs` (DER-36), `question_preserving_encoding.rs` (DER-31), `dyadic_character_adapter.rs`, `genesis_realification_adapter.rs` (TFQ-1027), `instrument_adapter.rs` (TFQ-0675), `meron_field_adapter.rs`, `meron_time_adapter.rs` (TFQ-0585).
2. The finite quantum route named in `lib.rs` lines 38 to 45: `stochastic_package.rs`, `empirical_adapter.rs`, `composition.rs`, `instrument_adapter.rs`, `quantum_geometries.rs`, `rational_phase_bridge.rs`, `genesis_bell.rs`.
3. Cost and observation: `observation_cost.rs`, `action_observation.rs`, `calibrated_reports.rs`, `joint_support_recovery.rs`, `institution.rs`, `mutation_suite.rs`.
4. `coda/`, `ddc/`, `prime_algos/`, `solver_of_solvers.rs`, `bin/`: `lib.rs` lines 26 to 35 describe these as the CODA nine-stage runtime, the Discrete Deformation Calculus trace alphabet and ledger, the Prime algorithms and solver orchestration. Likely mostly policy and plumbing, but `ddc/mub_cochain.rs` (1,925 lines), `ddc/degree_tower.rs`, `coda/q/finite_shadow_exact.rs`, `coda/q/zeta.rs`, `coda/q/spectral_membrane.rs` and `prime_algos/prime_algorithm_2.rs` (3,328 lines) have names that suggest mathematics and should be read, not assumed.

| Path | Lines |
|---|---|
| action_observation.rs | 354 |
| application_kernel.rs | 907 |
| authority_gap.rs | 776 |
| bin/genesis_extension.rs | 515 |
| bin/obl04_correspondence.rs | 509 |
| bin/omega_coda_cli.rs | 363 |
| bin/omega_dda_gate.rs | 243 |
| bin/omega_ddc_parse.rs | 230 |
| bin/omega_operad_mcp.rs | 531 |
| bin/wdp_guarded_history.rs | 126 |
| bin/wdp_guarded_search.rs | 991 |
| calibrated_reports.rs | 440 |
| calibration_adapter.rs | 270 |
| carrier_binding.rs | 387 |
| clock_adequacy_adapter.rs | 334 |
| coda/coda_gtla.rs | 577 |
| coda/diagnostic_routing.rs | 338 |
| coda/k_cell_projection.rs | 314 |
| coda/layer1_foc.rs | 372 |
| coda/layer2_mur.rs | 187 |
| coda/layer3_cs.rs | 342 |
| coda/layer4_cs_q.rs | 396 |
| coda/layer5_q.rs | 158 |
| coda/layer6_a.rs | 165 |
| coda/layer7_or.rs | 193 |
| coda/layer8_fda.rs | 214 |
| coda/layer9_coda_gtla.rs | 237 |
| coda/mod.rs | 142 |
| coda/pipeline.rs | 274 |
| coda/q/admission.rs | 464 |
| coda/q/authority.rs | 93 |
| coda/q/bridge_admission.rs | 898 |
| coda/q/bridge_packet.rs | 572 |
| coda/q/coda_cs_adapter.rs | 813 |
| coda/q/coda_stack.rs | 414 |
| coda/q/continuum.rs | 184 |
| coda/q/descent.rs | 153 |
| coda/q/errors.rs | 151 |
| coda/q/finite_qm_types.rs | 704 |
| coda/q/finite_shadow_exact.rs | 886 |
| coda/q/ledger.rs | 124 |
| coda/q/mod.rs | 613 |
| coda/q/packet.rs | 347 |
| coda/q/probe.rs | 201 |
| coda/q/product_vertical_slice.rs | 1167 |
| coda/q/spectral_layer_binding.rs | 115 |
| coda/q/spectral_membrane.rs | 388 |
| coda/q/transport.rs | 229 |
| coda/q/zeta.rs | 254 |
| coda/types.rs | 513 |
| composition.rs | 700 |
| ddc/agent_contract.rs | 1340 |
| ddc/ddc_alphabet.rs | 570 |
| ddc/ddc_trace.rs | 420 |
| ddc/degree_tower.rs | 505 |
| ddc/episode.rs | 277 |
| ddc/mod.rs | 2094 |
| ddc/motif.rs | 180 |
| ddc/move_network.rs | 357 |
| ddc/mub_cochain.rs | 1925 |
| ddc/non_authority.rs | 197 |
| ddc/op_verification.rs | 1005 |
| ddc/parser.rs | 565 |
| ddc/sprint_trajectory_gate.rs | 713 |
| ddc/transition_effects.rs | 621 |
| dyadic_character_adapter.rs | 199 |
| empirical_adapter.rs | 771 |
| error.rs | 259 |
| examples/finite_derivations.rs | 369 |
| examples/genesis_bell.rs | 106 |
| examples/genesis_construction.rs | 60 |
| examples/guarded_chain_transport.rs | 162 |
| examples/prime_rosetta_report.rs | 248 |
| examples/question_preserving_encoding.rs | 370 |
| examples/sparse_guarded_transport.rs | 259 |
| examples/witnessed_reasoning_replay.rs | 130 |
| finite_cost_report.rs | 93 |
| functional_classification.rs | 374 |
| genesis_admission_execution.rs | 639 |
| genesis_balance_transition.rs | 404 |
| genesis_bell.rs | 308 |
| genesis_carrier.rs | 528 |
| genesis_computation.rs | 374 |
| genesis_gauge_result.rs | 356 |
| genesis_geometry.rs | 482 |
| genesis_guarded_history.rs | 2587 |
| genesis_guard_report.rs | 120 |
| genesis_joint_dynamics.rs | 199 |
| genesis_marked_result.rs | 290 |
| genesis_observer.rs | 512 |
| genesis_ongoing_adapter.rs | 462 |
| genesis_passage.rs | 338 |
| genesis_primitive_execution.rs | 771 |
| genesis_questions.rs | 494 |
| genesis_realification_adapter.rs | 177 |
| genesis_refusal.rs | 310 |
| genesis_report_runtime/tests.rs | 399 |
| genesis_report_runtime.rs | 636 |
| genesis_source_execution.rs | 459 |
| genesis_translation.rs | 177 |
| genesis_transport_descent.rs | 140 |
| institution.rs | 1832 |
| institution_ic.rs | 492 |
| instrument_adapter.rs | 656 |
| joint_support_recovery.rs | 745 |
| kan_wdp_bridge.rs | 956 |
| legacy_observer_adapters.rs | 699 |
| legacy_six_observer.rs | 355 |
| measurement_packet.rs | 666 |
| meron_field_adapter.rs | 114 |
| meron_time_adapter.rs | 232 |
| mutation_suite.rs | 298 |
| observation_cost.rs | 608 |
| observer.rs | 565 |
| observer_site.rs | 512 |
| observer_world_adapter.rs | 225 |
| path_kernel_gluing.rs | 281 |
| phi1_coda_adapter.rs | 308 |
| phi1_d_sel.rs | 520 |
| policy_observer_adapter.rs | 506 |
| prime_algos/descent_engine.rs | 123 |
| prime_algos/domain_adapters.rs | 479 |
| prime_algos/licensed_lift_gate.rs | 695 |
| prime_algos/mod.rs | 176 |
| prime_algos/prime_algorithm_0.rs | 821 |
| prime_algos/prime_algorithm_0_admission.rs | 565 |
| prime_algos/prime_algorithm_0_conformance.rs | 679 |
| prime_algos/prime_algorithm_1.rs | 385 |
| prime_algos/prime_algorithm_2.rs | 3328 |
| prime_algos/prime_candidate.rs | 434 |
| prime_algos/prime_scope.rs | 412 |
| prime_algos/rosetta.rs | 536 |
| primitive_axiomatics.rs | 520 |
| profile_evaluator.rs | 492 |
| quantum_geometries.rs | 700 |
| question_preserving_encoding.rs | 654 |
| rational_phase_bridge.rs | 191 |
| self_reference_adapter.rs | 502 |
| solver_of_solvers.rs | 2660 |
| sql_normal_form.rs | 163 |
| stochastic_package.rs | 843 |
| tolerance_retention.rs | 290 |
| wdp_kernel_check.rs | 170 |
| wdp_lggr_chromatic.rs | 106 |
| wdp_rust_routes.rs | 462 |
| wdp_source_packet.rs | 1029 |
| witnessed_reasoning_replay.rs | 211 |

## Top findings

- **PORT-NOW `covering_edge_descent.rs` to `po/covering_edge.py`.** Self-contained exact mathematics: diamond defect, curvature K = r_{b,a}r_{c,b} − r_{c,a}, d1 d0 s = K s, and the operator cocycle identity. I re-derived both identities; they hold. Needs only a rational matrix type and Q(ζ₈). Do not carry over the name "Bianchi identity" for lines 675–682 without fixing the base point.
- **PORT-NOW `distinct_image_completion.rs` to `standalone_calculi/distinct_image.py`.** The four least-row counts (dim(R∩K); dim K − dim(K∩B); that plus dim T; dim(R∩K) − dim T) and rows that attain them, over exact rationals. I re-derived the counts and the joint construction. The Python of the same name returns `len(rows)`.
- **PORT-NOW `amplitude_bridge.rs` to `quantum_supplements/amplitude_bridge.py`.** The Rust and the Python disagree on what the readout is (N(z₁+z₂) against Σ|zᵢ|²) and on the obstruction (4/5 not a rational square against q² ≠ 20). Decide which statement the DAG nodes TFQ-0615 and TFQ-1026 want before porting.
- **PORT-NOW `obstruction.rs` and `cochains.rs` to `wdp/obstruction.py`, `wdp/cochains.py`.** Thin: the LP is `omega_solvers::solver_lp_exact_simplex`, the verifier `omega_functional::phi1`, the coboundaries `omega_homology::graph_carrier`. Port those owners with them. Tests give usable acceptance values: triangle (1,1,1) gives 3, (1,1,−2) gives 0, weighted chord gives 2.
- **PORT-NOW `witnessed_reasoning.rs` to `standalone_calculi/witnessed_reasoning.py`.** 115 lines, no dependencies: a Horn proof checker and a countermodel checker. Certificates only, no search.
- **PORT-NOW `presheaf.rs` to `standalone_calculi/observer_descent.py`** (DER-43, TFQ-0678). Function-sheaf gluing on a finite cover, with the first disagreeing overlap point as the obstruction. Self-contained and well tested.
- **PORT-NOW `genesis_construction.rs` to `genesis_bridges/genesis_construction.py`** (DER-32). Replay loop from the literal `<>` with a second model checked at every prefix. Depends on `omega_ooutwire_primitives` and on `genesis_primitive_execution.rs` (not read).
- **FILLS-GAP `guarded_chain_transport.rs` and `guarded_chain_transport/sparse.rs`** for TFQ-0639, TFQ-0641, DER-57. Integer chain equivalence between the event complex and the task complex for at most 4 pairs, with an independent verifier. The Python `guarded_chain.py` is (v1+v2)−v2. Needs `omega_homology::permutohedral` and `integral_chain_equivalence`.
- **FILLS-GAP `retention.rs`** for DER-36, DER-39, TFQ-0541; **`empirical_repair.rs`** for TFQ-0667 (radius 4/3 on three one-measurement contexts with outcomes 0, 1, 2 is a good acceptance value); **`genesis_future_compression.rs`** for TFQ-0664.
- **SUSPECT `gauge_classification.rs`** (the Rust behind `gauge_selection/gs000` to `gs003`). CE2, CE3, CE5 are the literal `true` (lines 646, 648, 652); `CountermodelsCE1toCE5::evaluate` and `ObserverAxiomsH1toH5::standard` are all literal `true` (731–741, 670–681); the J₂,₁ "dual witness" sets `satisfies_capacity_bounds: true` and divergence 0 as literals and returns a flow of norm √2 against capacity 1 (414–423); the 2-norm is a rational approximation. Two tests assert literals against themselves (886–896, 900–920).
- **SUSPECT `bridges.rs` Cabello witness (lines 364–405).** The doc says 18 rays in R⁴ are exhibited. The code counts an index table; no vector and no orthogonality is computed. The parity count is right for the table given.
- **SUSPECT, crate-wide: the "Mutation Accounting: killed=6, survived=0" headers.** They sit above generated tests that assert `Ok(1).is_ok()` or exercise a template struct unrelated to the module. 204 such blocks, 9,148 lines. No mutation run is recorded in the source.
- **Weaker than stated, smaller items.** `fenchel_duality.rs` 117–123 labels saturation from the dual only, not from the residual as its comment says. `guarded_chain_transport.rs` 946–947 reports `4 * degrees` identities and `projection_inclusion_is_identity: true` as a formula and a literal; they are true only if the `omega_homology` verifier checks what its name says. `cochains.rs` 594–595 asserts `q(0) == q(0)`.
- **Coverage.** 147 of 173 files in this slice are unread. The counts above describe 26 files only.
