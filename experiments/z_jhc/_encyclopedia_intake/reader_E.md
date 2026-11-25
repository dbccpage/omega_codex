# Reader E intake

## experiments/README.md

- path: experiments/README.md
- statement: This folder holds runnable experiments that are not results yet. "Nothing here counts as a result. A finding from an experiment lands only when it reaches the DAG (`dag/derivation_dag.json`, `dag/derivations/`), `lean4/` or `code/rust/`, with its receipt." The table records what has landed and what has not, including `OWE-51` still `OPEN`.
- scope: Run output and response caches do not count. The consolidated Chalmers manuscript, action-phase obstruction results, and enacted-process calculations have not landed as DAG nodes. Institutional Darkening has no DAG node promotion yet. Swarm3 findings stay in the archived Anomalon review, not as a new result here.
- depends_on: `dag/derivation_dag.json`, `dag/derivations/`, `lean4/`, `code/rust/`; named landings `DER-44977`–`DER-44992`, `DER-16570`, `DER-16571`, `DER-14852`; open items `OWE-51`, `OWE-4264`, and the `OWE-206` / `OWE-201` document reference.
- gap: `OWE-51` stays `OPEN`, and `OWE-4264` stays `OPEN`. Chalmers action-phase and enacted-process calculations, and the institutional-darkening candidate, have not been promoted to DAG nodes.

## experiments/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md

- path: experiments/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md
- statement: In the Omega Codex framing the file argues from, "a computation is not a tape-and-head machine assumed at the start; it is a priced sequence of finite local rewrites over witnessed distinctions, explicitly parameterized by its declared terms." A quantum computation is the same finite boundary pushforward `(q_* w)(b)`, except the additive monoid carries phases with additive inverses so two nonzero paths can cancel to 0, whereas the `Nat → Bool` support homomorphism does not. The file's closing position treats that priced-rewrite specification as legitimate and leaves open what it already entails.
- scope: No complex Hilbert-space container is assumed. The same carrier, pairing, and output-length charge can give opposite `PEqualsNP` verdicts when only the program grammar changes. Rule 90 has a dyadic shortcut; `rule110_not_additive` and `rule30_not_additive` break that shortcut "without establishing general predictor hardness." Wolfram's thesis is said to overclaim irreducibility as the default wall. The note stops before the argument: "You have the first move."
- depends_on: `MultiwaySys`, `MPath`, `HistoryEqv`, `HistoryClass`, `BoundaryProjectionBridge.lean`, `OWE-56`, `WitnessedSecondEndErasure.lean` (`CS-01`), `DER-44992`, `IrreducibilityAndHierarchy.lean`, `DER-185`, `DER-188`, `ClosedInterferometerRegge.lean` (`SD-08B`), `DER-9824`, `CheapPhases.EighthTurnBoundary`, `closed_interferometer_and_multi_hinge_regge.md`, `witnessed_second_end_computation_shadow.md`.
- gap: What the priced-rewrite specification already entails, and what further structure each later construction supplies, is not settled in this file. Non-additivity of rules 110 and 30 is not a general predictor-hardness result. Turing-complete computation is said to require an explicit unbounded supply of fresh marks (`OWE-56`), priced in rather than free.

## experiments/z_jhc/classical_computation_definitions.md

- path: experiments/z_jhc/classical_computation_definitions.md
- statement: Two model replies define classical computation as step-by-step transformation of bits (definite 0 or 1) by a finite instruction set on a Turing machine or von Neumann machine, using Boolean gates and classical physics, in contrast with qubits. The Kimi section then says there is no canonical predecessor or successor to `U0`, and boxes: "U0 supplies distinction and symmetry, but neither selection, direction, nor irreversibility." `U1 = (H, swap, e)` is only a minimal reset/erase machine, not a programmable computer.
- scope: Bare irreflexivity does not force `U0`. `U0` cannot select a pole or manufacture an irreversible instruction from its own endomorphisms (`id` and `swap` only). Symmetry breaking is not required for every instruction: a new record element `r` with `E(a) = E(b) = r` erases without selecting a pole. The model replies do not derive that claim, and the file does not choose between them.
- depends_on: `U0` and the two-element carrier `H` with `swap`; no prior file or DAG node is named.
- gap: "an explicit admission is unavoidable." If every such admission is forbidden, no instruction appears. The file does not admit a selection, an advance/refuse transition, or a total irreversible endofunction, and it does not build a programmable computer above `U1`.

## experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1017_fq_busch_effect_frame.md

- path: experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1017_fq_busch_effect_frame.md
- statement: At declared real places, an informationally complete POVM family and a polyhedral frame cone are distinguished (`busch_ic_povm_vs_polyhedral_frame_cone`), and Galois-conjugate negativity versus SOS total positivity is witnessed (`galois_conjugate_negativity_vs_sos_total_positivity`). "Busch-type effect hypotheses are explicit." Status is `COMPUTATIONAL_CONTROL` on node `FQ-BUSCH-EFFECT-FRAME`.
- scope: "Lean evaluates fixed rational traces, determinants, Bloch sums and minors for the declared effects and frame cone. No general Busch-type theorem is stated."
- depends_on: Parent `TFQ-1009` (`FQ` declared quantum interface). Structural imports labeled "Admitted": "effect algebra and trace frame function (assumption)" and "declared real places (assumption)". Theorems in `FiniteQM.lean` and `EffectFrameBusch.lean`; cited `finite_quantum_mechanics.md:1332` and ledger `#SRC-122`. Source status names the H058 family (38 theorems).
- gap: No general Busch-type theorem. The effect algebra, trace frame function, and declared real places remain assumptions rather than derived structure.

## experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1036_gp_gap_exact_duality.md

- path: experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1036_gp_gap_exact_duality.md
- statement: "A complete nine-witness rational l1 dual control has exact zero gap; Lean establishes the literal triangle/positive-sign identities." Exact zero-duality-gap primal=dual certificates for `K_{2,3}` and the 3-cycle are recorded as mechanized. Node `GP-GAP-EXACT-DUALITY` is `COMPUTATIONALLY_CHECKED`.
- scope: "This two-coordinate support function is not the general quotient theorem or a revalidation of the source K2,3 model." The broader source statement is kept in `pfp_review.prior_statement`. The node is a leaf.
- depends_on: Parent `TFQ-0185` (the `K_{2,3}` finite certificate as the pair 6 and 9/2). See also `FQ-TRACE-ZERO-DUALITY-K23`. Lean: `DualWitness`, `k23_uncentered_zero_duality_gap`, `k23_centered_scaled2_zero_duality_gap`, `totalSatWeight3_le_two_mul_mass`.
- gap: "Unmet after the PFP review: Construct the actual QM080 primal/dual quotient maps, hypotheses and attainment proof."

## experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1041_ds_qm206_boundary_synthesis.md

- path: experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1041_ds_qm206_boundary_synthesis.md
- statement: "On a declared four-vertex toy map the image and kernel and all composition controls are exact, and additive homomorphism, collision and missed-arrow statements hold." The same paragraph says that toy map "is not the intended descent functor from the graph-transport category to finite-dimensional Hilbert spaces; functoriality, non-fullness and non-faithfulness are not established."
- scope: The toy map is not the GTOC/Hilb descent functor. The node is a leaf. Source status separately says QM206-C1, QM206-C3, and QM206-C7 non-full/non-faithful diagonal descent are mechanized; the governing text does not treat that as the intended functor.
- depends_on: Parent `TFQ-0250` (Mermin–Peres contextuality on a finite cochain). Lean names `ds_qm206_four_tier_cochain_exactness_holonomy_invariance_and_nonfull_nonfaithful_descent` and `ds_qm206_207_211_non_full_non_faithful_descent_and_five_import_independence` in `DerivationDagQMClosure.lean`. Cited `QM206-C1`, `QM206-C4`, `QM206-C7`.
- gap: "Unmet after the PFP review: Define the intended GTOC/Hilb categories and actual descent functor, prove its properties and discharge the QM205 pointer-basis stub."

## experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1042_ds_qm207_211_five_import_cascade.md

- path: experiments/z_jhc/dag_derivations/16_finite_qm_structure/tfq_1042_ds_qm207_211_five_import_cascade.md
- statement: "Exact phase/readout and noncommutative matrix controls are retained, and the cross-term and quartic-gap polynomials are exact identities over the rationals." Those controls "do not derive the five imports (U(1) phase fiber, quadratic readout, operator algebra, Born uniqueness, continuous dynamics) or establish that those imports are independent."
- scope: The retained identities are not proofs of the five physical-necessity claims and are not an independence theorem for all five. Source status says QM207–QM211, including five-import drop-one independence, are mechanized; the governing text refuses that reading. The node is a leaf.
- depends_on: Parent `TFQ-0253` (conditional complex carrier selector). Lean: `operator_algebra_shadow`, `quartic_not_proportional`, and the `ds_qm207_211` / `ds_qm090_093_and_207_211` closure theorems. Cited `QM207-C1`, `QM208-C3`, `QM209-C2`, `QM210-C3`, `QM211-C1`, `QM211-C3`.
- gap: "Unmet after the PFP review: Prove each correctly specified physical necessity claim and supply phase, quadratic pairing, operator algebra, Born uniqueness and continuous dynamics."

## experiments/z_jhc/dag_derivations/26_fsp/tfq_1185_fsp_jordan_wigner_hop_sign.md

- path: experiments/z_jhc/dag_derivations/26_fsp/tfq_1185_fsp_jordan_wigner_hop_sign.md
- statement: "In the increasing occupation ordering on 6 modes, the sign of the hop c_target^dagger c_source on every occupation bitmask equals the product of the Jordan-Wigner parities of the annihilation and the creation step, checked exhaustively over all 2^6 states and ordered mode pairs."
- scope: "The general Jordan-Wigner bijection c_j = (prod_{k<j} -sigma^z_k) sigma^-_j between spin-1/2 chains and CAR operators is a standard result imported here, not derived or mechanized in this checkout." The check is "a fixed finite instance." No Lean theorem is listed. The node is a leaf. Claimed source status `PROVED_LEAN` is not matched by a local Lean proof.
- depends_on: Parent `TFQ-1184` (`FSP-CAR-EXTERIOR-FOCK`). Source record `FSP-DERIV-019`. See also `FSP-SWITCHING-NORMAL-FORM`. Import labeled "Admitted": the Jordan–Wigner mapping. Local witness: `hop_sign_is_the_product_of_the_two_car_parities_on_six_modes` and Python `hop_sign`. Cited `theory_of_finite_fsp.md:270-282` and `the_problem_of_the_fermion_sign.md:1043-1051`.
- gap: "Cited FermionSignCore.lean::jordan_wigner_parity_string_bijection does not exist." The general bijection is not derived here, and the external `jordan_wigner_string` symbol is "cited by the source, not in this checkout."

## experiments/z_jhc/dag_derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md

- path: experiments/z_jhc/dag_derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md
- statement: For the 3-site spinless triangle with `t = 1`, `U = 0`, two fermions, `beta = 2`, and three Euler slices, "the occupation-basis expansion has 27 paths, 6 negative of weight 8/27 and positive weights in {4/9, 1}, so no equal-weight pairing exists there"; in the one-body eigenbasis `H` is diagonal with `E` in `{-1, -1, 2}` and `Z = 2e^2 + e^-4`.
- scope: "Frustration alone does not imply disjoint weight spectra or hardness (ledger GIN-C4, INV-DISJOINT-SPEC)"; the general Lean lemma covers only the step from disjoint spectra to no weight-preserving sign-reversing involution. Claimed status `PROVED_LEAN` is not matched by the cited theorem name. The node is a leaf.
- depends_on: Parent `TFQ-1188`. Prerequisite `FSP-CAR-EXTERIOR-FOCK`. See also `FSP-SWITCHING-NORMAL-FORM`. Source record `FSP-DERIV-025`. Lean: `disjoint_spectra_obstructs_involution`, `disjoint_pair_residual_nonzero`. Rust: `free_triangle_has_six_unpairable_negative_paths`. Cited fermion-sign lines 199–211 and 429–439, and `theory_of_finite_fsp.md:351-363`.
- gap: "Cited FrustratedSpectrumObstruction.lean::representation_dependent_sign_solvability does not exist." Triangle numbers come from a Python fixture, and `free_triangle_analytics` "hard-codes the analytic eigenvalues as floats." The external exact-diagonalization symbol is not in this checkout.

## experiments/z_jhc/dag_derivations/26_fsp/tfq_1194_fsp_gin_equal_weight_pairing.md

- path: experiments/z_jhc/dag_derivations/26_fsp/tfq_1194_fsp_gin_equal_weight_pairing.md
- statement: For the four-site periodic ring, `U = 0`, two spin-up fermions, `beta = 3/2`, and four Euler slices, "all 32 negative Euler-transfer paths are matched to disjoint positive paths of exactly equal rational weight within one weight fiber, and a posting-list query over k modes uses k posting-list operations."
- scope: "Pairing is on exact weight fibers of enumerated paths, not a spectator-preserving symmetry (INV-GIN-PARITY); it does not preserve general observables, and path enumeration grows exponentially. CT-AUX update stability for multi-orbital models has no evidence here." The node is a leaf.
- depends_on: Parent `TFQ-1193` (involution pair cancellation). See also `FSP-EFFICIENT-SAMPLING-OBLIGATIONS`. Source record `FSP-DERIV-029`. Lean: `involution_pair_cancels_sign` (`w*s1 + w*s2 = 0` when `s1 + s2 = 0`). Rust: `ring_four_negative_paths_match_equal_weight_partners`. Cited fermion-sign lines 404–427 and the claim ledger lines 11–13.
- gap: "Cited FermionGinCore.lean::gin_posting_query_soundness does not exist." Fixture numbers come from the Python bridge test. `CtAuxStreamingGinEngine` is cited, but "the local engine file defines no symbol of that name," and `gin_posting_list_intersection` is not in this checkout.

## experiments/z_jhc/dag_derivations/26_fsp/tfq_1219_fsp_hinge_lineon_sign_claim.md

- path: experiments/z_jhc/dag_derivations/26_fsp/tfq_1219_fsp_hinge_lineon_sign_claim.md
- statement: The title marks hinge-lineon fermion-sign elimination as unsupported. The abstract says the claim that "lineons confined to 1D hinge lines cannot exchange without collision, so their worldlines carry no nontrivial permutations and foliated fracton models are sign free" has "no model, path expansion or sign computation" in this checkout. The witness audit nevertheless names Lean results in which 1D collision-avoiding paths forbid exchange, while a 3-prong Y-junction "admit[s] a 6-step collision-free exchange unless hinge-axis conservation holds," and `y_junction_exchange_induces_negative_sign` records a negative sign.
- scope: Ledger `GIN-C24` "withdraws the fixture reading." The abstract's blanket sign-free claim is not what the named Y-junction theorems show. Claimed source status `PROVED_LEAN` is not the abstract's reading. The node is a leaf.
- depends_on: Parent `TFQ-1218` (fracton mobility). Source record `FSP-DERIV-055`. Lean module `FoliatedFracton2Gauge.lean` (including `hinge_lineon_exchange_collision_obstruction`, `decoupled_foliated_lineon_sign_free`, `y_junction_collision_free_exchange_exists`, `foliated_lineon_axis_conservation_forbids_branch_exchange`). Rust `foliated_fracton_lineon.rs`. Python `foliated_fracton_2gauge_defects.py` and `check_tfq_1219_fsp_hinge_lineon_sign_claim.py`. Cited `theory_of_finite_fsp.md:762-775` and the fermion-sign ledger line 34.
- gap: "Give a fermionic fracton Hamiltonian, its declared representation and show all path weights nonnegative, including lineons on intersecting hinges."

## experiments/z_jhc/dag_derivations/28_majorana/README.md

- path: experiments/z_jhc/dag_derivations/28_majorana/README.md
- statement: "TFQM’s 46 Majorana records connect finite parity schedules, syndrome recovery and pairing calculations to the terms required for physical claims." Of those records, the source graph classifies twelve as definitions, five as Lean-proved, four as prose-proved, ten as computationally checked, two as conditional, three as imported assumptions, and ten as open. "In particular, the sign-pairing theorem takes a natural weight and two integer signs whose sum is zero and proves that their weighted sum is zero."
- scope: "A global pairing on a physical configuration space requires further evidence." Eleven of 47 route endpoints belong to other stages. The historical replay reports `propext` for the pairing theorem. The README is a stage map and replay note, not a new theorem. Algebra tests are under the PolyForm Noncommercial License 1.0.0.
- depends_on: `the_majorana_problem.md`, its claim ledger, stage graph at TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`, `MajoranaGinCore.lean`, pairing record `tfq_1175_maj_gin_involution_pair_cancel.md`, and the Rust package `code/rust/tests/tfqm_majorana/`.
- gap: Ten records remain open. One outgoing route only supplies an input to the open physical-satisfiability question. Global pairing still "requires further evidence" beyond the weighted-sum identity.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1143_maj_trichotomy_elimination_decision.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1143_maj_trichotomy_elimination_decision.md
- statement: "Given d0, d1 and w over F2, compute s = d1 w (OpenObstruction if s is nonzero), otherwise solve d0 a = w by Gaussian elimination (Exact if solvable, ClosedResidual if not); this uses polynomially many bit operations, O(E (V + F)^2) by the body's count." Node status is `PROVED_PROSE`; the source record `MAJ-C3` was claimed `COMPUTATIONALLY_CHECKED`.
- scope: "No Lean statement of the algorithm or its operation count exists; gaussian_elimination_cubic_bound is a reflexivity and must not be cited for this theorem." The ledger marks `MAJ-C3` `[FENCED]`. The bound is `Nat.le_refl` of `n * n * n <= n * n * n`.
- depends_on: Parent `TFQ-1142` (trichotomy exhaustive). See also `TFQ-0184`. Downstream `TFQ-1160`. Evaluator `classify_default` in `classify.rs`. Cited `the_majorana_problem.md:182-192` and the claim ledger line 19.
- gap: There is no Lean statement of the decision procedure or of the `O(E (V + F)^2)` count. The cited cubic bound does not prove that count.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md
- statement: "On the 2x2 periodic grid (V = 4, E = 8, F = 4) rank d0 = rank d1 = 3 and dim H1 = 2; the two declared logical cycles are ClosedResidual, a single edge is OpenObstruction, and a d0 column is Exact."
- scope: "Fixed instance only; it does not establish the classification on other grids." No Lean theorem is listed. The Exact case in the witness audit is exercised on the 3x3 torus in `torus_reaches_every_terminal`, not as a classification theorem. Claimed source status is `PROVED_PROSE`.
- depends_on: Parent `TFQ-1142`. Downstream `TFQ-1146`. Rust: `surface_grid_2x2_torus`, `torus_logical_x_example`, `torus_logical_z_example`, `play_surface_torus_logical_closed_residual`, and the tetron scaling benchmark. Cited `the_majorana_problem.md:245-260`. Source record `MAJ-EX-TORUS-2X2`.
- gap: The trichotomy is not established for any grid other than this fixed 2x2 instance (with the Exact case checked on a 3x3 fixture). There is no Lean statement.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md
- statement: "On the 2x2 torus the logical cycle torus_logical_x has d1 w = 0 on every plaquette yet classifies ClosedResidual (not Exact); on the triangle an exact residual and an open residual are not LGGR."
- scope: "The general surface statement (every carrier with a non-contractible cycle with dim H1 > 0 has such a residual) is only argued in prose." Lean `local_green_not_global_red` is "a restatement of the definition." Claimed source status `PROVED_LEAN` is not that general surface statement. The node is a leaf.
- depends_on: Parent `TFQ-1145`. Prerequisite and see-also `DS-QM102-SYNDROME-CAPACITY-BOUND`. `MajoranaCore.lean::local_green_not_global_red`. Rust `detect_lggr`, `torus_logical_is_lggr`, `exact_syndrome_is_not_lggr`. Cited `the_majorana_problem.md:199-201` and ledger line 27. Source record `MAJ-C11`.
- gap: The general surface LGGR statement is prose only. The Lean theorem does not prove the 2x2 instance; the instance evidence is the Rust tests.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1152_maj_tetron_betti_computed.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1152_maj_tetron_betti_computed.md
- statement: For the nine listed sizes from 2x2 through 8x8, "F2 row reduction gives dim H1 = (E - rank d1) - rank d0 = 0 (disk), 1 (cylinder), 2 (torus), agreeing with (2 if closed else 1) minus the Euler characteristic, with d1 d0 = 0."
- scope: "Fixed sizes only; a closed-form proof for all rows and cols is absent." Lean `torus` / `cylinder` / `disk_h1_dimension` "are rfl on an enum," and the paper evaluator's `TetronCarrier.h1_dim` "is a hard-coded label per topology, so the Python test does not measure homology." No Lean theorem is listed under witnesses.
- depends_on: Parent `TFQ-1151` (tetron array carrier). See also `TFQ-0184`. Downstream `TFQ-1155`. Rust `dim_h1_is_the_topologys_betti_number`, `dim_h1_agrees_with_the_euler_characteristic`, and `tetron_lattice_scaling.json`. Cited `the_majorana_problem.md:239-243`. Source record `MAJ-COMP-TETRON-BETTI`.
- gap: There is no closed-form proof of `dim H1` for every row and column count. The Python label does not compute homology.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md
- statement: "On the 3x4 tetron torus (12 sites, 24 channels, 12 islands) exhaustive Gray-code coset search gives Phi1 = 3 for the column class, 4 for the row class and 7 for their sum, all ClosedResidual, so the distance of that instance is 3."
- scope: "Fixed instance only; additivity and d = min(rows, cols) for other sizes are MAJ-CLAIM-DISTANCE-FAMILY." Lean `toric_distance_3x4` is `rfl` of `min 3 4 = 3`, and `torus_3x4_additive_weight` is `rfl` of `3 + 4 = 7`. Rust checks only representative weights 3 and 4.
- depends_on: Parent `TFQ-1152`. Prerequisite `MAJ-PHI1-HAMMING-COSET`. Downstream `TFQ-1156`. The Python test is said to run the exact search over `2^11` cosets. Cited `the_majorana_problem.md:268-276` and ledger line 30. Source record `MAJ-C14`.
- gap: Additivity and `d = min(rows, cols)` are not shown for other sizes. The Lean names do not search the coset; they reflect the arithmetic identities `min 3 4 = 3` and `3 + 4 = 7`.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1159_maj_capped_coset_search.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1159_maj_capped_coset_search.md
- statement: "When 2^rank(d0) exceeds the declared budget the Gray-code search stops, returns the lightest weight found with exact = False, and the Rust terminal drops from TypedHarmonic to ClosedResidual"; checked on the 3x4 torus (budget 4, capped weight at least the exact weight) and the 4x4 torus (budget 16).
- scope: "Fixed instances; the upper-bound property of any searched representative is immediate from the definition of the minimum." No Lean theorem is listed. The paper evaluator reports the crate `TypedHarmonic` class as `ClosedResidual` with `native_terminal` kept.
- depends_on: Parent `TFQ-1158` (`MAJ` phi1 syndrome decoding). Downstream `TFQ-1181`. Rust `capped_search_falls_back_and_never_claims_exactness` and `classify`. Cited `the_majorana_problem.md:285-289` and the change log line 19. Source record `MAJ-COMP-BUDGET-CAP`.
- gap: The cap is checked only on those two tori. A stopped search with `exact = False` is an upper bound by definition of the minimum, not a certified distance.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md
- statement: "On the 6x6 tetron torus (V = 36, E = 72, dim H1 = 2, rank d0 = 35) a weight-one residual classifies OpenObstruction within a 100 ms test bound in Rust and Python, and the full coset 2^35 exceeds the 2^20 search budget."
- scope: "The body's 17 ms figure is not recorded in this checkout; the timed residual exits at the syndrome step, so the elimination step is not timed; timing is machine-dependent." The Lean citation is the same `Nat.le_refl` as `MAJ-C3` and "times nothing" (ledger `[FENCED]`). The node is a leaf.
- depends_on: Parent `TFQ-1143`. Prerequisite `MAJ-CAPPED-COSET-SEARCH`. Rust `six_by_six_torus_weight_one_is_open_within_a_tenth_of_a_second` and `tetron_lattice_scaling.json` (`rank_d0 = 35`). Cited `the_majorana_problem.md:291-293` and ledger line 32. Source record `MAJ-C16`.
- gap: The 17 ms figure is absent. The elimination step is not timed. The cited Lean bound does not time the classification, and `2^35` is not searched.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md
- statement: "On the 2x2 tetron torus the column and row logical representatives are distinct cochains with equal zero syndrome d1 w, so the readout M(w) = d1 w is DETECTOR_INADEQUATE for them."
- scope: "Fixed instance; the adequacy of a syndrome-plus-class readout is asserted, not computed." `audit_homology_readout` "returns a constant DETECTOR_ADEQUATE receipt without computation." No Lean theorem is listed. The node is a leaf.
- depends_on: Parent `TFQ-1163` (detector inadequate). Prerequisite `MAJ-TETRON-BETTI-COMPUTED`. Rust `syndrome_readout_is_detector_inadequate_on_the_2x2_torus`. Cited `the_majorana_problem.md:128-139`. Source record `MAJ-COMP-SYNDROME-READOUT`.
- gap: Syndrome-plus-class adequacy is asserted, not computed. The inadequate-readout result is this 2x2 pair only.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1169_maj_kitaev_sweetspot_exact.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1169_maj_kitaev_sweetspot_exact.md
- statement: "On the exact Gaussian-rational 2-mode Fock carrier with t = Delta = 1, mu = 0, the Kitaev Hamiltonian is Hermitian, commutes with fermion parity, commutes with gamma_1 and gamma_4, and the bulk invariant is -1."
- scope: "Fixed L = 2 instance; general L and the BdG spectrum remain imported." No Lean theorem is listed. The witness is "the crate twin, not a test in the paper code directory." Claimed source status `PROVED_LEAN` is not matched by a Lean citation. The node is a leaf.
- depends_on: Parent `TFQ-1167` (import Kitaev chain). Rust `kitaev_chain`, `test_kitaev_chain_properties`, `bulk_kitaev_invariant` in `majorana_fock_algebra.rs`. Cited `the_majorana_problem.md:331-335`.
- gap: General length `L` and the BdG spectrum are imported, not derived. There is no Lean proof of the two-mode commutators in this record.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1171_maj_ising_braid_exact_open.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1171_maj_ising_braid_exact_open.md
- statement: The abstract states that for `B1 = R` and `B2 = F R F` over `Q(zeta16)`, "B1 B2 B1 = B2 B1 B2, F^2 = I and the hexagon equations hold as exact identities." The node status is `OPEN_OBLIGATION`, against a source claim of `COMPUTATIONALLY_CHECKED`.
- scope: The file does not exhibit an exact check. "the paper code checks only Yang-Baxter in floating point." `verify_yang_baxter_braid` uses numpy complex floats and `allclose` at `atol 1e-12`; `verify_quantum_dimensions` uses float `sqrt(2)`. No Lean, Rust, or Python witness is listed in this checkout. The node is a leaf.
- depends_on: Parent `TFQ-1170` (import Ising anyons). Cited `the_majorana_problem.md:342-347` and ledger line 23. Source record `MAJ-ISING-BRAID-CHECK`.
- gap: "Run the identities in exact cyclotomic arithmetic." "`F^2 = I` and the hexagon are not checked in the paper code."

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1172_maj_majorana_braid_yb_exact.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1172_maj_majorana_braid_yb_exact.md
- statement: "For 3 to 10 Majoranas the exact signed-permutation exchange action satisfies b_i b_{i+1} b_i = b_{i+1} b_i b_{i+1}, far commutativity, and composition with its inverse gives the identity."
- scope: "Fixed counts 3..10; this is the Majorana exchange action, not the Ising 2x2 representation." No Lean theorem is listed. The witness audit is empty. The node is a leaf.
- depends_on: Parent `TFQ-1170`. Prerequisite and see-also `DS-QM212-MAJORANA-PROBLEM`. Rust `MajoranaBraidAction` and `yang_baxter_far_commutativity_inverse_and_parity`. Cited `the_majorana_problem.md:342-347`. Source record `MAJ-MAJORANA-BRAID-YB`.
- gap: The Yang–Baxter check stops at 10 Majoranas and does not cover the Ising `2x2` matrices. No audit note says what was rechecked beyond the named Rust tests.

## experiments/z_jhc/dag_derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md

- path: experiments/z_jhc/dag_derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md
- statement: "On the exact 2-mode Fock carrier the parity operator restricts to 2-dimensional even and odd sectors, and restricting gamma_1 to a sector is refused because it mixes sectors."
- scope: "Fixed 2-mode instance; the paper code's ParityAlgebraModel check is floating point." No Lean theorem is listed. The witness audit has no note. The node is a leaf.
- depends_on: Parent `TFQ-1173` (parity observable fence). Rust `test_sector_restriction_and_refusals` in `majorana_fock_algebra.rs`. Cited `the_majorana_problem.md:349-353`. Source record `MAJ-PARITY-SECTOR-EXACT`.
- gap: The split is not shown beyond two modes. The paper-code check is floating point, so it is not the exact carrier claimed in the abstract.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2505_ops_noisy_pr_ncf.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2505_ops_noisy_pr_ncf.md
- statement: On the Bell scenario, for the noisy PR box `e_lam = (1 - lam) PR + lam U` with `U` putting `1/4` on every local outcome pair, "The exact noncontextual fraction is 1/2 at lam = 1/4 and 1 at lam = 1/2, which is 2 lam at both points." The `l1` defect to `conv(A)` is positive at `lam = 1/4` and `0` at `lam = 1/2`, and the global support has 16 elements at both points.
- scope: "The closed form 2 lam for every lam below 1/2 is not claimed." "Tested points only." The Rust tests named in ledger row `L035-B5` "are not run here." A citation does not promote a node, an imported assumption is not a result of this repository, and a gap route marks a link that no source derives. This paper "restates one ledger row."
- depends_on: Parent `TFQ-2503` (`OPS-NCF-LHV-EQUIVALENCE`). Route `OPS-R-NOISY-PR-NCF`. See also `OPS-RUST-RECEIPTS-AND-LIMITS`. Sources: claim ledger `#L035-B5`, the observer-presheaf note `#2.2`, and `foc035_observer_presheaf.py`, which "solves each linear programme exactly and re-verifies the answer with an explicit primal and dual certificate."
- gap: Only `lam = 1/4` and `lam = 1/2` are checked. The closed form for every `lam` below `1/2` is not claimed, and the Rust receipt replay is deferred to `OPS-RUST-RECEIPTS-AND-LIMITS`.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2507_ops_arc_cover_nge_witness.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2507_ops_arc_cover_nge_witness.md
- statement: Existence witness: on the Bell scenario, `e = (1/2)(delta_g1 + delta_g2)` with `g1 = (0,0,0,0)` and `g2 = (1,0,0,1)` has `NCF(e) = 1` and `|G(e)| = 2`. Over the arc cover `{a, a', b}`, `{a', b, b'}`, which omits the context `{a, b'}`, "there are 4 matching families; 2 of them have exactly one gluing in S(M) and 2 have none." So "a noncontextual model can have matching families without a global extension on a cover that omits a context."
- scope: "An existence claim with one witness." Rust classifier names `Unique` and `NoGlobalExtension` are read as exactly one gluing and no gluing, and the Rust test is not run here. The paper restates one copied FOC-035 ledger row. A citation does not promote a node.
- depends_on: Parent `TFQ-2506` (`OPS-MAXIMAL-COVER-DESCENT`). Route `OPS-R-ARC-COVER-NGE-WITNESS`. Ledger `L035-B7`. Recomputed by `foc035_observer_presheaf.py`. Sources include the observer-presheaf note `#2.3`.
- gap: One witness only. The Rust test `a_noncontextual_model_can_still_fail_descent_on_an_arc_cover` is not run in this repository.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2511_ops_parity_cycle_descent_ncf.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2511_ops_parity_cycle_descent_ncf.md
- statement: For `n = 3, 4, 5` and every one of the `2^n` parity-target vectors on the `n`-cycle, if `h` is the exclusive or of the targets, then `|G|` is `2` if `h = 0` and `0` if `h = 1`; the named arc cover has exactly 2 matching families, both with one gluing if `h = 0` and both without a gluing if `h = 1`; and `NCF` is `1` if `h = 0` and `0` if `h = 1`. "That is 8 + 16 + 32 = 56 cases."
- scope: "Finite cases n = 3, 4, 5 only." "the arc-cover and NCF clauses for general n are not claimed." The two clauses proved in Lean for every `n` sit in `OPS-PARITY-HOLONOMY-LEAN`, not here. The Rust test is not run here.
- depends_on: Parent `TFQ-2502` (`OPS-PARITY-HOLONOMY-LEAN`). Route also from `OPS-MAXIMAL-COVER-DESCENT`. Ledger `L035-B11`. Recomputed by `foc035_observer_presheaf.py`. Note section `#2.4`.
- gap: Arc-cover descent and `NCF` are not claimed for general `n`. Only the 56 enumerated cases are recomputed here.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2515_ops_vorobev_path_instance.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2515_ops_vorobev_path_instance.md
- statement: On the path cover `{0,1}`, `{1,2}`, `{2,3}` of four binary measurements, with parity targets `0, 1, 1`, the product formula of `OPS-VOROBEV-THEOREM` "gives a probability distribution on the 16 assignments whose three marginals equal the three given tables exactly, and NCF is 1." The GYO reduction empties the three-context path and the two-context path and does not empty the Bell 4-cycle or a triangle. "This is one instance of the cited theorem, not a check of it."
- scope: "One path cover." The Rust join-tree code and its refusal of the 4-cycle (`NotAcyclic`) are not run here. The theorem itself is the other node.
- depends_on: Parent `TFQ-2514` (`OPS-VOROBEV-THEOREM`). Route `OPS-R-VOROBEV-PATH-INSTANCE`. Ledger `L035-B13`. Recomputed by `foc035_observer_presheaf.py`. Note section `#2.5`.
- gap: One path instance does not check the Vorobev theorem. The Rust refusal of the 4-cycle is not run here.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2516_ops_test_482_repair.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2516_ops_test_482_repair.md
- statement: The repaired Test 482 instances are: a GYO reduction that accepts the path cover `{ab, bc}` and rejects the triangle cover `{ab, bc, ac}`; two rational tables (`p_ab` entries `1/2, 1/6, 1/12, 1/4` and `p_bc` entries `1/3, 1/4, 1/6, 1/4`) that agree on the overlap and glue by `p_ab p_bc / p_b` to a joint of total mass 1 reproducing both tables; and the constraints `a = b`, `b = c`, `a != c` of the triangle parity cover, which have no compatible assignment among the eight. "The earlier version of the source test assigned the literal True and asserted it, so it verified nothing."
- scope: "The source test itself is not imported." As one test with fixed inputs and no edge-case handling it would score `L3` under `SCORING.md`, below the `L4` floor, so it was left out. "other tests of the source file assert literals and are not repaired." "The instances are two fixed covers and one pair of tables." The source unittest (20 tests, exit 0) is not run here.
- depends_on: Parent `TFQ-2514` (`OPS-VOROBEV-THEOREM`). Route `OPS-R-TEST-482-REPAIR`. Ledger `L035-B14`. Recomputed by `foc035_observer_presheaf.py`. Note section `#2.5`.
- gap: The source test was not imported. Other tests in that source file still assert literals and are not repaired. The recomputation is these fixed instances only.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2521_ops_three_role_gate.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2521_ops_three_role_gate.md
- statement: `ThreeRoleGate(scope, admitted_roots)` reads a packet of claim, scope, proposer, evaluator, authorizer, observer, authority root, and policy. On a fixture of 17 cases (15 tests, 33 subtests), every case yields its recorded verdict and reasons; every `RefusalReason` is reached; every verdict carries `authority_effect` None; malformed packets are typed refusals, never a default; two identifiers on one principal give `SHARED_PRINCIPAL`; and "a self_attested_permitted policy gives SELF_ATTESTED, never ADMITTED_FOR_AUTHORIZATION."
- scope: "A shape and separation check on one fixture. It does not evaluate the claim, compute a defect or promote anything, and it is not connected to the Rust evaluator: the observer strings in the fixture are copies of the evaluator's constants, compared as text." No node for WDP chapter 15 exists. Route `OPS-R-THREE-ROLE-GATE-2` is `GAP_NO_DERIVATION` from `TFQ-0329`.
- depends_on: Parent `TFQ-2500` (`OPS-OBSERVER-TUPLE`). See also `TFQ-0328`, `TFQ-0329`, `DS-QM090-092-AUTHORITY-FIREWALL`. Ledger rows `L035-C8`, `L035-C9`, `L035-C10`. Code: `code/rust/src/three_role_gate/lib.rs`, the JSON fixture, and `gate.rs`. The statement also names `code/python/tests/test_three_role_gate.py`.
- gap: "No node states the WDP chapter 15 authority packet; no source derives the three-role gate from the authorization shelf records." The gate does not evaluate a claim or compute a defect.

## experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2522_ops_self_certification_packet.md

- path: experiments/z_jhc/dag_derivations/36_foc035_observer_presheaf/tfq_2522_ops_self_certification_packet.md
- statement: Read as a provenance packet, the sentence "I verified this and certify it" is `(p, p, p)`: one identifier and one principal in the proposer, evaluator, and authorizer roles. "The gate returns REJECTED with the reasons SELF_AUTHORIZATION, EVALUATOR_IS_PROPOSER and EVALUATOR_IS_AUTHORIZER, in that order."
- scope: "The note's reading of this as a single-patch gluing on the role cover with no descent data is prose, and is not computed." The role policy `PairwiseDistinct` "is declared by the regime and not derived from the evidence." "A regime that permits self-attestation gives SELF_ATTESTED for the same packet." `AuthorityEffect` is None. The paper restates one copied ledger row.
- depends_on: Parent `TFQ-2521` (`OPS-THREE-ROLE-GATE`). Route `OPS-R-SELF-CERTIFICATION-PACKET`. Ledger `L035-C6`. Fixture case `i_verified_this_and_certify_it` and `test_self_certification_sentence_is_rejected_on_three_counts` in `code/rust/src/three_role_gate/`. Note section `#3.2`.
- gap: The pairwise-distinct policy is declared, not derived. The gluing/descent reading is not computed. Under a self-attestation regime the same packet is not rejected as `REJECTED`.

## experiments/z_jhc/dag_derivations/cw_migration/source/documentation/experiments/ranking.md

- path: experiments/z_jhc/dag_derivations/cw_migration/source/documentation/experiments/ranking.md
- statement: A six-feature linear ranker trained on 16 tasks was evaluated on all 120 hidden states from 12 held-out four-model tasks and 12 shifted six-model tasks: 5,400 equal-cap trials, observation caps 0, 2, 4, 8, and 16, computation cap 1,024 declared units. "These are mixed finite results, not significance tests or a general learning advantage." Learned ordering is worse than fixed ordering on ordinary cap-4 completion (111/144 versus 117/144) and better on shifted cap-8 completion (183/216 versus 162/216). Unsafe certifications, independent-check failures, incomplete worker-CPU measurements, and processing failures are all 0.
- scope: "No unresolved result is treated as mathematical impossibility." "Public features and tiny synthetic tasks limit generality." The objective predicts teacher cost, not cap-specific success. "No money, physical acquisition price, energy, human labor or institutional welfare is inferred." The proposer boundary "is a process/API boundary for trusted code, not a hostile-code OS sandbox." "Compatibility is not real-world action authority." "The study ranks observation proposals, not hypotheses about real people or autonomous action authority." Replay "reconciles clocks without reproducing elapsed time." The computation cap "uses declared work slots, not a conservative CPU bound."
- depends_on: Protocol `ranking_protocol.md`; evidence under `ranking-publication-20261101`; frozen model hash `4beaf8813a93eaad46c40fba3026a457683db18af0141a2e38a42d208ec5851a`; 18 ranking tests and a 57-test Python suite; two Lean files mentioned as checked. Superseded runs `ranking-reviewed-20261101` and `ranking-20261101` are preserved.
- gap: No general learning advantage is claimed. Repeats are not independent environments. Phase accounts "do not claim complete campaign elapsed time." Hashes require trusted manifest custody. The initial run's name `witness_exhausted` was misleading; later runs use `unresolved_no_affordable_refinement`.

## experiments/z_jhc/dag_derivations/integration/agent4_grade_one_remainder/README.md

- path: experiments/z_jhc/dag_derivations/integration/agent4_grade_one_remainder/README.md
- statement: The worksheet lists 18 grade-one targets. Five rows reuse existing owners (6300, 6301, 4905, 7108, 7110); the rest have a new constructive proof or a replay of a finite computation. For `OWE-4048`, the singleton structure cannot satisfy Model A or the later formulas C0 and C0-0 on Volume I v2.1 PDF pages 11, 26, and 38. For `OWE-7605`, "The universal conjunction in the intake is false." For `OWE-4892`, a finite Möbius window through 1,000,000 "makes no asymptotic claim."
- scope: `OWE-4892` makes no asymptotic claim, and including 1 changes both the maximum and its unique maximizer. `OWE-4048`, 4892, 4899, 4902, and 4905 "None requires a solution to the licensor or carrier-selection problem." The separate Lean audit compares two proofs of the same Boolean equality, and "Only the generic proof uses classical choice." The DAG's constructive entry cites the direct proof. Omitting the repository argument replays checked-in excerpts rather than the live Git object.
- depends_on: `manifest.tsv`; succession ledger at 19L57G1 `217130a` for `OWE-6300` / `OWE-6301`, with `DER-134`, `DER-139`, `DER-106`; source reconciliation for `OWE-4892` and kernel `scanned_bound`; archived evaluator `ir_wiring.py` for `OWE-7605`; PFP revision `8050c669` for `OWE-6387`, `OWE-6376`, and `OWE-6399`; Volume I PDF SHA-256 `5c5a9fcaab88ca0c5d03ff6fe764d599d4ec30c06b8498166a56cdd997a6aa8a`. Original links from `OWE-117` and `OWE-07`.
- gap: The README does not itself prove the 18 rows; it points at the worksheet and replays. `OWE-4892` has no asymptotic claim. The licensor and carrier-selection problem is untouched. H1–H13 in C055 are literals, with H0 on a separate performed gate path.

## experiments/z_jhc/dag_derivations/integration/computation_2026-11-11/REPORT.md

- path: experiments/z_jhc/dag_derivations/integration/computation_2026-11-11/REPORT.md
- statement: The 2026-11-11 computation wave restates a route from primitive difference through Boole, Shannon counting, word rewriting, Turing rewriting, diagonal halting, authorization machines, and P/NP over a declared cost model, as 670 new core-only Lean 4.33 theorems in `propext` and `Quot.sound` only. "P versus NP is not settled here. Every P or NP statement in this wave is relative to a declared cost model." The degenerate `fnModel` satisfies the cost-model laws with P = NP. `DER-188` is about a declared allowed class of deciders. The open question is `OWE-51`.
- scope: The Turing-machine instance of the cost laws is owed (`OWE-54`), and equivalence with standard P and NP is owed (`OWE-62`). Reading `DER-188` as undecidability by computable deciders needs `OWE-63`. `OWE-56` fresh-mark supply attaches only to operational realization claims; the carried theorems use Lean `List` and do not use it. The NONCLAIM ledger excludes the reported 2026 ETH refutation, several readings (certificate as payment, sign problem as passage from Z to Z/2), and computational irreducibility ("no theorem"). Nothing is deleted. No `Classical.choice`, no `sorry`, no Mathlib.
- depends_on: Atlas `090_computation_complexity_pvnp/` at omega_codex `416cd759`; legacy TFQM `fdf9bbd6`; `DER-182` through `DER-194`; `OWE-51` through `OWE-63`; `DER-01` at the start of the route; `DER-108` for the `Realises` premise of the reworked C06 headline; reviews in `REVIEW_LEDGER.md`.
- gap: `OWE-51` is open. `OWE-54`, `OWE-55`, `OWE-57` through `OWE-63` are owed or open, including the TM cost semantics, the fixed interpreter, uniform quantum circuits and BQP (`OWE-60`), and the complex-host QCV remainder (`OWE-61`). Instantiating the cost-model laws does not give the standard classes.

## experiments/z_jhc/dag_derivations/integration/computation_2026-11-11/REVIEW_LEDGER.md

- path: experiments/z_jhc/dag_derivations/integration/computation_2026-11-11/REVIEW_LEDGER.md
- statement: This is one row per reviewed slice of the computation wave on PR #41. Verdicts before rework are `VERIFIED` for C03, C05, C07 (Lean), and C10, and `PLAUSIBLE` for C01, C02, C04, C06, C08, C09, C11, and C13. C00 (`Computation.Rewriting`, `DER-182`, 5 theorems) "had no separate review." No slice is marked refuted in the table. Jeremy's review records that "instantiating `CostModel` does not give the standard classes" because `fnModel` satisfies every law and has P = NP, and that the diagonal theorem "is about an allowed class, not computable deciders."
- scope: Draft states were not hashed when reviewed, so the reviewed state is named by its draft, not by a digest. C00 has no own review. `DER-188` "forbids reading it as unconditional undecidability." `OWE-56` is not inherited by every unbounded computation: "List semantics need no fresh-mark supply," and the supply label is attached only to operational realization claims. A mutation timeout is `INCONCLUSIVE`, not a kill. Receipts that bound only the module and direct imports were insufficient.
- depends_on: Nodes `DER-182` through `DER-194`; modules `Computation.Rewriting` through `Computation.FaultToleranceRecurrences`; owed bridges `OWE-54`, `OWE-62`, `OWE-63`; upstream nodes `TFQ-0381` and `DER-138` were an objection on C04 and were corrected; recurrence tests named per slice, including `fnModel_PEqualsNP` and `bool_fixed_interpreter_fixture`.
- gap: C00 still has no separate adversarial review of its own. Class equivalence remains owed as `OWE-62`. The computable-decider bridge remains owed as `OWE-63`. From the next wave on, a review row must record the digest of the exact file it read; this ledger does not have those review-time digests.

## experiments/z_jhc/dag_derivations/integration/grade2_agent3/README.md

- path: experiments/z_jhc/dag_derivations/integration/grade2_agent3/README.md
- statement: "The 22 assigned rows give 18 native discharges. Two recovered claims have counterexamples. Two bounded source computations still require an endogenous declaration or policy change at OWE-07." The counterexamples are `OWE-6342` (both PFP judges accept distances 3, 3, 3, 2, but the fourth example is `[[8,3,2]]`, not a judge-checked `[[8,2,2]]`) and `OWE-6352` ("A blanket rejection over 20 rays is false"). A Boolean authority flag is quantified over; "A physical mechanism supplying it is an additional term."
- scope: `OWE-4406` "does not construct" the survivor bits "from the inert inscription." `OWE-4409`: "The archive supplies no five-way independence theorem." `OWE-4410`: field inverses, continuous phases, and time interpolation are additional terms. `OWE-4421` "grants no physical import." `OWE-4825` is "results for two explicit matrices." `OWE-6343` "does not implement the promised general linear-system certificate," and budget exhaustion can return `UNKNOWN`. `OWE-4869` and `OWE-4870` stay open: the choices are "in a declared policy space."
- depends_on: Anomalon revision `f5473170`; PFP `8050c669` (C022, C024, C027); 19L57G1 `217130a`; discharges `DER-33000` through `DER-33018` and `DER-16435`–`DER-16438`; Lean `Reasoning.GradeTwo.RouteBridges` and `SourceChecks`. Receipts bind Lean 4.33.0.
- gap: `OWE-6342` and `OWE-6352` are open as counterexamples plus partial repairs. `OWE-4869` and `OWE-4870` still need an endogenous declaration or policy at `OWE-07`: "Its incoming motivation supplies no selection rule."

## experiments/z_jhc/dag_derivations/integration/grade_one_agent_4/README.md

- path: experiments/z_jhc/dag_derivations/integration/grade_one_agent_4/README.md
- statement: "The second Agent 4 batch closes sixteen rows. Twelve theorems are registered in one scoped Lean module. Four more rows match earlier registered proofs." Among the numerical claims: the May table gives 9 at index five and its formula gives 10; three tags suffice to distinguish three marks and one Boolean coordinate fails; positive denominator `q` rules out `p² = 2q²`; retained mass for weights 1, 2, 3, 4 at indices 0 and 2 is `2/5`; in the three-valued algebra, "half joined with its negation is half."
- scope: The twelve new declarations use only the kernel dependencies listed per name. Among the four matches, translation uses `propext`, the two direct numerical and truth-table matches use no axioms, and the graph result uses `propext` and `Quot.sound`. The README does not claim a general May formula, a general tag theorem beyond three marks, or excluded middle in the three-valued algebra.
- depends_on: `results.tsv`; `Reasoning.FiniteRecoveryChecks`; `GradeOneAgent4/Matches.lean`; `FiniteReadoutLaws`, `ThreeValuedSemantics`, `PresentationObligations`; source reviews dated 2026-11-06; `PregenesisWdpBridgeObligations.lean`; targets `OWE-4861` through `OWE-4865`, `OWE-4910`, `OWE-4911`, `OWE-4951`, `OWE-4959`, `OWE-4982`, `OWE-6308`, `OWE-6320`, `OWE-6015`, `OWE-6023`, `OWE-6311`, `OWE-6337`.
- gap: The May table and its formula disagree (9 versus 10 at index five). A different increment schedule agrees through index four and then gives 8 where the printed sequence gives 9. The receipt, not this README, is the dependency census.

## experiments/z_jhc/dag_derivations/integration/rust_source_review_2026-11-12/pass2/slice_10_contracts_types_solvers_s10_part_01.md

- path: experiments/z_jhc/dag_derivations/integration/rust_source_review_2026-11-12/pass2/slice_10_contracts_types_solvers_s10_part_01.md
- statement: This pass-2 reading of the old AutoP compiler (13 files, 10,930 lines, Anomalon `auto_p` at `cdbd787a9f`) concludes: "The compiler confirms the old-ideas reading: AutoP checks parse shape and declaration-graph shape. No stage reads, reduces or checks a statement." Counts: SKIP 5, REFERENCE 3, SUSPECT 5, PORT-NOW 0, FILLS-GAP 0. In `boundary_check.rs`, "H2 is a count of missing proof lines" and "A proof line is never read."
- scope: Nothing was built or run in the legacy repo. Most files end with a dead `BoundaryRecord` block that "checks nothing about the module it sits in." Mutation-accounting comments "are a literal, not a measured result." Numbers from the three stub modules are placeholders. `cubical_trace.rs` is not a chain complex: the file's own test has `d2 = [1 1]` and `d1` the 2×2 identity, so `d1∘d2 ≠ 0`. `SovereignParadox` is "a coincidence of two counts" that can make a module executable where either defect alone would not. `--strict` "exits non-zero only on a parse failure, never on a Coal verdict," so "97 files pass" means "97 files parse."
- depends_on: Old-ideas note `old_ideas_autop_and_simplex_cosmos.md`; stubs reviewed in `s10_part_03`; nearest Codex complexes `DER-13` / `DER-30`; authority-band shape `DER-189`, `DER-190`. No Codex match in `code/python`.
- gap: "A Codex checker should make finding 2 impossible by construction: a proof slot holds a term the checker can read, or the declaration is marked as owed." Named cycles must handle any length and directed edges. No PORT-NOW and no FILLS-GAP row. Hardware lowering (old-ideas A13) stays "design, no artifact."

## experiments/z_jhc/dag_derivations/integration/tfqm/computation.md

- path: experiments/z_jhc/dag_derivations/integration/tfqm/computation.md
- statement: "TFQM's C1–C8 chain starts with supplied separated marks, rewriting rules and an unbounded supply of blanks. It represents a Turing machine configuration as a word. For a represented configuration, the machine halts exactly when rewriting reaches an irreducible word." For program code `c` and input `n`, `halts_iff_eval_dom` identifies halting of the fixed TM0 on the paired encoding with membership in the domain of `Nat.Partrec.Code.eval c n`, and `nfReach_not_computable` "establishes undecidability of reaching some irreducible word from the encoded start." Both historical axiom entries list `propext`, `Classical.choice`, and `Quot.sound`. The source "explicitly leaves P versus NP, fault tolerance for the supplied quantum model, and the NP–BQP relation open."
- scope: Recovering the evaluator's output from a halted TM0 tape, and deciding reachability to a particular fixed target, are separate open questions. `encoded_instance_reduction` takes a `Primcodable` alphabet and a computable `startWord` map as terms. A table still running at the 20-step census bound "has no eventual halting verdict from this check." Three pages display `OPEN` where the registry says `OPEN_OBLIGATION`. This transfer "checked the files and evidence without starting Lean."
- depends_on: TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`; 44 records and 44 routes; `GenesisCompUniv.lean`; `ComputationC7EncodedInstanceReduction.lean`; open nodes `tfq_2607`, `tfq_2616`, `tfq_2617`. Of 44 nodes: 18 `PROVED_LEAN`, eight conditional, eight open, four imported assumptions, three definitions, three computationally checked. Rust census: all 18 unit tests passed, and all 6,561 two-state two-symbol tables were compared for 20 steps.
- gap: P versus NP, quantum fault tolerance, and the NP–BQP relation stay open. Output recovery and fixed-target reachability stay open. The 20-step census is not an eventual-halting verdict. The headline theorems use `Classical.choice`.

## experiments/z_jhc/dag_derivations/integration/tfqm/computation_authorization.md

- path: experiments/z_jhc/dag_derivations/integration/tfqm/computation_authorization.md
- statement: "TFQM records TFQ-1328 through TFQ-1364 trace what a report, machine trace or terminal decision can establish on the terms supplied for it." On a supplied proposal type and validity predicate, a sound and complete terminal acceptance bit decides validity. If that predicate has no total decider in the allowed class and the acceptance bit belongs to the class, this rules out such a terminalizer. A Boolean fixture also gives a finite closed terminalizer. Of 37 source nodes, 18 are `PROVED_LEAN`, six computationally checked, six definitions, one imported assumption, and six open.
- scope: Rice's theorem for a Turing-complete language "remains an imported result." The six behavior entries use `propext`; the six predicate evaluations also use `Classical.choice` and `Quot.sound`. The implication from closed two-sided terminalization to acceptance completeness lists no axioms. Four of five selected historical results list `propext`. The finite examples and the Mathlib halting bridge "have their own terms." The AIT-DTM0 record "leaves universality open and sets the selection flag to false."
- depends_on: TFQM `be848a5c`; paper `authorization_incompleteness_theory.md`; `terminal_authorization_boundary_models.lean`; `ComputabilityDtm2InputRequestPlanned.lean`; `CarrierAdmissionGate.lean`; `ComputabilityRiceTheoremImport.lean`; open questions linked from `tfq_1338_auth_g5_global_computability_lift.md`. All 37 pages match source blobs. Three additional replay receipts record exit code zero.
- gap: Six questions stay open: running an encoded input request, the global computability lift, the primitive-difference quotient bridge, selecting the carrier, the Rice/Gödel application, and simulation by the finite rule machine.

## experiments/z_jhc/dag_derivations/integration/tfqm/computation_viability.md

- path: experiments/z_jhc/dag_derivations/integration/tfqm/computation_viability.md
- statement: The 14 QCV records ask "whether repair can keep up with the noise and overhead it introduces." For a nonnegative initial backlog, gain below one, positive repair efficiency, and sufficient fresh supply, the queue has bounded backlog. If errors are nonnegative, each repair level obeys the stated squaring recurrence, coefficients are bounded by `C`, and `max(C,1)p_0 < 1`, then for every rational workload `L ≥ 0` and tolerance `ε > 0` there is a level `k` with `L p_k ≤ ε`.
- scope: "Whether a physical device supplies these terms simultaneously remains open." The graph has seven Lean-proved nodes, two definitions, two imported results, one conditional certificate, and two open questions. Stage 28's open Majorana locality node is an input to the open physical-satisfiability question. Both backlog certificates use `propext`, `Classical.choice`, and `Quot.sound`. This migration checked bytes and axiom lists without running Lean. All 23 Rust exact-arithmetic tests passed.
- depends_on: `quantum_computation_self_obstruction.md`; `NoisyComputationViabilityCertificate.lean`; `tfq_1326_qcv_physical_satisfiability_open.md`; 14 routes and six external inputs; Rust `qc_self_obstruction.rs`.
- gap: Physical satisfiability of the certificate's terms together remains open. Two of the 14 questions are open. The Lean certificates were not re-run in this migration.

## experiments/z_jhc/dag_derivations/integration/tfqm/everett_proof_sources.md

- path: experiments/z_jhc/dag_derivations/integration/tfqm/everett_proof_sources.md
- statement: The two archived papers cite finite results about readouts and records: "two inputs with identical path weights can have different readouts after mixing," and a decoder theorem states when the output can be recovered from a report. "These results use specified amplitudes, readout maps or equivalence relations. The physical interpretation remains an additional choice." `phase_damping_coherence_three_steps` states that twice the real off-diagonal entry after three damping steps equals `(3/5)^3`; the Rust test obtains `27/250`.
- scope: This pass "ran zero Lean builds." Several cited declarations have no matching axiom report (`fiber_exceeds_global_gauge_orbit`, `beam_splitter_interference_expansion`, `sorkin_third_order_interference_vanishes`). The status of `L1-IMP-COMPLEX-FIELD` changes from `CONDITIONAL` to `PROVED_LEAN` between the November 1 DAG and the migration pin, but "The statement still supplies the real, complex or quaternionic matrix-carrier restriction and the composite dimension condition." The structured axiom table for the damping theorem lists a different declaration than the module build output, which reports `propext`, `Classical.choice`, and `Quot.sound`.
- depends_on: `everett_measurement_archive.md`; `everett_proof_sources.json`; node `DS-QM094-EVERETT-RELATIVE-STATE-CONTACT`; Lean 4.35.0 and the pinned TFQM Mathlib revision; modules including `PhaseFiber`, `InterferenceDeficit`, `ReportFiberDescent`, `FiniteQFTAndGravity`.
- gap: The physical reading is not fixed by the finite readout theorems. Three named declarations have no matching axiom report in the scanned receipts. The damping theorem's historical report and its build-output axiom list do not name the same declaration.

## experiments/z_jhc/dag_derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md

- path: experiments/z_jhc/dag_derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md
- statement: This is a list of wrong or weaker claims in TFQM and PFP Rust sources, checked by exact recomputation from 2026-11-11 to 2026-11-12. "Do not build on the left-hand reading." Examples: the cubic hypercharge trace coefficient is `(3 - N_c)/4`, not `(3/4)(3 - N_c)`; the classical-6j enumeration has 1207 Biedenharn–Elliott tuples, not 814, and all 1207 satisfy the identity; `rank_Q d_2` for `UD_2(K_5)` is 15, not 7, with `b_1 = 6` over `Q` and `H_1 = Z^6 ⊕ Z/2`; the q-Racah level-2 symbols differ from the catalog Ising F in 6 entries and are not gauge-equivalent, though both satisfy the pentagon.
- scope: The checking modules "are not on main." They are parked unregistered on branch `claude/project-thread-0lequq`, commit `ee5bba9`. Several "computations" are literals (Mednykh products, Stone–von Neumann census, pentachoron fields, MUB `scaled_overlap_d4`). The Čech F2 reported dimension "is not H¹." A gcd of 1 does not imply a valuation exists. Bloch contraction does not characterise dissipation. The path-separation floor quoted as an entrywise max is false; the source computes an entrywise l1 floor. The sphere lemma needs squares modulo 4, not modulo 8. The Ising check uses float quantum dimensions at tolerance `1e-12`.
- depends_on: Named sources include PFP `wdp_joint_continuum.rs` (DER-181 `neville_at_zero` agrees with `20241820/7`), `loss_curvature.rs`, TFQM anomaly dossier, classical-6j record, `ising_f`, Mub4 notes, and `Mub4GaloisFieldContextuality.lean`.
- gap: The corrections are not registered on main. Census prose cites a Python implementation absent at the pinned revisions. `FrontierClassical6j` claimed an invariance the record said was unchecked; recomputation finds S and P invariant under all 24 symmetries, which is a checked repair sitting outside the source record.

## experiments/z_jhc/dag_derivations/lggr/11_archive_papers/papers/028.md

- path: experiments/z_jhc/dag_derivations/lggr/11_archive_papers/papers/028.md
- statement: Paper 028 is "A broad synthesis. Its finite flag/fiber results can be reused, but this paper is not a theorem that computation or halting creates authority." Coverage is `NOT_A_WHOLE_PAPER_DERIVATION`; "whole-paper subsumption not established." "HaltStatus.authority is an enumeration constructor, not the dependent Authority_D object." Registered source assertions: 57. `AuthorityEffect: None.`
- scope: "no general dominance, scaling, benchmark-transfer or retry-probability result follows from the finite flags." Definitions, policy rules, and empirical records "do not become mathematical theorems by porting their checkers." "A candidate is not an imported premise or a newly checked derivation edge." The path search finding no same-named manuscript "is a path search result, not proof that equivalent content is absent." This review does not assert a newly verified Zenodo publication state. FA-D5, FA-D6, and FA-D7 are `RELATED_ONLY` to `DER-189` and `DER-190`: those boundaries do not construct `Authority_D` or prove the inherited LLM propositions.
- depends_on: LGGR monograph at `5a132051`; Omega remote main `53b5e882`; `DER-189`, `DER-190`, `DER-05`, `DER-162`. Retain FA-D3A, FA-D3B, FA-D3C, and FA-D4.
- gap: "No complete derivation of this source assertion was established at the pinned Omega revision" for the `NOT_ESTABLISHED` rows, including FA-D3A, FA-D3C, FA-D4, and the fifteen inherited LLM claims, which "require their own homes/evidence." FA-D4 minimality stays open. Fiber splitting shared with `DER-05` and `DER-162` still "require[s] a direct adapter."

## experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/campaign.md

- path: experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/campaign.md
- statement: "Both round trips now hold for finite table presentations on specified carrier and readout enumerations with decidable zero." Decoding returns the entire explicit isomorphism. Re-encoding returns both words up to a syntactically generated relation. Both inverse laws hold for the XOR self-identifications on a supplied one-rule language. "`checkedDecode_encode` proves the 350-D forward round trip for any isomorphism between the specified presentations." For every `n`, two chronological words of indexed swaps on `Fin n` are related exactly when their decoded maps agree at every point. "OWE-350 stays open at the rule that would select an interpretation and a congruence for general R7 presentation paths."
- scope: `bit_only_cannot_decode` rules out recovering every XOR isomorphism from its successful acceptance bit. The Rust enumerator checks three specified tables, not arbitrary tables. "Neither chosen enumeration nor this particular instruction schema is supplied by `ReachCertificate.check_sound` alone." "A finite-table construction alone still leaves this bridge open" to Cubical Agda's set-valued presentations. The source "still owes the rule that identifies these joins with a native R7 equality judgment." The endpoint pair `[0]`, `[1,1]` failed under the fixed rules. Trust basis is `{propext, Quot.sound}`; `related_append` reports no axioms. Eight congruence declarations were checked under Lean 4.33.0: `sound`, `rel_iff_maps`, `compatible_append`, `inverse_laws`, and `three_symbol_order` use only `propext`; `encode_after_decode`, `checked_encode_after_decode`, and `keeps_congr` also use `Quot.sound`.
- depends_on: `PresentationTransportBoundary.lean`, `ReachCertificate.lean`, `WitnessedUnivalencePrice.lean`, `FiniteRelabelingWords.lean`, `FiniteRelabelingCongruence.lean`, `ObserverIdentity.agda`. Baseline `b63540db`. Tasks 350-A through 350-F.
- gap: "Identify which rule lists and transports earlier R7 terms actually authorize." A constructive return map for arbitrary tables is still needed. "Its identification with native R7 certificate equality remains open." "A source-grounded encoding and both round trips for that original domain" are missing. Pointwise reach still needs an object-language account of presentation transport.

## experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/disjoint_interchange.md

- path: experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/disjoint_interchange.md
- statement: "Two swaps at disjoint occurrences can execute in either order." On the word `1212`, move lists `[(0,0), (0,2)]` and `[(0,2), (0,0)]` both reach `2121` and accept, with native rewrite counts 969 and 971; `[(0,0), (0,0)]` fails at prefix `21` and is refused after 518 rewrites. For any finite words `P`, `G`, and `S`, both orders of the two `12 → 21` sites reach `P · 21 · G · 21 · S`. "`disjoint_transport`" identifies the entire explicit presentation isomorphisms, "even though their native execution costs differ."
- scope: "The move lists themselves are distinct." The counts "belong to these three tapes and this stepper." "A native equality on certificate histories, and completeness of disjoint interchanges for those histories, remain separate questions. OWE-350 stays open." Reusing the left offset immediately after the left move "always encounters 21 and leads to native refusal." Of six printed declarations, `at_site` uses only `propext`; the other five use `propext` and `Quot.sound`.
- depends_on: Rank 15 for `DER-702` rule `12 → 21`; `DER-14901` fixed 278-rule machine; `R7DisjointInterchange.lean`; `ReachCertificate.lean`; `ReachCheckerAsReach.lean`; `R7NativeBoundary.lean`; `WitnessedIdentityGroupoid.lean`. Baseline `34910544`. Lean 4.33.0. Three executable guards passed.
- gap: Native equality of certificate histories, and completeness of disjoint interchange for those histories, are not proved. `OWE-350` stays open.

## experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/native_boundary.md

- path: experiments/z_jhc/dag_derivations/owe_350_r7_presentation_paths/native_boundary.md
- statement: "The fixed DER-702 swap transports the names present in a word whenever the raw paired readout must stay fixed." If that readout fixes every raw pair, the explicit isomorphism is unique, and concatenating accepted tapes composes the maps. "On an explicit infinite presentation, every partial decoder from finite R7 input words misses an automorphism." Dropping the raw-readout requirement on the same accepted move changes the answer from `[1,2]` to `[2,1]`. At `x = 1`, the double swap `(1 2)(1 2)` and the empty word return the same point, but "no single move list certifies both sides of this cancellation."
- scope: The named-mark denotation and fixed raw readout "are additional terms." The point-test lift is not literal certificate equality. "OWE-350 remains open for an internal path judgment on its intended domain." The diagonal "does not select a code" for the missed automorphism. "The Agda equivalence concerns paths inside its Cubical host." Of 15 printed declarations, `swap_reach_names`, `wire_decoder_misses`, and `no_wire_roundtrip` use only `propext`; the other twelve use `propext` and `Quot.sound`. `lake build +Computation.R7NativeBoundary:olean` passed under Lean 4.33.0.
- depends_on: `DER-702`, `DER-14901` (278-rule outer machine), `R7NativeBoundary.lean`, `FiniteRelabelingWords.lean`, `FiniteRelabelingCongruence.lean`, `ObserverIdentity.agda`, `campaign.md`. Sources read at `6b0eac9d`, matching baseline `cb6c5f29`.
- gap: "The missing term is a native equality judgment on accepted certificates and a theorem identifying it with the generated equations." For the full set-valued claim, "a different representation and the native equality governing it still need a source."

## experiments/z_jhc/deepseek.md

- path: experiments/z_jhc/deepseek.md
- statement: The file is a model reading of a Lean argument, not a check. It first says a containerless type cannot be presented as a container without a choice: `no_invariant_selection` is false for an invariant pick on `U0`, and `occurrence_iff_ends` is only a `Nonempty` equivalence. It then says a witnessed irreflexive relation precedes `U0`. After the line "but WIR cannot precede U0," the same file concedes that claim: "WIR cannot precede U0" because a witnessed edge names ends, and "A choice cannot precede the symmetry it breaks." The last ordering it writes is bare assertion `A1` (unsound: `selfdiff_consistent`), then `A1i` by irreflexivity, then two siblings: symmetrize to `U0`, or orient to the witnessed relation.
- scope: The file says the orbit "is discrete, not continuous" and `oneOrbit` "is a Prop coverage, never a path." It says the definitional order `D2` then `S2 := Sym D2` "is not foundational order." It does not run Lean. The two halves of the file contradict each other on what precedes `U0`. Theorem names are narrated (`occurrence_iff_ends`, `Ends.ofLabel`, `selection_orients`, `no_witness_on_subsingleton`); this markdown does not prove them.
- depends_on: Names `PointedInitiality`, `PrimitiveDifference.lean`, `PrimitiveCore`, `Ends`, `PtdRel`, `UnorderedOccurrence`, `MapClass`, `orient`, `BinarySelection`, `DecidableEq`, `UniqueChoice`. No file path in this repository is cited.
- gap: The file does not decide the precedence. Its own earlier section asserts the relation the later section withdraws. It leaves `U0` and the witnessed relation as "siblings" whose Type-level passage still needs `DecidableEq` or `BinarySelection`, and it does not exhibit that passage as a checked theorem.

## experiments/z_jhc/fugu.md

- path: experiments/z_jhc/fugu.md
- statement: The reply says "U0 is already the bare two-element distinction. Weaker specifications exist, but no unique predecessor follows from the axioms." "On H itself, no symmetry-respecting deterministic update is irreversible." The boxed operational requirement is "a specified directed transition is to count as an allowed step." Under a stated minimality criterion, unordered two-copy configurations give three states and a unique symmetry-respecting non-injective update `T`, with relative behavior "equal → different → different." "The original swap symmetry never breaks."
- scope: "There is no absolute weakest admission until allowed extensions are specified." "If all enlargement is forbidden, the impossibility result on H is the final answer." "No further numerical cost follows from the axioms." "no static mathematical structure... makes an update occur merely by containing a map." `D` alone cannot certify an earlier event without the initial condition `E`. The prompt forbids an external observer and pre-assumed Boolean labels; the reply does not claim a Turing machine, a tape, or a programmable computer.
- depends_on: The prompt's `U0`: carrier `H` with a free involution and one orbit. No prior file or DAG node is named.
- gap: The directed transition "must be explicitly admitted" and "is not forced to execute by U0." If breaking the original symmetry is demanded, "genuinely asymmetric additional data remains unavoidable." The latch records that at least one update occurred only if the initial condition is the equal class, and it does not record how many.

## experiments/z_jhc/gemini_carbon_high.md

- path: experiments/z_jhc/gemini_carbon_high.md
- statement: The file states, in its own wording, that "Computation isn’t a Turing tape you get for free out of the box; it’s a sequence of finite local rewrites where every resource and rule is explicitly priced in," and that "Classical outcomes are just path sums without minus signs," while a quantum computation is "the exact same sum over finite histories" except the weights "are allowed to have minus signs and discrete phases," so two paths can "sum to zero." Turing completeness "explicitly pay[s] for an unbounded supply of fresh scratch space." The same carrier, pairing, and runtime cost can flip a `P = NP` verdict when the legal grammar changes.
- scope: No infinite continuum or complex Hilbert space is required for the definition. Rule 30 and Rule 110 "break that specific linear shortcut—but breaking one algebraic shortcut doesn't prove no shortcut exists." The Chalmers overlap is a shared schema, not yet "one theorem that gives you results in both places." The note ends by asking whether `2^n` scaling hides a cost for depth-equalization, and the requested "publication-ready prose" is not in the file. A trailing "Yes" does not supply that rewrite.
- depends_on: Named mechanisms: Rule 90 over `F_2`, Kraft counting, time-hierarchy diagonalization, cyclotomic QFT, `Q[ζ_8]`, `LocalGlobalObstructionSchema`, and "witnessed second end" erasure. No repository path is cited.
- gap: Whether the cost model charges for depth-equalization when boundary weights are read as Born probabilities is unanswered. Whether the shared obstruction schema proves a theorem in both the circuit and the interferometer settings is unanswered. Rule 30/110 non-linearity is not a hardness proof.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/OmegaOne.agda

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/OmegaOne.agda
- statement: In safe Agda without K, an `Edge` record names two endpoints in order and carries `R first second`. Given irreflexivity, reversal, and a unique neighbor, every walk from the seed's first endpoint ends at one of those two endpoints, and both are reachable. If a path from the seed reaches every occupant, the module builds inverse maps `name : X → Bit` and `occupant : Bit → X`. The comment states: "The zero of name is the first endpoint supplied in seed." Module `TwoCycles` keeps a second disjoint two-cycle: a walk from the first edge to the second edge's first vertex is empty.
- scope: "An assertion of mere existence cannot be passed as this record without a rule extracting those endpoints." "Without this input the preceding statements concern only the component." The theorem "takes no byte receipt and supplies no rule interpreting occurrence of `<>` as any of those data." "No library imports." It does not claim global minimality; the two-cycle shows connectivity is an extra input.
- depends_on: None named inside the module. The companion README points this file at the four-vertex control and at `OWE-203`, whose orbit witness sits in Lean `Prop`.
- gap: The edge input "contains the endpoints as ordered data, which pays for the bit names." The proof does not extract an orientation from a merely propositional orbit witness. Dropping connectivity leaves a second component unclassified by the first edge.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/README.md

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/README.md
- statement: "A received `<>` supplies less than U0." On the repository's terms, two parties can identify two different byte values in one frame, but calling them all the occupants of an intended carrier needs an interpretation and coverage. Lean shows a local proposition (a symmetric edge of a partner) follows from any repository `U0` without decidable equality, and a three-point carrier with the sole undirected edge `0—1` satisfies that proposition and "has no possible U0 structure on that same carrier." The checker accepts `mark` on frame `[60,62]`, `edge` on the same two distinct names in either order, and `whole` only when both rosters are exactly those two names. "On two agreed edge sheets, arrow equality turns on the declared comparison term (`endpoint` vs `history`)."
- scope: "The local conclusion is strictly weaker than classifying the entire carrier." "A third occupant omitted by both parties leaves this exact input intact. OmegaOne still accepts the finite roster claim." The checker "consumes two records without authenticating their authors or performing a handoff." "These checks do not authenticate physical senders, derive elapsed time or physical kinematics, prove global coverage of an external carrier without an independent total faithful interpretation, prove general refinement of Python's JSON parser in Lean, or promote any claim to a DAG node." Fugu's authenticated adapter and Alloy trial "remain proposals." `endpoint` equates `[3,8,3]` with `[3]`; `history` calls them different; an omitted reading is refused. A merging rename `3 ↦ a, 8 ↦ a` keeps `mark` and fails `endpoint_distinctness`.
- depends_on: `DER-9148`, `OWE-203`, `DER-801`, `DER-800`, `DER-802`, `OWE-01`; `OmegaOneHandoff.lean`, `OmegaOnePaths.lean`, `OmegaOneSubstitution.lean`; `OmegaOne.agda`, `TruncatedEdge.agda`; `UnnamedStructure.lean`, `ApartFirst.lean`; source revision in the receipt `34910544`. Replays: 30,000 Lean/Python sheet cases; 146,410 path inputs; 10,890 substitution cases. Axiom reports: no `Classical.choice`, no `sorryAx`.
- gap: "Extend witnessed renaming from a single agreed edge to a multi-edge presentation (two edges sharing a vertex) to test whether local non-merging on each edge suffices or whether global vertex-overlap coherence is an additional required term." "Both wordings leave open which parties or occupants the agreed record denotes." "A case for a larger kernel would need a specific additional judgment."

## experiments/z_jhc/owe_05_bundle/codex_omega_one/TruncatedEdge.agda

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/TruncatedEdge.agda
- statement: In safe Cubical Agda, an unpointed `U0` has a swap that is an involution and fixed-point-free, and a one-orbit witness only as `∥ Σ X (λ a → Cover a (swap a)) ∥`. "The presentation exports no choice of a first occupant." Truncation's `squash` makes inhabitation a proposition, and "Neither operation below projects a point of A from its truncation." `Forget` maps that `U0` to a `LocalEdge` of the partner graph. On carrier `Three` with constructors `first`, `second`, and `hidden`, and link only `out`/`back` between the first two, `local-only` is a `LocalEdge` and `no-U0 : U0 Three → Empty`.
- scope: The comment says the converse is refuted "on the same carrier, for any proposed global swap." Truncation does not yield a chosen center. The module does not interpret bytes or a handoff. It is a refutation of expanding this three-point local edge to a `U0` on that carrier, not a classification of every carrier.
- depends_on: None named beyond Agda cubical primitives. The README says this is the independent Cubical map of an unpointed `U0` into a truncated distinct edge, and the rejection of every `U0` expansion of the three-point carrier.
- gap: The orbit center "stays truncated." A local edge does not produce a `U0`. No choice of a first occupant is exported from the truncated cover.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_prompt.md

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_prompt.md
- statement: The prompt asks what, if anything, can be more primitive than `U0` and `<>` "while still licensing the same observable result between the parties," and whether a checker called OmegaOne would buy a rule the existing hosts cannot express. It instructs: "Give the strongest defensible answer, including a case against building it," and "Do not claim absolute minimality." "You have not executed the proofs."
- scope: The prompt distinguishes an unoriented single occurrence from a boundary event, two byte positions, an oriented pair, and global coverage of `X`. It says merely deleting involution would repeat `DER-801`. An unseen third occupant can preserve every indexed bit and equality test. "Neither source by itself identifies an original, performed occurrence." "Terms obtain between the parties. Do not start with an omniscient external observer."
- depends_on: Repository revision `34910544298f5798ba48bbb7c90ab14c186c427c`. Named: `OWE-203`, `DER-801`, `DER-800`, `DER-802`, `DER-9148`, `DER-9149`, `OWE-01`, Cubical Agda observer-presentation paths, and the outer R7 rewrite machine.
- gap: The prompt itself supplies no proof. It asks for one compact proposal and one refutation, returned as JSON fields `claim`, `artifact`, `falsifier`, and `remaining`, and says the proofs have not been executed.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_receipt.json

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_receipt.json
- statement: This is a provider receipt, not a mathematical claim. Job `U0-MARK-OMEGAONE`, stage `propose`, state `CANDIDATE`, HTTP 200, model `fugu-ultra-v2.0`, status `completed`. It records input tokens 1,041, output tokens 11,966, orchestration input 17,625, orchestration output 40,456, and charge 1,665,990 in "estimated micro-USD at the campaign rates, including reported orchestration tokens." `bound_sse.terminal_verified` is true and `terminal_status` is `completed`. Response id `resp-e3eca8b200ca`.
- scope: `incomplete_details` is null, but state remains `CANDIDATE`. The charge unit says the figure is an estimate. The receipt does not contain the proposal text, a proof, or a verdict that the proposal is true. `service_tier` is null.
- depends_on: `prompt_sha` `277bdcb693988e343fbfdd94abdfe944b506759ef4f8f8824b7f1895b35bcda2`, `prompt_file_sha256` `57d34be22be1383bf95e11d74e512074fbb0b92d562de969cdf27c4372445563`, `output_text_sha256` `aa4f10f711f9cfa4f3c2f76774168646132954641e3e94a7e1281c8d6220fe85`, `source_revision` `34910544298f5798ba48bbb7c90ab14c186c427c`.
- gap: The receipt binds a completed stream to hashes and an estimated charge. It does not accept the candidate. Whether the returned text answers the prompt is not stated in this JSON.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_reply.json

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/fugu_reply.json
- statement: The returned `claim` says: "a symmetric relation with a propositionally inhabited distinct edge is strictly weaker than U0 while licensing the same scoped, unpointed between-parties observation. Bare `<>` licenses only a boundary mark." The comparison is `B ≺ C` when a uniform carrier-preserving interpretation of `C` into `B` preserves `Occ(k)`, but some `B`-model has no `C`-expansion on that carrier. Model `M3` with carrier `{a,b,c}` and only the edge `a—b` satisfies `Occ` and "cannot expand" to a `U0` on that carrier. "OmegaOne could provide a small inspectable profile, but no result unavailable to existing hosts, so it should not be built for expressiveness."
- scope: "This is not absolute minimality." "STATUS... The sketches and checks below were not executed." "Repository statements are supplied premises... not independently verified excerpts." "`Classical.choose` can select one noncomputably, so this is not an absolute logical prohibition." Alloy "cannot establish unbounded non-definability." "From the two bytes alone no implementation can infer identity, intended carrier, delivery, causality, freshness, absence of a third occupant, endpoint orientation, or global coverage." Hidden `C` is unobservable to the v0 occurrence request, which therefore still accepts.
- depends_on: Premises pinned at `34910544298f5798ba48bbb7c90ab14c186c427c`, including `DER-9148`. The object rule is two reports `send(A,B,k,[60,62])` and `recv(B,A,k,[60,62])` with distinct ids, distinct parties, and bindings. No Lean file is executed in this JSON.
- gap: The `remaining` list is: compile the Lean and Cubical sketches without `sorry` or `admit`; verify the repository facts against the pinned commit; "Specify the authentication/binding adapter and run the bounded Alloy and Lean/OmegaOne conformance checks." The `falsifier` is one differing accept/reject between OmegaOne v0 and Lean `decide` on the enumerated finite set.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/omega_paths.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/omega_paths.py
- statement: The module compares two parallel paths on one agreed OmegaOne edge. It returns `equal` when the reading is `endpoint`, or when the two vertex lists are identical; otherwise, if both lists are nonempty integer paths that stay on the agreed ends, alternate, and share start and end, it returns `different`. Any other shape, a reading other than `endpoint` or `history`, or an edge the `omegaone.accepts` checker refuses, returns `refused`.
- scope: The script prints one word and exits 1 on `refused`, 0 otherwise. It does not prove a category law, authenticate sheets, or interpret a byte frame beyond calling `accepts`. Duplicate JSON fields and recursion errors are refused. It does not record that a particular fixture was run.
- depends_on: `omegaone.accepts` and `omegaone.unique_fields`. The required keys are exactly `sheets`, `reading`, `left`, and `right`.
- gap: Endpoint equality collapses distinct alternating histories that share ends. The module does not decide which reading the parties have supplied; an omitted or unknown reading is only a refusal.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/omega_subst.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/omega_subst.py
- statement: The module checks substitution along a witnessed renaming and localizes the first failure. After the source edge is accepted and both sheets carry the same map on both endpoints, a renamed edge with `sigma(p0) = sigma(p1)` is refused at `endpoint_distinctness` before any path comparison. Disagreed tables are `renaming_sheet_mismatch`. A missing reading is `reading_omitted`. When the renamed paths stay on distinct images, the renamed verdict is `equal` if the reading is `endpoint` or the renamed lists match, and `different` otherwise, with `verdict_preserved` true only when that equals the source verdict.
- scope: `renamed_mark` is recorded `passed` once the source edge and the agreed renaming pass, including in the merge refusal. The script does not authenticate authors. It returns exit 0 only when `verdict` is `accepted`. Malformed keys, leading-zero nat keys, empty string targets, and non-atom targets are `malformed_renaming` or `malformed_input`. It does not claim the Lean correspondence by itself.
- depends_on: `omegaone.accepts` for `edge` and, when both rosters are present, `whole`; `omega_paths.compare` for the source verdict. Required fields are `sheets`, `left`, `right`, and `renaming`.
- gap: Renaming is one map on the two endpoints of a single agreed edge. The checker does not test two edges that share a vertex, and a merge can keep `renamed_mark` and `renamed_endpoint_membership` while `edge`-level distinctness fails.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/omegaone.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/omegaone.py
- statement: The checker accepts a JSON record with exactly two sheets. Both must share a nonnegative integer scope and frame exactly `[60, 62]`. Claim `mark` then accepts. Claim `edge` accepts only when both edges are two-element sets of the same two distinct nonnegative integers, in either order. Claim `whole` accepts only when each roster's set of names is exactly that endpoint set. Anything else prints `refused` and exits 1.
- scope: A third roster name makes `whole` fail while `edge` can still pass. Sheets with no edge field support only `mark`. The checker does not reject an occupant omitted by both rosters, because that occupant is not in the input. It does not authenticate authors. Duplicate JSON fields raise and become `refused`. Floats and booleans are not natural numbers.
- depends_on: None. The object language is this file's three claims. The companion README states the Lean replay of the same predicate; this file only defines the Python side.
- gap: Agreement on the two names is not an interpretation of an external carrier. "Adding an instruction that always asserts coverage" is not in this checker; coverage of a larger carrier is simply invisible.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/replay.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/replay.py
- statement: The script asserts the handoff examples in process: reversed edges `[0,1]` and `[1,0]` with matching rosters accept `whole`; adding roster name `2` keeps `edge` and refuses `whole`; a frame-only pair accepts `mark` and refuses `edge`; a duplicate `claim` field makes `omegaone.py` print `refused` and exit 1. It then builds every sheet from scopes `{0,1}`, frames `[[60,62],[62,60]]`, five edge options, and five roster options, and requires each Lean row symbol to match `accepts` on all three claims.
- scope: The script is a comparison harness. It does not itself print a stored pass. A mismatch raises `AssertionError`. The Lean command is `lake env lean --run replay.lean` with cwd two parents up from this file. It does not check path equality or renaming.
- depends_on: `omegaone.accepts` and a sibling `replay.lean`, which is not in this bundle directory listing. The product is 2×2×5×5 = 100 sheets, and the script asserts `len(rows) == 3 * len(sheets)` before comparing pairs.
- gap: The harness does not authenticate a handoff, and it does not include the path or substitution kernels. A recorded "30,000" agreement is the companion README's report of this panel, not a number printed in this source.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_paths.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_paths.py
- statement: The script replays path receipts and exits unless the Python decisions equal the Lean table and the SHA-256 of the decision table equals `replay_paths.sha256`. On `roundtrip.json`, the named controls require `reading=endpoint` to be `equal`, the file's own history reading of `[3,8,3]` against `[3]` to be `different`, a repeated left path to be `equal`, and unknown reading, a non-alternating `[3,3,3]`, a start mismatch `[8]`, an empty path, an off-edge vertex `13`, a non-integer, a missing edge, an omitted reading, and an extra field to be `refused`. Duplicate JSON and a truncated `[` must make `omega_paths.py` refuse.
- scope: `--python-only` skips Lean and checks only the archived digest. The panel is finite: words of length 0 through 4 over `{3,8,13}` on five sheet pairs, plus even-index prefixes of a 34-step alternation on the two agreeing sheet orders. It does not prove the two-sided inverse criterion. A digest mismatch raises "decisions differ from the archived Lean replay."
- depends_on: `omega_paths.compare`, `roundtrip.json`, `replay_paths.lean` (invoked unless a table or `--python-only` is passed), and `replay_paths.sha256`.
- gap: The script does not store the decision counts in source; it prints them when run. It does not cover renaming. Fifteen named controls plus three command-line wires are the fixed checks in the source (`return len(variants) + 3`).

## experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_paths.sha256

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_paths.sha256
- statement: The file is a single digest, `8e46590045fa2243aad5713353fae82209b7883fd52d50471be638f9463c31bf`. `replay_paths.py` reads the first whitespace-separated token and refuses if the SHA-256 of its decision table differs.
- scope: The file does not say which table was hashed, does not contain the decisions, and does not record a Lean axiom list. A matching digest is not itself a proof of path equality.
- depends_on: The consumer is `replay_paths.py`. The companion README reports this same digest for the path replay.
- gap: Nothing in this file identifies the hashed bytes or the Lean revision. Custody of the digest is external to the file.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_subst.py

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_subst.py
- statement: The script compares substitution verdicts and failure codes with Lean and refuses unless the decision digest matches `replay_subst.sha256`. Its named controls assert: renaming `3↦a, 8↦b` under history accepts with both verdicts `different` and renamed edges `[["a","b"],["b","a"]]`; the same map under `endpoint` accepts with both verdicts `equal`; an omitted reading refuses at `reading_omitted` while renamed endpoint distinctness still passes; merging `3↦a, 8↦a` on `[3,8,3]` versus `[3]` refuses at `endpoint_distinctness`, with source verdict `different`, renamed mark and membership passed, whole failed, and left path steps failed; the same merge on `[3]` versus `[3]` still fails distinctness but both path-step judgments pass; disagreed sheets refuse at `renaming_sheet_mismatch`.
- scope: `--python-only` skips Lean. `--write-sha256` is refused unless live Lean agreement is in use. Boolean targets, empty strings, and a leading-zero key `03` are `malformed_renaming`. A missing renaming entry is `missing_renaming_entry`. The script does not authenticate senders or extend the map to two edges.
- depends_on: `omega_subst.evaluate_substitution`, `replay_subst.lean`, and `replay_subst.sha256`. Renaming panels include identity, swap, `{3↦10,8↦20}`, the merge `{3↦10,8↦10}`, a one-key table, and a cross-sheet disagreement.
- gap: The panel size is computed at run time and is not a literal in this file. The controls are one edge with endpoints 3 and 8. Global overlap coherence for two edges is not in the suite.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_subst.sha256

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/replay_subst.sha256
- statement: The file is a single digest, `77480ec0cfd09962fd3edbf7c7a83fb18103c270ad4bfa6ece436290217b3ed0`. `replay_subst.py` treats a different digest of its decision tokens as failure.
- scope: The file does not name the panel, the Lean revision, or a theorem. Matching it is a byte check of a replay table, not a proof that renaming preserves judgments.
- depends_on: The consumer is `replay_subst.py`. The companion README quotes this same digest.
- gap: The hashed payload is not in this file. The digest does not say whether live Lean was run when it was written.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/roundtrip.json

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/roundtrip.json
- statement: The file is an input receipt, not a verdict. Two sheets share scope `7` and frame `[60, 62]`, with edges `[3, 8]` and `[8, 3]`. The reading is `history`. The left path is `[3, 8, 3]` and the right path is `[3]`.
- scope: There is no roster, no renaming, and no verdict field. The file does not say that the paths are equal or different. `replay_paths.py` uses this object as the history control that its checker must call `different`, but that expectation is in the script, not in this JSON.
- depends_on: Consumed by `omega_paths.py` and `replay_paths.py`. The README's table pairs this shape with the history row.
- gap: The receipt supplies no comparison rule beyond the string `history`, and it does not record which parties performed the handoff.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/subst_merge.json

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/subst_merge.json
- statement: The file is an input, not a verdict. Both sheets share scope `7`, frame `[60, 62]`, and roster set `{3, 8}`, with edges `[3, 8]` and `[8, 3]`. The reading is `history`, the paths are `[3, 8, 3]` and `[3]`, and both renaming tables send `3` and `8` to `"a"`.
- scope: The JSON does not say the substitution is refused. The companion checker `replay_subst.py` asserts that this merge shape fails at `endpoint_distinctness`. This file alone does not record that failure.
- depends_on: Consumed by `omega_subst.py` and named in the README as the merging example `(3, 8) ↦ ("a", "a")`.
- gap: The two endpoints are identified by the renaming. The file does not supply a second edge or a rule that would make the merged names a legal edge.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/subst_valid.json

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/subst_valid.json
- statement: The file is the non-merging twin of the merge fixture. The sheets, frame, history reading, and paths match `subst_merge.json`, but both renaming tables send `3` to `"a"` and `8` to `"b"`.
- scope: The JSON contains no verdict. `replay_subst.py` asserts that this history packet is accepted with both verdicts `different` and renamed edges `[["a","b"],["b","a"]]`. That assertion is not stored here.
- depends_on: Consumed by `omega_subst.py`. The README names it as `(3, 8) ↦ ("a", "b")`.
- gap: The fixture is one agreed edge and one history comparison. It does not test endpoint reading, an omitted reading, or a second edge.

## experiments/z_jhc/owe_05_bundle/codex_omega_one/support.smt2

- path: experiments/z_jhc/owe_05_bundle/codex_omega_one/support.smt2
- statement: In SMT-LIB logic `UF`, constants `a`, `b`, and `h` of an uninterpreted sort are declared, with `a` distinct from `b` and an undirected edge only between them. The file asks three satisfiability questions and comments the expected answers: a third distinct occupant is `sat`; every element having a neighbor, together with a third occupant, is `unsat`; the coverage assertion by itself is `sat`.
- scope: The comments are the file's expected answers, not a Z3 transcript. "Model identity and the declarations below are supplied by the SMT host." The script does not prove the comments. It does not mention bytes, parties, or `U0` by name.
- depends_on: None inside the file. The README says an independent Z3 4.13.3 run returns `sat, unsat, sat`.
- gap: The file does not record that Z3 was run. Full support of this one edge is consistent only when no third occupant is asserted; the host still supplies domain identity and quantification.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/CLAIM_LEDGER.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/CLAIM_LEDGER.md
- statement: `OWE-05` (`PG-R-GAP-DIAMOND-TO-ROOT`) is `OWED` and `OPEN_PROOF_OBLIGATION` on terms `pg_r_gap_diamond_to_root_terms`. Across all 16 binary relations on `Bool`, irreflexivity and an off-diagonal inhabitant hold exactly for `D2`, `D2rev`, and `S2Bool`; directed orientation selects `D2` and symmetric apartness selects `S2Bool`. On `Unit`, no relation is both irreflexive and inhabited. The ledger's own sentence is: "The semantic license to supply the occurrence remains open." `DER-9167` states that a path on three occupants and two disjoint edges agree on every within-occurrence equality question and differ on a shared end, and that "No predicate of the complete local answer table classifies touching."
- scope: The directed root-cut "belongs to the oriented route." "The U0 floor in DER-800 uses a supplied free orbit. Directed normalization still requires selection." "Receipt supplies no exterior object or authority." `OWE-05` has zero Lean declarations and zero Rust checks in this ledger row. `DER-9167` holds on `S0_lean_core_host` supplied by `OWE-01` and "remains open" for binding and coverage of a received mark. The inventory before the edge-without-nodes addition counts 4 derivation-text files, not the later module.
- depends_on: Inputs via `motivates_bridge`: `OWE-02`, `DER-56`, `DER-58`, `DER-9143`, `DER-9148`, `DER-9149`, `DER-9150`, `DER-9155`, `DER-14100`. `DER-9167` uses `DER-9140`. Theorem name in the owed statement: `bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction` and `indexed_unit_relation_and_profile_irrefl_obstruction`. The source keeps the label "admission" in that theorem name and in "owed admission."
- gap: `OWE-05` "Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`pg_r_gap_diamond_to_root_terms`) plus a source-bound verification receipt." The bipartite endpoint split `S1` stays an explicit owed item. `DER-9167` does not bind a received mark.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/README.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/README.md
- statement: The question is: an instrument receives bytes `3C 3E` (`<>`); "What entitles the parties to treat that event as one unordered occurrence with two distinct ends?" "A positive result would construct that interpretation from the stated presentation terms and preserve it under exchanging the ends. Choosing which end comes first is a separate operation." The quoted grade-5 basis is: "The 16 relations and singleton obstruction price a supplied occurrence but provide no semantic licence for supplying it (requires OWE-02)."
- scope: "The singleton can interpret the frame-only interface." Without coverage, the table `[false, true]` can name `a` and `b` and miss `c`. "Replacing the two byte positions by two semantic endpoints already spends the distinction." "A replay that begins with two endpoints still belongs to the conditional route." "Two arbitrary expansions of a byte string settle little." Full success is a source-justified licence; the useful negative result is two models of the same receipt rules with the same observable trace and different occurrence verdicts. Week 26 is a plan through 2027-05-21, not a delivered proof.
- depends_on: `DER-9148`, `DER-9149`, `DER-9150`, `DER-56`, `DER-800`, `OWE-02`, `pg_r_gap_diamond_to_root_terms`, `FirstThings.inscription_underdetermines_floor`, `UniqueFibers`, row 462 of the effort worksheet at commit `bb729bda`, grading file SHA-256 `e39066eb3d18de05ddf1caf8220537ebe95b2b249b05dbbb203cbd1f436d7458`.
- gap: "Full success requires a source-justified licence for the occurrence." The program's last milestone is still to "Deliver the exchange-invariant construction, the verified countermodel on a named interface, or the first unproved inference." "Recommend a DAG status only on that evidence."

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/campaign.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/campaign.md
- statement: "An accepted indexed report transfers to every occupant of an intended carrier X when its supplier exhibits a covering map and binds the reports along it. The resulting occurrence is unique in `Prop`." On the frame-and-scope interface, `frame_and_scopes_do_not_classify` uses `Bool`, which admits an unordered occurrence, and `Unit`, which admits none. `no_swap_equivariant_selector` says complementing `(false, true)` is the same unordered occurrence, so an equivariant returned `Bool` would equal its own complement. The triangle has one common filling, no global Boolean colouring, and partners that would send occupant 0 to both 1 and 2.
- scope: "The first missing source term remains a rule licensing the supply of that interpreted carrier and report from the presented mark." "The owner does not construct X from the frame." `indexedEndpoint` "does not require coverage. Transferring uniqueness to all of X does." The Rust panel of sizes 1–4 has 692 interpretations and exactly four with both coverage and binding. "No minimality is claimed for this panel." A hostile singleton reading of the whole `DER-9149` licence "fails the true-fiber existence term." `DER-56`, `DER-800`, `DER-14100`, and `DER-9155` "None of these starting points furnishes the missing receipt-to-carrier rule."
- depends_on: `OccurrenceCoverage.lean`; `DER-9148`, `DER-9149`, `DER-9143`, `DER-9150`, `OWE-02`, `DER-58`, `DER-56`, `DER-800`, `DER-14100`, `DER-9155`. Source revision `b63540db`. Fifteen Lean theorems: two observation theorems use no axioms; three triangle theorems report only `propext`; the other ten report `propext` and `Quot.sound`. One Rust test passed all 692 configurations.
- gap: "the original semantic licence remains open." The countermodel "covers precisely the frame/scope interface." `oriented_edge_does_not_cover` shows the sole directed edge of `Fin 3` from 0 to 1 leaves 2 outside, so one witnessed pair does not cover the carrier.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/chart_gluing.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/chart_gluing.md
- statement: "Once a scope-matched table has been accepted and every indexed report agrees with its entry, DER-9149 licenses the intended carrier exactly when the index covers every occupant." `bound_license_iff_coverage` is that equivalence. For any accepted frame, adding `none` with report `false` preserves indexed values and indexed equalities and puts two occupants in the new false fiber, so the two interpretations "disagree even on `Nonempty (Unnamed.UnorderedOccurrence X)`." On supplied two-ended charts, a square admits a common filling and a Boolean readout and fails a unique partner; a triangle admits the filling and fails the colouring, and the charts at 0 require both 1 and 2.
- scope: "Even comparing all indexed bits and every pair of indexed occupants leaves this coverage undecided." "No claim that all quotient occupants belong to one partner orbit follows from these criteria." The two classifier theorems quantify over every predicate of the indexed Boolean function and indexed equality. "A separately witnessed count of all occupants, a coverage certificate, or readings off the index enlarge this interface." Statements use the OWE-05 chain at `6b0eac9d`. Lean 4.33.0 checked 18 theorems; six use no kernel axioms, three use only `propext`, one uses only `Quot.sound`, and eight use both.
- depends_on: `DER-9148`, `DER-9149`, `OWE-02`, `DER-58`, `DER-9150`, `OccurrenceChartGluing.lean`, `OccurrenceCoverage.lean`, `ReceiptAdmission.lean`, `ReceiptPartnerIncidence.lean`, `IncidenceIdentity.lean`, `BoundaryReceipt.lean`.
- gap: "Starting from the presented mark, which act by the parties supplies the intended `X`, its report, the index interpretation, and evidence that the index covers everyone in scope?" The traced owners "assign that act to the supplier." More tests among the same indexed occupants cannot provide it.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/README.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/README.md
- statement: "Take one stroke. Within it, two positions can be told apart." "`Without nodes` means the starting syntax takes no type of world occupants and no assignment of its ends to occupants." A path on occupants 0, 1 and 1, 2 and two disjoint edges on tags A and B "give identical answers to every local question" and "disagree on whether there is any common end." "No predicate of the full local answer table can classify touching correctly in both models." Exchange of the Boolean spellings preserves every local answer, and neither spelling is fixed by exchange.
- scope: "The formal token supplies no evidence that an event happened." Mapping both ports to the unique occupant of a singleton makes the unequal-port answer fail. "A conventional graph edge on the empty vertex type would require an endpoint in that type, which Lean rules out." "Genesis already proved that a witnessed irreflexive relation has distinct ends on a supplied carrier." This syntax "supplies neither a carrier of participants nor coverage of one." "Even a demonstrated junction between two strokes would answer a different question." "Minimality among possible languages and an origin for any occurrence remain open."
- depends_on: `DER-9167`; `EdgeWithoutNodes.lean`; `DER-9140` / `IncidenceIdentity.lean`; Genesis `PrimDiff.lean` at 19L57G1 `fe2c96fd`; `UnnamedStructure.lean`; `mark_byte_positions.md`. Fugu consultation 19, response `resp-823bb86505cf`. Seven theorems: five with no reported dependencies, `path_has_one_junction` uses `propext`, `no_local_junction_classifier` uses `propext` and `Quot.sound`.
- gap: "Receiving the bytes of `<>` still leaves open which occupants the parties mean and what justifies coverage." `OWE-05` stays open. The occurrence index, binary arity, and local equality rule are explicit inputs, not derived from the mark.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/lakefile.toml

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/lakefile.toml
- statement: The file is a Lake project named `omega_codex`, version `0.1.0`, with `defaultTargets = ["LocalContrast"]` and one Lean library `LocalContrast` whose roots are `IncidenceIdentity` and `WitnessedDifference.EdgeWithoutNodes`, source directory `lean4`, build directory `.lake/edge_without_nodes`.
- scope: It does not state a theorem, a proof, or an axiom list. It does not say the build was run.
- depends_on: The named roots `IncidenceIdentity` and `WitnessedDifference.EdgeWithoutNodes`. The companion `lean.json` records a scoped lakefile digest.
- gap: The package pins no toolchain in this file. Building it is not a result recorded here.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/lean.json

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/edge_without_nodes/lean.json
- statement: The receipt says `"verified": true` for `lean4/WitnessedDifference/EdgeWithoutNodes.lean`, source SHA-256 `465012b4306b211659e898c9d84be20f42e4cad575bd6c976ebb873e3e368f96`, toolchain `leanprover/lean4:v4.33.0`, `theorems_checked` 7. Allowed axioms are `Quot.sound` and `propext`. Five declarations have an empty dependency list; `path_has_one_junction` uses `propext`; `no_local_junction_classifier` uses `propext` and `Quot.sound`.
- scope: The receipt's own scope string is "Lean core module and theorem dependency census; no legacy project build, physical execution, or global minimality claim." The import closure lists only `IncidenceIdentity.lean`. It does not restate the mathematical claim of the seven theorems.
- depends_on: Direct import `lean4/IncidenceIdentity.lean` at SHA-256 `a5c728a468813862e12b37cafb5ee9a4c62c81f256dca0e8a6975e493305ecbd`. `scoped_lakefile_sha256` `30c2153e5a7c3258d0b2ef4ab7d3b3f5fd0c25d11cd1af13b0c5b0e1a2845a1c`.
- gap: The census is not a global minimality claim and not a physical execution. It does not discharge `OWE-05`.

## experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/mark_byte_positions.md

- path: experiments/z_jhc/owe_05_bundle/dag_owe_05_occurrence_license/mark_byte_positions.md
- statement: Rank 14. "An accepted frame has exactly two byte positions. Position 0 reads `3C` and position 1 reads `3E`." On the fixed carrier `X = Bool`, interpretations A and B keep the same frame, receipt, event, scopes, and offered bit list, both pass coverage, agreement, and the licence, and they assign opposite occupants to byte 0. `handoff_cannot_name_first` says any decoder correct on A returns `false` and any decoder correct on B returns `true`. In that class, zero additional binary answers fail on both rows; one answer naming the occupant at byte 0 suffices, and `bound_pair_from_position_zero` rebuilds the index and the report from it.
- scope: "This one-bit bound assumes the named two-occupant carrier and the report-binding terms. It does not pay for establishing them on an arbitrary carrier." `separate_transfer_terms` drops each transfer term: reading every occupant as `false` still covers `Bool` and disagrees at byte 1; keeping the bound reports and adjoining `none` preserves agreement and loses coverage. The test convention labels an octet `true` exactly when it equals `3E`, so the accepted frame maps to `[false, true]`. Indexed reports alone coincide; a report of a named occupant would distinguish the rows.
- depends_on: `DER-9148` (`receive_exact`, `BoundaryReceipt.lean`), `DER-33` (`presentedStep`, `AdmissionReplay.lean`), `DER-9149` (`acceptsIndexed`, `ReceiptAdmission.lean`, `bound_license_iff_coverage`), `MarkBytePositions.lean`, `chart_gluing.md`. Source revision `34910544298f5798ba48bbb7c90ab14c186c427c`. `accepted_byte_trace`, `byte_positions_apart`, and `bound_pair_from_position_zero` report `propext`; the other four declarations also report `Quot.sound`.
- gap: "OWE-05 remains open at the act that attaches those byte positions to the intended occupants under a complete report."

## experiments/z_jhc/owe_05_bundle/grade5_campaign/README.md

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/README.md
- statement: "This experiment asks which parts of OWE-05, OWE-10, OWE-350, OWE-10601 and OWE-10702 follow from their recorded terms." "All five parent obligations are open." Ranks 14–18 have checked results; ranks 19–28 remain open. All thirteen earlier investigations have checked results, retained here as acceptance checks rather than as new proofs. Fugu attempt 16: Lean verified a weaker retention condition and a right inverse into `X` given explicit lifts; an integer example excludes that repair on that carrier. The ledger records 13 OpenAI requests at an estimated $1.838061 with $0 held. Two of four Fugu requests completed, with 19,227 reported input/output tokens and 121,984 additional orchestration tokens. Baseline and guard each scored 2/2 on two held-out panels, "an observed gain of zero at $0.032974 for all four calls." The repair stage has zero recorded repair calls.
- scope: Usage for the two disconnected Fugu requests is unknown. The campaign has no matched local-only trial measuring time saved. "Native operad mining, native mode dispatch, WF26 activation and external antibody promotion remain unperformed for these five." The run commands and the private state directory `/workspace/shared/grade5-campaign-live` are operational; they are not a discharge of the five parents. A next PFP experiment would transfer the 05-C coverage guard to a held-out OWE-10702 sector claim; that transfer is not a result in this file.
- depends_on: `next_15_targets.md`; `thirteen_targets.md`; the five campaign reports for `OWE-05`, `OWE-10`, `OWE-350`, `OWE-10601`, `OWE-10702`; `runner.py`; `RetainedSourceRepair.lean`; `provider_checkpoint.json`; `trial.json`; the campaign-evidence README and pilot registration.
- gap: The five parent obligations stay open. Ranks 19–28 remain open. Native operad mining and the proposed OWE-10702 sector transfer are unperformed.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/__init__.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/__init__.py
- statement: The module docstring is "Resumable bounded search for the Grade 5 task packet." The file contains no further definition.
- scope: It states no search bound, no theorem, and no checked result.
- depends_on: none named
- gap: The search procedure is not in this file.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/__main__.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/__main__.py
- statement: The CLI is "a local research coordinator." `accept` is documented as "import independently checked evidence; never update the derivation DAG." On the released graph, a non-`PFP-` manual accept must match the released artifact and receipt after `source_provenance` is dropped. A canonical evidence index "requires exactly 32 mathematical task IDs." `run` refuses an existing attempt journal unless `--resume`, and it refuses a budget outside $0–$50 or an output cap outside 64–16384 tokens. `PFP-F` prints `LIVE_PILOT_VERIFIED` only when scored and input-verified counts are both 4 of 4. `recover` requires an ambiguous attempt and a response id matching `resp_[A-Za-z0-9_-]+`, and it refuses the Fugu route. Read-only `inspect` records: "The local stream is the evidence source. Sakana GET retrieval has not been validated for this route."
- scope: `inspect` does not modify the journal, reconcile spend, or load a credential, and it refuses a receipt whose stored graph differs from the checkout. Checkpoint copies insert `spend_role` `checkpoint`. Evidence paths must be relative repository files of at most 1 MiB with suffix `.md`, `.json`, `.tsv`, `.txt`, `.lean`, `.rs`, or `.agda`. A changed DAG claim hash or support digest is refused. `conditional_for` may name direct successors only.
- depends_on: `consult`, `packet` (`GRAPH`, `digest`, `encode`, `get_graph`), `runner.finish` and `run`, `state` (`RELEASE_GRAPH`, `authoritative_db`, `bind_input`, `exclusive`, `handoff`, `history`, `import_receipt`, `incoming`, `phase`, `used`, `validate_receipt`), `stream_journal.inspect_stream`, `providers`, `dag/derivation_dag.json`, and the pilot `live` module for `PFP-F`. `DEFAULT_INDEX` is `GRAPH`'s parent joined with `campaign_evidence/index.json`.
- gap: The coordinator binds evidence and can dispatch paid work. It does not update the derivation DAG and does not discharge the five parent obligations. A manual accept that differs from the validated released row is refused.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/consult.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/consult.py
- statement: "One operator-selected continuation per leaf in the authoritative spend journal." A consultation must name a mathematical leaf and must not start with `PFP-`. The output cap must lie in 64–16384 and the spend limit in 0–50,000,000. One consultation row is allowed per job. A continuation is only the latest measured truncation: state `NEEDS_INSPECTION`, HTTP 200, a provider id, a charge, status `incomplete`, reason `max_output_tokens`, and exact model, usage, response id, raw digest, and prompt digest, on the original route. A fresh consultation requires a checked local residual (`remaining` nonempty, or `evidence` equal to `checked-residual`) and prior task evidence. Fugu accepts only effort `xhigh`; other routes accept `xhigh` or `max`. The appended instruction is: "Give the shortest checkable derivation you can. Bound the search to one lemma. If a term is missing, identify that exact term immediately."
- scope: Real transport calls `require_authority`. A missing credential, a model absent from the catalog, a recorded `Retry-After` still in the future, a second consultation, a route change, or the same effort at a cap no larger than the truncated request are refused. A POST that raises is recorded `AMBIGUOUS`. If `begin` returns none, the call refuses because the consultation would exceed the cumulative OpenAI spend ceiling. The function prints an attempt number; it does not treat the reply as a proof.
- depends_on: `providers`, `packet.digest`, `packet.encode`, `packet.source_packet`, `runner.finish`, `runner.make_request`, `state.begin`, `state.incoming`, `state.provider_reset`, `state.record`, `state.require_authority`, `stream_journal.bound_sender`.
- gap: The module returns an attempt number for one lemma or for a named missing term. It does not close the leaf and does not supply the missing term.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/fugu_stream.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/fugu_stream.py
- statement: "Decode a single Fugu Responses SSE stream; recovery belongs to the attempt journal." `read_response` journals the first response id, then returns the terminal response object's JSON. "Partial deltas never become an answer. The provider's usage, including any absent fields, passes through untouched." Terminal event names are `response.completed`, `response.incomplete`, `response.failed`, and `response.cancelled`, and the object's `status` must equal `completed`, `incomplete`, `failed`, or `cancelled` respectively. An event may be at most 8 MiB and the stream at most 64 MiB. A response id must match `resp[-_][A-Za-z0-9_-]{1,200}`. `FuguStreamError` is an `OSError` whose docstring says: "The caller must reconcile this attempt without automatically repeating its POST."
- scope: A stream that ends early, finishes at `[DONE]` without a terminal response, switches identifiers, mismatches event type or status, or exceeds a byte limit raises `FuguStreamError`. The decoder does not retry the POST and does not treat a partial delta as an answer. It states no mathematical claim.
- depends_on: none named. The caller supplies `on_response_id` and may supply `on_chunk` for exact wire bytes through the terminal event.
- gap: Recovery of a stream that never reaches a bound terminal response belongs to the attempt journal. The returned JSON is the provider object, not an accepted proof.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/next_15_targets.md

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/next_15_targets.md
- statement: Ranks 14–28 continue the first thirteen results for the same five open OWEs, at proof baseline commit `05547b05`. Rank 14: the accepted positions read `3C` and `3E`; two covering, correctly bound Boolean interpretations of the same handoff disagree about the first occupant; on that fixed carrier one additional binary answer reconstructs the index and report. Rank 15: both disjoint rewrite orders take `1212` to `2121`; native checks reached acceptance in 969 and 971 rewrites; repeating offset 0 reached refusal in 518. Rank 16: the periodic scalar Cayley step preserves the amplitude sum; two walk steps plus `DER-15000`'s row-scaling on the upper component, row 0, give the exact flipped state. Rank 17: the C4 settings realize both lifts with forward words of lengths 0–3 and repeat at four; overlap matching flips the bit after four steps and restores it after eight. Rank 18: the finite checker recovers spin ½ and 3 from amplitudes at one and six sites, distinguishes a spin-1 state from a nonzero spin-0 singlet on two sites, and rejects zero and an explicit mixed-sector input. "These five modules print 49 Lean declaration audits in total." Reported dependencies are drawn from `propext` and `Quot.sound`. Ranks 19–28 "remain proposed investigations."
- scope: The rank 14–18 rows name a first outstanding term each; they do not close the parent. Rank 18's earlier acceptance test asked for normalized Casimir values 3 and 48; the checked-outcome row does not say those two numbers were the whole result. Ranks 19–28 are questions and acceptance tests. "The parent verdict depends on whether that term is available on its original carrier." This file does not rerun the 49 audits. The OmegaOne experiment is cited separately.
- depends_on: `thirteen_targets.md`; commit `05547b05045bb9df000909bf22699ced7629dc5c`; `mark_byte_positions.md`; `disjoint_interchange.md`; `site_control.md`; `c4_reachable_lifts.md`; `spin_before_area.md`; and the Lean and campaign files linked from the rank tables, including `BoundaryReceipt.lean`, `ReachCertificate.lean`, `R7NativeBoundary.lean`, `WalkReachableObservations.lean`, `RetainedSourceRepair.lean`, and `SpinSubsetArea.lean`.
- gap: Rank 14 still lacks the original carrier, coverage, and binding. Rank 15 lacks a native equality on the move lists. Rank 16 lacks a site- and component-selective intervention during the walk. Rank 17 lacks retention and a source of further growth. Rank 18 lacks a preparation and an independently identified crossing. Ranks 19–28 have no checked statement in this file.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/packet.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/packet.py
- statement: "Bind immutable source bytes and explicit receipt inputs to one task." `get_graph` reads `dag/derivations/integration/grade5_directed_search/jobs.json` and refuses a graph whose job ids collide or whose `requires` name a missing job. `resolve_blob` accepts only a 40-hex git blob and a `github.com` path `/dbccpage/(omega_codex|proposal_fidelity_protocol_pfp)/blob/<40-hex>/<path>` with no `..`. Cached, local, `git cat-file`, `gh api`, or raw-download bytes must match `object_id`, the SHA-1 of `blob <len>\0` plus the bytes. A raw read is capped at 64 MiB. `excerpts` returns the DAG node `OWE-` plus the job-id prefix, or a scored line selection that always keeps the first four lines, stops once 20 lines are chosen, truncates each line to 260 characters, and sets `excerpt_only` true. `source_packet` returns the job, the group's `terms`, `existing_controls`, and those source records.
- scope: An excerpt discloses omissions; it is not the whole source. A digest mismatch raises "source cache digest mismatch" or "pinned source differs from Git blob." The packet does not check a proof and does not decide whether the group's terms hold.
- depends_on: `GRAPH` at `dag/derivations/integration/grade5_directed_search/jobs.json`. Optional `OMEGA_SOURCE_REPO`, `PFP_REPO`, `git`, `gh`, or `https://raw.githubusercontent.com/dbccpage/{repo}/{revision}/{path}`.
- gap: The packet binds pinned bytes and a partial excerpt to one task. It does not establish the terms named in the source group.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/pilot_gate.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/pilot_gate.py
- statement: "PFP-F registration requires the public record and the four private trial arms." `verified_trial_receipt` requires exactly one index entry for job `PFP-F`. The artifact and receipt must equal the vetted pair; if the submission omits `source_provenance`, that field is copied from the canon before the comparison. Slot 0 must bind `("05-C", encode(item["input"]))`. `check_private` loads four arms and refuses unless each has `provider_input_verified` true and `verdict` `FINITE_CHECKED`, and unless `audit.pilot.canonical` of those records equals the canonical form of the vetted artifact.
- scope: A second or missing index row, a differing artifact or receipt, a wrong input binding, fewer or more than four arms, a failed input check, a verdict other than `FINITE_CHECKED`, or a canonical mismatch is refused. The gate does not generate the trial mathematics.
- depends_on: `__main__.DEFAULT_INDEX` and `index_entries`; `packet.encode`; `dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot.registration.audit`.
- gap: Registration is the exact vetted artifact, the registered `05-C` input, and four independently checked arms. A generic receipt does not become `PFP-F` evidence.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/providers.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/providers.py
- statement: "Provider bindings. A POST is attempted once per durable attempt." The routes are `astra` (`gpt-6.2-astra` at `api.openai.com`, input rate 8, output rate 40), `sol` (`gpt-6.2-sol`, rates 2 and 10), and `fugu` (`fugu-ultra-v2.0` at `api.sakana.ai`, rates 5 and 30). The comment says these are "Standard, short-context USD per million tokens." `transport` uses `NoRedirect`, so a POST is not replayed on redirect. A streamed Fugu POST without `on_response_id` raises `OSError`. `reserve_micro_usd` refuses a wire whose length plus 1024 exceeds 100000. The Fugu reserve "is only a visible-work estimate" because "Fugu orchestration is separately billed." The OpenAI reserve is `(input_upper_bound * input_rate * 5 + 1) // 2 + max_output * output_rate`. `measured_micro_usd` returns `None` when usage is not a well-typed dictionary. A non-Fugu model may also match the route model plus a `-YYYY-MM-DD` suffix. `retry_after` falls back to 60 seconds.
- scope: The module prices and sends the caller's one request. It does not decide a mathematical leaf. A model-catalog GET that is not HTTP 200 returns an empty set. Credential values are read from `OPENAI_API_KEY`, `SAKANA_API_KEY`, or `FUGU_API_KEY` and are not stated in the file.
- depends_on: `fugu_stream.read_response` for a streamed Fugu POST. Pricing comments name the OpenAI and Sakana pricing pages.
- gap: A reservation is an upper estimate, and the Fugu estimate omits orchestration. A measured charge is absent when usage fields are missing or ill-typed.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/runner.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/runner.py
- statement: "Coordinator owns all journal writes. Workers only send one frozen request." The four stage instructions ask for one smaller bridge, one scoped derivation or the first missing term, a challenge with verdict `pass`, `repair`, or `residual`, or one repair that keeps the original claim and terms. The format string requires one JSON object with nonempty string fields `claim`, `artifact`, and `falsifier`, plus a list of strings `remaining`, and it says "You cannot execute a checker." `parse_reply` accepts only a matching model, status `completed`, and a nonempty string id. HTTP 429 becomes `THROTTLED` when fewer than two prior throttles exist for that job and stage, and `RATE_LIMIT_EXHAUSTED` otherwise. Statuses 400, 401, 402, 403, 404, 413, and 422 are `REJECTED` at charge 0; any other non-200 is `AMBIGUOUS` with no charge. A 200 whose schema fails is `NEEDS_INSPECTION`. A parsed reply is stored as `CANDIDATE`. `run` marks leftover `SENT` rows `AMBIGUOUS` with reason "interrupted coordinator", skips `PFP-F` and any job that already has a receipt, and calls `require_authority` when the sender is the real transport. In-flight caps are astra 1, sol 2, and fugu 2. Astra uses effort `max` on challenge and repair; every other send uses the route's own effort.
- scope: If no route is available the function prints "none (local verification can continue)" and returns. A transport exception after a send is recorded `AMBIGUOUS` and is not retried inside `finish`. A changed contract prints `SOURCE_CONTRACT_CHANGED` and stops that job. `begin` returning none skips the send. A stored candidate is parsed JSON. The module does not update the derivation DAG and does not discharge the five parent obligations.
- depends_on: `providers`, `packet.digest`, `packet.encode`, `packet.source_packet`, `state.begin`, `state.incoming`, `state.phase`, `state.provider_reset`, `state.record`, `state.require_authority`, `state.used`, `stream_journal.bound_sender`.
- gap: The coordinator can record a `CANDIDATE`. It does not check the claim. A missing term stays in `remaining`.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/state.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/state.py
- statement: "Crash-safe attempt journal, receipt gate, and conservative spend ledger." `AUTHORITY` is `/workspace/shared/grade5-campaign-authority.json`. `RELEASE_GRAPH` is `68c9744adfe4ed9cb88bfd51ea3bd33adae1ed1144464f3f7a8ad620fbd77a1c`. `require_authority` refuses a journal whose `campaign_id` or `graph` differs from that fence, whose `spend_role` is `checkpoint`, or whose device and inodes for the journal, its directory, and `coordinator.lock` differ from the fence: "copied or stale journal; only the original shared storage may spend." `begin` refuses a checkpoint as "checkpoint is read-only evidence for spending purposes." For routes `sol` and `astra`, `used` sums `charge` or else `reserve`, and `begin` returns none when that sum plus the new reserve exceeds `min(limit, 50000000)`. `validate_receipt` requires a nonempty UTF-8 artifact of at most 1 MiB, the fields `checker`, `command`, `checker_version`, `statement`, `remaining`, and `evidence`, an evidence value in `checked-source-ledger`, `finite-check`, `kernel-check`, `checked-countermodel`, or `checked-residual`, exit code 0, and matching job, graph digest, and artifact digest. `import_receipt` sends job `PFP-F` through `verified_trial_receipt`. A second different binding raises "receipt already bound" unless `canonical_update` is set. On the release graph a non-`PFP-` receipt must carry `dag_claim_sha256` and `support` pins. `incoming` returns none when a parent receipt is missing, or when the parent is a `checked-residual` or has a nonempty `remaining` and the child id is absent from `conditional_for`. `phase` starts at `propose`, stops after `consult` or a non-candidate, retries a `THROTTLED` stage, moves `propose` to `challenge`, and moves a challenge verdict `repair` to `repair`. `bind_input` accepts one nonempty payload of at most 16 KiB on a declared slot and refuses a leaf whose id starts with `PFP-`.
- scope: A different graph raises "graph changed; keep this spend journal and restore its pinned task graph before dispatch." Handoff requires an existing destination parent on the same filesystem and `renameat2`; the function says it does not fall back to a copy. Fugu charges are outside `used`. The journal does not update the derivation DAG. A missing authority file refuses paid work and refuses to create a replacement spend ledger.
- depends_on: the authority path and `RELEASE_GRAPH` digest; `providers`; `packet.digest` and `packet.encode`; `pilot_gate.verified_trial_receipt` for `PFP-F`.
- gap: The fence authorizes spend on the original journal. It does not accept a candidate as checked evidence. A residual parent does not unlock a child unless that child is named in `conditional_for`.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/stream_journal.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/stream_journal.py
- statement: "Preserve the provider's response ID and exact SSE bytes before a terminal event." `StreamJournal` commits the first provider id while the attempt is still `SENT`, and it raises "stream no longer matches an active attempt" unless that update changes exactly one row. Chunks flush at 32768 bytes into `stream_chunks`. `bound_sender` adds stream callbacks only when the sender is `providers.transport` and the body is a streamed Fugu request. `inspect_stream` "Hash the saved bytes and replay the parser offline; emit no raw IDs or deltas." `terminal_verified` is true only when the terminal JSON digest equals `raw_sha` and the captured id equals `provider_id`. A saved stream above 64 MiB is `parse_status` `size_limit`. A `FuguStreamError` is `parse_status` `partial_or_invalid_stream`. No saved bytes returns none.
- scope: Fake transports receive no HTTP or stream callbacks. The inspection summary omits raw ids and deltas. A digest match is a comparison of stored bytes. It is not a mathematical acceptance.
- depends_on: `providers.transport`; `fugu_stream.read_response` and `FuguStreamError`.
- gap: A stream that never matches the stored response stays unverified. Recovery of that attempt is not performed in this module.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_authority.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_authority.py
- statement: "Copies can be inspected offline; only the original shared ledger can authorize spending." A missing journal raises a `ValueError` matching "missing" and does not create its parent directory. A checkpoint copy raises "copied or stale" under `authoritative_db`, and `begin` on that copy raises "checkpoint". A binary directory copy raises "copied or stale". `handoff` while the journal is open raises "storage is in use". After a completed handoff the new path passes `require_authority` and the old path raises "missing". On a synthetic release index, stored pins equal the support digest and `dag_claim_sha256`. Changing `proof.lean` raises "support changed". Emptying `holds_on` on the fixture node raises "DAG claim changed". Dropping `dag_claim_sha256` raises "lacks source bindings". The fixture node is `OWE-05`, bucket `OWED`, statement "distinguish", `holds_on` `["terms"]`.
- scope: The anchor, graph, and proof file are temporary. The line `theorem proof : True := True.intro` is bytes for a digest. The tests do not spend against `/workspace/shared/grade5-campaign-authority.json` and do not check that Lean line.
- depends_on: `state`, `__main__.checkpoint`, `import_index`, `index_entries`, `packet.GRAPH`, `packet.digest`, `packet.encode`.
- gap: The tests show that a copy and a checkpoint cannot spend. They do not show that the live authority file is present, and they leave the fixture `OWE-05` in bucket `OWED`.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_consult.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_consult.py
- statement: "No network calls; exercise truncation, one-off spend, and concurrency." A continuation of a `max_output_tokens` stop on id `resp_truncated` sends `parent_attempt` equal to that attempt and `prior_terminal.response_id` `resp_truncated`, writes one `consultations` row, increases `used`, and leaves `phase` with no next stage. A second ask raises "already recorded" and the fake sender is called once. A spend limit equal to the current `used` raises "ceiling" before any POST. The same output cap 3000 raises "larger output cap". A limit of 50,000,001 raises "invalid consultation output or spend cap". Marking the original `AMBIGUOUS` raises "measured terminal" and inserts no consultation row. A fresh local residual is placed in `local_consultation_evidence` and the stored artifact stays the earlier bytes. Reason `content_filter` raises "exact model". Empty `usage` raises "measured terminal". Across 25 fixture jobs the observed peak is astra 1, and sol and fugu each peak in 1..2, with 50 attempts in state `CANDIDATE`. Propose effort is `xhigh`; an astra stage after propose uses `max`.
- scope: Every send is a fake function. The 50 candidates are the fixture object whose claim is "one scoped claim" and whose `remaining` is `["upstream term"]`. The test does not call a provider and does not check that claim.
- depends_on: `test_runner` fixtures (`CampaignTests`, `candidate`, `job`), `consult`, `providers`, `runner.finish`, `runner.make_request`, `state.begin`, `state.import_receipt`, `state.phase`, `state.record`, `state.used`.
- gap: The tests bound one continuation and the spend ceiling. They do not accept the fixture claim. The residual strings in the fixtures, including "selector" and "upstream term", stay outstanding.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_fugu_stream.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_fugu_stream.py
- statement: "Sakana Responses SSE fixtures; no provider calls." On a stream whose created id is `resp-fixture`, the id callback fires before the next event, at the byte offset of the header plus the created event, and the returned object equals the terminal response, including `orchestration_output_tokens` 9. The partial delta is not the returned answer. A stream that stops after id `resp_first`, an unfinished completed line, or a `[DONE]` tail raises `FuguStreamError` after that id has been captured. Terminal statuses `incomplete`, `failed`, and `cancelled` are returned as given. A switched id, a status that disagrees with the event, a missing id, an error event, the identifier `sk-secret-fake`, a payload containing "private-provider-message", and invalid plaintext each raise `FuguStreamError`, and the exception text contains neither "private" nor "sk-secret". Joined data lines return id `resp_t`. With the event limit patched to 8 bytes, an overlong frame raises before any chunk is recorded. A callback that raises "journal unavailable" stops at the created event and does not read the next one.
- scope: The module performs no provider call. The fixture text "proof" is an `output_text` string inside the sample object. Retaining a terminal object does not check that string.
- depends_on: `fugu_stream.read_response` and `FuguStreamError`.
- gap: The fixtures show which streams the decoder returns and which it refuses. They do not recover a truncated stream, and they do not check the fixture text.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_pilot_gate.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_pilot_gate.py
- statement: "Generic receipt ingestion cannot create PFP-F trial evidence." The live pilot module uses the same `providers`, `authoritative_db`, and `begin` objects as this coordinator. A receipt whose statement is "An arbitrary certificate says every pilot and derivation succeeded." raises "exact vetted pilot". The vetted receipt without the bound slot raises "registered 05-C pilot input". After `bind_input` of the registered `05-C` input, `add_evidence` still raises "incomplete acquisition", and the `receipts` table has no `PFP-F` row.
- scope: The test loads no four-arm `FINITE_CHECKED` panel and does not show a successful registration. It refuses the arbitrary certificate as an input to the gate. It does not evaluate that sentence as mathematics.
- depends_on: `dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot.live`, `providers`, `state`, `__main__.DEFAULT_INDEX`, `index_entries`, `add_evidence`, `bind_input`, `packet.get_graph`.
- gap: A generic receipt does not become `PFP-F` evidence. With the private arms absent, registration stays at "incomplete acquisition".

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_runner.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_runner.py
- statement: "Offline verification with a fake provider and an isolated receipt journal." One fake campaign sends `propose`, then `challenge` from a different route, then `repair` on the proposer's route, with three distinct request bindings, and each stored raw digest and request digest matches. `incoming` for job `05-B` stays none. A `TimeoutError` is sent once, the row becomes `AMBIGUOUS`, and `used` stays positive on the second run. A limit of 0 sends nothing and leaves `used` at 0; four `begin` calls with reserve 8 leave `used` at 16. A `SENT` row found at startup becomes `AMBIGUOUS`, a reopened database still reports `used` 400, and a different graph raises "graph changed". Payloads that are malformed, `incomplete`, the wrong model, or a list become `NEEDS_INSPECTION` and do not unlock `05-B`. HTTP 429 with `retry-after` 120 is `THROTTLED`, with `retry_at` more than 110 seconds ahead and `used` 0. At time 100, an HTTP-date retry returns 121 and the Sakana text "Try again after 1970-01-01T00:02:01+00:00" returns 126. Empty credentials never call the catalog or the POST. A wrong artifact digest is refused, an identical receipt may be added twice, and a changed statement is refused. A `checked-residual` with `remaining` `["coverage"]` and `conditional_for` `["05-B"]` unlocks `05-B` and leaves `05-C` locked; `conditional_for` `["PFP-A"]` is refused. An index entry whose artifact is `.ENV` rolls back with no receipt row. Parsed credentials are OpenAI `abc` and Sakana `test`; `OPENAI_BASE_URL` is ignored and the astra host stays `api.openai.com`. A cached blob of the wrong bytes raises "digest mismatch". A second `exclusive` lock raises "already active". Fugu usage of 10 plus 40 orchestration input tokens and 10 plus 80 orchestration output tokens measures `50 * 5 + 90 * 30` micro-USD, and missing orchestration details measure none. `NoRedirect` returns none for a 307 to `https://untrusted.example`. The model `gpt-6.2-astra-2026-10-28` matches astra; `gpt-6.2-sol-2026-10-28` and `fugu-ultra` do not. A throttled Fugu job leaves later calls on `350-A` and `10702-F` to `sol` or `astra`. A checkpoint is mode `0o600`, a second write raises `FileExistsError`, and the copy keeps state `SENT` and `used` 600. Recovery of metadata that is not the attempt's raises "bound"; matching metadata becomes `CANDIDATE`.
- scope: The provider is fake. The candidate fields are "one scoped claim", "candidate proof", "mutant", and `remaining` `["upstream term"]`. No network call is made. The tests do not update a derivation DAG. The Fugu figure is the pricing function on that usage dictionary.
- depends_on: `providers`, `__main__` (`add_evidence`, `checkpoint`, `import_index`, `recover`), `packet`, `runner.finish`, `runner.make_request`, `runner.run`, `state`.
- gap: The offline journal can store a candidate and can refuse a malformed one. It does not check "one scoped claim". Residuals such as "coverage" and "upstream term" stay residuals, and an ambiguous send is not retried.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_versions.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_versions.py
- statement: "A verified new report may advance the active evidence without rewriting old research." A noncanonical import of a later packet raises "already bound" and leaves the `05-A` artifact equal to `b"first version"`. A support path `does-not-exist.lean` raises `FileNotFoundError` and writes no history row. The canonical index then records one transition, keeps the legacy artifact, receipt, and empty pins under the prior version, points `05-B`'s `evidence_version` at the new version, leaves the already submitted request bytes unchanged, and leaves `used` unchanged. Importing that same index again leaves the history length at 1. A candidate whose contract is the old parent evidence prints `SOURCE_CONTRACT_CHANGED`, and the send that would reuse it is not called.
- scope: The fixture source group names its terms "contract" and its controls "control". The node used while publishing is `OWE-05`, statement "question", bucket `OWED`. The test archives the old bytes. It does not rewrite them and does not close that owed statement.
- depends_on: `__main__.DEFAULT_INDEX`, `import_index`, `packet.GRAPH`, `state.history`, `state.incoming`, `runner.run`, `runner.make_request`, `runner.finish`.
- gap: Updated evidence becomes the active receipt through the canonical index, and the old bytes stay archived. A stale candidate is not challenged against the changed terms. The fixture question stays in bucket `OWED`.

## experiments/z_jhc/owe_05_bundle/grade5_campaign/test_wire.py

- path: experiments/z_jhc/owe_05_bundle/grade5_campaign/test_wire.py
- statement: "End-to-end stream and budget tests through an offline HTTP response fixture." A Fugu propose payload has `stream` true. After `response.created` with id `resp_test`, an end before a terminal event raises `OSError`, the attempt is recorded `AMBIGUOUS` with reason "stream EOF", and `provider_id` is already `resp_test`. A following `response.completed` leaves state `CANDIDATE`. In both cases the stored `stream_chunks` equal the fixture bytes. On astra, usage of 3572 input tokens, 7000 output tokens, and 3462 thirty-minute cache-write tokens measures 315500 micro-USD. The mixed example, 100 input, 20 cached, 30 thirty-minute writes, and 40 twelve-hour writes, measures 1188 on astra and 297 on sol. Reopening the database changes a stored charge of 308576 to 315500, and the reserve is at least `reserve_micro_usd` for that wire and cap 7000.
- scope: `build_opener` is patched. No provider is called. The `CANDIDATE` is the fixture candidate. The figures 315500, 1188, and 297 are the pricing function on those usage dictionaries.
- depends_on: `providers`, `test_runner` fixtures, `runner.finish`, `runner.make_request`, `state.begin`, `state.open_db`, `state.record`, `stream_journal.bound_sender`.
- gap: The response id survives an unfinished stream, and that attempt stays `AMBIGUOUS`. The repriced charge is a ledger figure. The test does not accept a mathematical claim.

FILES 95

This slice holds that the ChatGPT note and the Gemini note each describe a computation as a priced sequence of finite local rewrites over witnessed distinctions, and that a classical reading is a path sum without cancellation, while the tape, the bit, and the von Neumann organ appear there as descriptions rather than as the starting object. The classical-definitions note and the Fugu note say `U0` supplies a two-element distinction and a swap, and that selection, direction, and irreversibility are further structure, with the source's own word "admission" left on that further structure. Around those descriptions the checked material is local: finite homology and sign-pairing controls, OmegaOne two-sheet mark, edge, and whole predicates, R7 round-trip certificates with counts such as 969, 971, and 518, and a Grade 5 journal that fences spend on the original shared ledger at graph `68c9744adfe4ed9cb88bfd51ea3bd33adae1ed1144464f3f7a8ad620fbd77a1c` and stores model replies as candidates. What stays open is the occurrence licence for bytes `3C` `3E`: rank 14 still lacks the carrier, the coverage, and the binding that would name the occupant at byte 0. `OWE-05`, `OWE-10`, `OWE-350`, `OWE-10601`, and `OWE-10702` remain open, and ranks 19–28 are proposed investigations. The computation report says "P versus NP is not settled here." Paper 028 says a halt or a receipt is not authority. A `CANDIDATE` is parsed JSON, and a generic certificate does not become `PFP-F` evidence.

