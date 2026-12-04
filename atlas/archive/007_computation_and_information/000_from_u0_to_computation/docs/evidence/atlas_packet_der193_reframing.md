# Local Atlas Derivation Packet: `DER-193` Signed-Sum Cone & Tensor Reframing Slice (`FI-02`)

- **Snapshot Revision**: `01bbb3db8af4c7be435f481c7b8779b2dc8d7476` (`feat/computation-tensor-reframing` off merged PR #602 on `main`)
- **JSON Packet Path**: `experiments/computation/from_u0_to_computation/evidence/atlas_packet_der193_reframing.json`
- **Packet Query (`exact_ids_only = true`)**: `DER-193 DER-44988 DER-44992 DER-44983 DER-44990 DER-44991 DER-12901 DER-9800 OWE-51`
- **Token Estimate Method**: `max_words_x1.35_and_utf8_bytes_div4` (`max(1, ceil(words * 1.35), ceil(utf8_bytes / 4))`)
- **JSON Packet Token Accounting**: `estimated_tokens_used = 3742` (`token_budget = 3800`, `budget_status = PARTIAL_BUDGET_TRUNCATED`, within `2,500–4,000`)
- **Markdown Packet Token Accounting**: `markdown_estimated_tokens_used = 3618` (within `2,500–4,000`)
- **Shared `holds_on` Terms Across Derived Cone**: `["S0_lean_core_host"]` supplied via `OWE-01` (`supplies_terms`), specifying pinned Lean `4.33.0` core (`allowed_axioms = ["Quot.sound", "propext"]`, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero Mathlib).

---

## 1. Shared Host Terms, Dependency Topology & Packet Warnings

1. **`S0_lean_core_host` (`OWE-01`, `SUPPLIED_HOST_TERMS`)**: Shared by all eight `DERIVED` cone claims (`DER-193`, `DER-44988`, `DER-44992`, `DER-44983`, `DER-44990`, `DER-44991`, `DER-12901`, `DER-9800`). External Lean developments (`anthropics/formal-math` `eth/` and `vp-vnp/` on Lean `4.33.1` + Mathlib + `Classical.choice`) do not hold on `S0_lean_core_host` and stay quarantined outside Track A core.
2. **Open Complexity Terms on `OWE-51` (`COMP-P-VERSUS-NP-OPEN`)**: Holds on `["tm_cost_model_laws", "standard_complexity_class_equivalence", "p_versus_np_open_question"]` (`U0C-12`, `U0C-29`); external `3-SAT` / `#k-SAT` reports remain `REPORTED / UNCHECKED` (`OWE-53` unused).
3. **Depth-2 Graph & `missing_evidence_warnings` (`12` warnings)**:
   - Direct edges on `DER-193`: `OWE-01 --[supplies_terms]--> DER-193` and `DER-01 --[extends_to]--> DER-193` (`fm/lean/PrimitiveDifference.lean:L1–L189`).
   - Raw `dag/derivation_dag.json` entries for `DER-193`, `DER-12901`, and `DER-9800` retain legacy `code/rust/src/checks/...` paths (`U0C-31`), relocated in-tree to `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_complexity_small_instances.rs`, and `code/rust/checks/checks_g09/tests/test_signed_sum_count_mutations.rs`.
   - `DER-44983`, `DER-44988`, `DER-44990`, `DER-44991`, and `DER-44992` carry verified Lean `4.33.0` receipts without registered Rust checks in `dag/derivation_dag.json`; M3 adds sovereign Rust coverage in `omega_codex_kernels::spine::signed_tensor_crossing`, `checks_g07`, and `checks_g09`.

---

## 2. Primary Target Claim: `DER-193` (`Computation.SignedSumCount`)

- **DAG Code & Status**: `COMP-SIGNED-SUM-MODEL-COUNT` (`DERIVED`, `holds_on: ["S0_lean_core_host"]`)
- **Immutable Source**: `lean4/Computation/SignedSumCount.lean` (`L1–L893`, `60` receipt-checked theorems, pinned SHA-256 `46375fa26924783ac462d82e6df647130bf484239116d4d24ab5d4a0a7bb6c75` — read-only across M1–M6)
- **Claim Summary & Line Spans**:
  - Encodes `p : Poly` (`L110–L142`, `m = p.length` monomials over `n` variables) into `cnf n p` (`L160–L186`) on `numVars n p = n + 2m` variables: `yBlock` (`L164–L166`) forces `y_j` (`n + j`) to monomial conjunctions, `zBlock` (`L169–L177`) chains running parities `z_0 = y_0` and `z_j = z_{j-1} xor y_j` via four width-3 clauses, and `unitClause` (`L180`) adds `not z_{m-1}` for `m >= 1` (`[]` for `m = 0`).
  - **Parsimony & Counting (`L398–L630`)**: `cnf_sat_iff` (`L398`) and `cnf_sat_iff_forced` (`L465`) establish `cnfSat (x ++ ys ++ zs) (cnf n p) = true` iff `ys = forcedY x p`, `zs = forcedZ x p`, and `eval x p = false`; `extensions_count` (`L570`) derives fibre count `1` on zeros and `0` on non-zeros; `models_eq_zeros` (`L603`), `signedSum_eq_zeros` (`L621`), and `signedSum_eq_models` (`L627`) establish `signedSum n p = 2 * (zeros n p : Int) - 2 ^ n = 2 * (models n p : Int) - 2 ^ n` over `allVecs` (`L191–L204`).
  - **Shape Upper Bounds (`L685–L792`)**: `cnf_width` (`L685`, `<= max (degree p + 1) 3` for syntactic `degree p` at `L136`), `cnf_width_four` (`L706`, `<= 4` when `degree p <= 3`), `cnf_vars` (`L713`, `< n + 2m` under `WellFormed n p` at `L139`), `cnf_length` (`L760`), and `cnf_length_le` (`L781`, `<= 8m - 1` when `degree p <= 3`).
  - **Decided Fixtures (`L797–L828`)**: `x012_cnf` (`L797`), `x012_counts` (`L805`, `5` vars, `7` clauses, `7` models, `S = 6`), `mixed_counts` (`L813`, `9` vars, `20` clauses, `3` models, `S = -2`), `empty_poly` (`L820`, `S = 4`), `constant_monomial` (`L825`, `0` models, `S = -2`).
- **Recorded Countermodels & Obstructed Inferences (`L833–L892`)**:
  1. `needs_wellFormed` (`L833`), `needs_wellFormed_vars` (`L846`), `needs_wellFormed_parsimony` (`L852`): variable index `>= n` collides with `y_0` (`2` models vs `1` zero), obstructing omission of `WellFormed n p`.
  2. `needs_length_x` (`L839`), `needs_length_y` (`L859`), `needs_length_z` (`L866`), `needs_length_x_ext` (`L873`), `needs_length_a` (`L880`): wrong-length slices shift `y`/`z` blocks (`2` extensions for one zero), obstructing untyped assignment splits.
  3. `degree_four_exceeds` (`L888`): `[0, 1, 2, 3]` yields syntactic `degree = 4`, a width-`5` clause, and `8` clauses; obstructs equating algebraic `F2` degree (`x0^4 = x0`) with syntactic list length (`[0,0,0,0]`) without `mono.Nodup`.

---

## 3. Sibling `holds_on` Cone Claims & Open Obligation Context

### 3.1 `DER-44988` — `Computation.CountDerivLowerBounds` (`COMP-COUNT-DERIV-LOWER-BOUNDS`)
- **Source**: `lean4/Computation/CountDerivLowerBounds.lean` (`L1–L2868`, `54` public / `97` receipt theorems, `holds_on: ["S0_lean_core_host"]`).
- **Results**: Live-port `ContractionDeriv` marginalization (`contractionDeriv_eval_eq_marginal`, `L426`); balanced separator bound `contraction_lower_bound_of_balanced_boundary` (`L639`; task: complete `ContractionDeriv`; comparison class: binary contraction trees with closed-port projections; cost measure: `peakArity >= b`, `totalEntries >= 2^b` on boundary `>= b`) vs chain sweep `chain_countDeriv_bounded_arity` (`L1697`, `peakArity <= 9`, `totalEntries <= 9020 * t`); division-free `Int` elimination `int_linear_dep_of_lt` (`L2134`) and `identity_factor_rank_ge` (`L2238`; task: exact `N x N` identity factorization; comparison class: `r`-column `Int` matrix products; cost measure: inner dimension `r >= N`), giving `parallel_eq_factor_rank_ge_two_pow` (`L2391`; task: exact `2^k x 2^k` identity factorization; comparison class: `d`-column `Int` matrix products; cost measure: inner dimension `d >= 2^k`) and `parallel_eq_countDeriv_ports_ge` (`L2656`; task: evaluating parallel equality constraint; comparison class: `CountDeriv` trees over `Report Nat` including complete read-once binary `ContractionDeriv` trees; cost measure: `ports.length >= 2k`, `peakArity >= 2k`, and `totalEntries >= 2^(2k)`); Boolean Shadow Theorem (`countDeriv_shadow_eval` `L2817`, `countDeriv_zero_refutation_iff_support_refutation` `L2833`).
- **Countermodels**: `double_projection_guard_and_overcount_witness` (`L520`, double projection inflates `6` to `12`); `signed_addition_breaks_shadow` (`L2860`, `1 + (-1) = 0` over `Int` escapes positive support shadow, motivating signed `2X = R + C` decompositions).

### 3.2 `DER-44992` — `Computation.BoundaryProjectionBridge` & Monograph Mirror (`U0C-40`)
- **Source**: `lean4/Computation/BoundaryProjectionBridge.lean` (`L1–L485`, `13` public / `17` receipt theorems) and `experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean` (`L1–L415`, `11` public / `14` total theorems), `holds_on: ["S0_lean_core_host"]`.
- **Results & Countermodels**: `pushforward M carrier q w` (`L118`) over `Bool`, `Nat`, `Int`, `GI`; `pushforward_comp` (`L191`), `pushforward_hom` (`L268`), `support_pushforward_commutes` (`L285`), `schedule_vs_quotient_class_multiplicity` (`L327`), `diamond_schedule_vs_class_counts` (`L376`), `fibre_descent_vs_fibre_aggregation` (`L406`), and `pathListPushforward_length_eq_nat` (`L448`). Countermodels `signed_and_phased_cancellation_break_support` (`L302`), `ordered_list_pushforward_noncomm_counterexample` (`L469`, `[0,1,2] != [0,2,1]`), and non-constant fibre `[1,2]` (`L413`) anchor **Discovery, Projection, and Reconstruction**: `2X = R + C` retains pieces, coefficients, and combination rule rather than reconstructing `X` from one insufficient report.

### 3.3 `DER-44983` — `Computation.FanoRetractionAndMatchgates` (`COMP-FANO-RETRACTION-AND-MATCHGATES`)
- **Source**: `lean4/Computation/FanoRetractionAndMatchgates.lean` (`L1–L824`, `34` public / `39` receipt theorems, `holds_on: ["S0_lean_core_host"]`).
- **Results & Countermodels**: `universality_iff_pequalsnp` (`L88`), `total_rotated_count` (`L165`, `3^m`), `section_and_failed_sign_descent` (`L213`), `no_binary_exchange_factor` (`L221`), `walsh_nae_table` (`L240`, `[6, 0, -2, 0]`), `crossing_and_correction` (`L273`, `ordinary = fermionic + 50 * occupied`), `closed_cancellation` (`L278`), `unit_crossing_algebra` (`L300`, `fourPortResidual unitOrdinary = 2 != 0`), `double_crossing_cancels_in_any_closure` (`L315`, `4 -> 1` terms on shared pair), `planar_fan_ordinary_and_fermionic` (`L467`), `disjoint_two_crossings_normalizations` (`L531`, `4` terms on disjoint pairs, prefiguring `2^k` branch cost), and `easy_chain_affine_cover_lower_bound` (`L760`; task: covering `chainRelReadouts m`; comparison class: lists `sectors` of `IsBinaryAffine` legal sectors; cost measure: sector count `sectors.length` satisfying `3^m <= sectors.length * 2^m`).

### 3.4 `DER-44990` — `Computation.ShortcutsAndQuantitativeErasure` (`COMP-SHORTCUTS-AND-QUANTITATIVE-ERASURE`)
- **Source**: `lean4/Computation/ShortcutsAndQuantitativeErasure.lean` (`L1–L2143`, `36` public / `49` receipt theorems, `holds_on: ["S0_lean_core_host"]`).
- **Results & Countermodels**: `graphAssembly_models_count_eq_two_pow_components` (`L359`, `#Models = 2^{c(G)}`); `expanderG_shortcut_beside_contraction` (`L521`; connected `expanderG t` has `2` models via component coequalizer while contraction satisfies lower bound with task: exact model-count evaluation of `expanderG t`; comparison class: complete read-once binary `ContractionDeriv` trees; cost measure: `peakArity >= N_t / 43` and `totalEntries >= 2^(N_t / 43)` for `N_t = expanderN t`, obstructing inference of intrinsic hardness from single-presentation contraction lower bounds); `triangleParityConflict_unsat` (`L572`); `parallel_eq_compact_and_bit_flip_sensitive` (`L641`); `functional_closure_lookup_depth_counterexample` (`L1605`); `solvePartialErasureArr_spec` (`L2084`) and `quantitative_erasure_regimes_arr` (`L2129`, `<= 2^r * (13n + 21m + 7)` `SizedArr` ops).

### 3.5 `DER-44991` — `Computation.SparseCountingCompiler` (`COMP-SPARSE-COUNTING-COMPILER`)
- **Source**: `lean4/Computation/SparseCountingCompiler.lean` (`L1–L2242`, `41` public / `63` receipt theorems, `holds_on: ["S0_lean_core_host"]`).
- **Results & Countermodels**: `unpinned_count_even_on_nonempty` (`L458`), `x_or_y_three_models_unpinned_impossible` (`L548`, odd `#F = 3` obstructs unpinned `x1` compilation), `finLinWire_unused_flag_doubles_witness` (`L580`, `2^U` factor from unused variables, matching `2^{n_unused}` on non-occurring variables in `cnf n p`), `compileLinearSparse_length` (`L1536`, `O(|V| + sum |c|)`), `sparse_counting_compiler_main` (`L1793`), `local_machine_sparse_counting` (`L1962`), `eth_linear_vs_quadratic_exponent_transfer` (`L2096`), and `clock_value_vs_bitlength` (`L2229`).

### 3.6 `DER-12901` — `Computation.SignCancellation` (`M9-SIGN-REVERSING-INVOLUTION`)
- **Source**: `lean4/Computation/SignCancellation.lean` (`L1–L233`, `18` receipt theorems, `holds_on: ["S0_lean_core_host"]`).
- **Results & Countermodels**: `involution_cancel` (`L148`), `involution_cancel_filter` (`L161`), and `involution_cancel_count` (`L179`); `cubic_signed_sum` (`L217`) and `cubic_cheap` (`L221`) recover `S(x0 x1 x2) = 6` matching `DER-193` `x012_counts`. Countermodels `flip0_not_reversing` (`L226`) and `flip0_breaks_cancellation` (`L229`) show fixed-point sum `0 != 6` when sign reversal fails.

### 3.7 `DER-9800` — `BookedPhase.Kernel` (`BOOKED-PHASE-KERNEL`) & `QuantumCircuitBridge` (`U0C-21`)
- **Source**: `fm/lean/Math/BookedPhase/Kernel.lean` (`L1–L378`, `38` receipt theorems, `holds_on: ["S0_lean_core_host"]`) and `experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean` (`L1–L978`, `77` public / `78` total theorems).
- **Results & Countermodels**: `branch_decomposition` (`L214`), `bookedAQ_sound` (`L248`), `kernel` (`L270`), `kernel_wf` (`L311`), `calls_length` (`L320`, `2^k` calls), `calls_size` (`L325`), `ccz_amp` (`L342`, `(6, 0)` matching `S = 6`), and `ccz_booked_one` (`L344`), with countermodels `needs_certificate` (`L372`) and `needs_dimension` (`L375`).

### 3.8 `OWE-51` (`COMP-P-VERSUS-NP-OPEN`) & Ledger Claim `U0C-29`
- **Source**: `dag/derivation_dag.json` (`OWE-51`, `OWED`), `experiments/computation/from_u0_to_computation/paper_claim_ledger.md` (`U0C-12` `L18`, `U0C-29` `L35`), and `dag/derivations/08_spine/obligation_derivations/computation.md` (`L1–L55`). `OWE-51` stays open; external `paper_(1).md` and `paper.md` mechanisms do not alter `OWE-51` or import `Classical.choice`.

---

## 4. Downstream M2–M5 Guard Checklist

1. **4-Guard `DER-193` Bridge (`FI-13`)**: Keep `SignedSumCount.lean` byte-identical; enforce `mono.Nodup` (`degree_four_exceeds`), `AllOccur` with `2^{n_unused}` (`finLinWire_unused_flag_doubles_witness`), `m = 0` / `n_occ < 4` base cases, and explicit conditional `#4-SAT` premise.
2. **Constructive `Q`-Ranks & Lower-Bound Triples (`FI-04..FI-06`)**: Reuse `WitnessedDifference.ConstructiveRationalHost` and `CountDerivLowerBounds.int_linear_dep_of_lt` (`L2134`) for `(64,8,64)`, `(64,64,8)`, `(1,29,29)`, stating `(task, comparison class, cost measure)` on every lower bound.
3. **Strict External Boundaries (`FI-11`, `FI-12`, `FI-14`)**: Separate party pseudometrics from Lorentzian geometry or backreaction, and quarantine nonconstructive Zorn/ultrafilter/`Classical.choice` spectral points from executable cost certificates and Track A Lean core.
