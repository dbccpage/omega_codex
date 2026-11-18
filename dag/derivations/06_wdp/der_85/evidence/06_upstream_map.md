
# One Way of Seeing — Phase 4: upstream (`R`) to `O` source map

Status: blueprint. Upstream facts are recorded as the brief and the cited-values audit state them; the reproduced text of `R/lean4/CHSHNormAdmission.lean` is unpinned (A1). Identifiers are quotations; the chain cites them, never the retired labels.

## 1. Upstream facts (Witnessed or Supplied as marked)

| Fact | Record | Tag |
|---|---|---|
| `R/lean4/CHSHNormAdmission.lean` has 87 theorems on `main` since PR #586 merged on 2026-11-08, merge commit `23bcb90f8`; 82 at commit `7fa35fcf9` before the review repair; 28 on `main` before the merge | cited-values audit, 2026-11-08 | Witnessed (audit text) |
| The text reproduced with the brief carries 92 `#print axioms` directives; the five names present in the reproduced text and not counted at `23bcb90f8` are `ficken_symm_implies_birkhoff_james_symm`, `ficken_symm_implies_homogeneous_isosceles`, `hexagon_radon_reciprocity_without_ficken_reaches_three`, `qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze`, `three_sector_norm_conservation_implies_quadratic_additivity`; recount after later merges | `01_audit.md` §5 | Derived (count on the reproduced text) |
| The folder `runs/inner_product_admission_research/` was deleted in PR #586's review (commit `04fd94df6`) and never reached `main`; its deleted DAG had `total_nodes: 90` | cited-values audit | Witnessed (history) |
| Its countermodel scripts live in `R/evidence/chsh_norm_admission/checks/` as `cm01`–`cm05`, `cm07`; `cm06` is not listed and was not inspected | brief; cited-values audit | Supplied |
| The labels `CM-01`, `CM-07`, `NT-09`, `A0` survive only in that PR's history; the chain cites theorem names | cited-values audit | Witnessed |
| The module imports `Mathlib.Analysis.InnerProductSpace.OfNorm`, `Mathlib.Analysis.Normed.Lp.ProdLp`, `Mathlib.Tactic`; its header states that the real scalars, linear structure, norm, full dual ball and the unbiased binary probability rule are supplied, and that the reconstruction is the host library's theorem, not a new theorem | `R` header | Witnessed |
| `R` nodes TFQ-0004 ("Witnessed-difference degree-1 window") and TFQ-0005 ("Declared L1 sector weights") are `record_status: GAP`: declared, not derived | cited-values audit | Witnessed (audit text) |
| `R` nodes TFQ-0422 (presented inscriptions versus internal classes, `q : P → N`), TFQ-0539 (seven witness roles), TFQ-0580 (the `√2` scalars), L1-WDP-WITNESS-MASS: texts not inspected | brief | Supplied; verbatim quotes pending (A2) |
| The WDP Lean companion's receipt used Lean 4.33.1; `O` pins 4.33.0; every port is rechecked on 4.33.0 | route plan | Witnessed (route plan text) |
| `R/dag/derivations/01_pregenesis` … `35_foc035_observer_presheaf`: the stage ladder; only the nodes above are mirrored | brief | Supplied; not inspected |
| atlas `020_coordinate_wise_additivity/gs003_coordinate_l1.lean` (`coord_real_l1_weighted_sum`, `orbit_weighted_l1_aggregation`, `orbit_uniform_l1_collapse`) uses the host library and is outside the core build; its hypotheses are read at the S1 implementation (A5) | brief | Supplied |

## 2. The source table: `R` identifier → `O` counterpart

Status column: **ported** = a native statement with the same mathematical content is in the Phase 3 sources (name given); **specialization** = a native statement covering a named sub-domain of the source statement (for example integer or rational scalars), with the transfer still owed stated in the row; **shadow** = kept as a quadratic shadow in the glossary, the native move or object is named; **supplied** = no native counterpart, recorded as Supplied; **none** = not used by the chain.

| `R` identifier (`R/lean4/CHSHNormAdmission.lean`) | Native content | `O` counterpart | Status |
|---|---|---|---|
| `UnitEffect`, `unitEffect_iff_dual_bound`, `correlator_bound`, `continuousEffect` | probe bound | `ProbeBound`, `ProbeBoundOn`, `sector_bound`, `pairing_le_countCost`, `pairingOn_le_costOn` (DER-83); `tri_dual_bounded` (DER-51) | ported |
| `chsh`, `dual_sum_difference_bound`, `algebraic_bound` | readout sum and its trivial bound 4 | `chsh` (DER-83); `pr_account_reaches_four` | ported (bound 4 as the attained value) |
| `Parallelogram`, `chsh_sq_le_eight`, `chsh_le_two_sqrt_two` | Move 2 and `S² ≤ 8` | `CapacityConservation`, `bit_clause_of_law`, `chsh_sq_le_eight_of_law` (DER-84, integer specialization: integer probes and capacities, where `S² ≤ 8` already forces `abs S ≤ 2`); `bit_clause_scaled_of_law`, `chsh_sq_le_eight_scaled_of_law` (DER-84, rational transfer with cleared denominator `d`: bit numerator `≤ 4d²` gives `S_num² ≤ 8d²`); `rational_chsh_example_scaled` (DER-85: `C = x² + y²`, `f = (7/10)(x + y)`, `g = (7/10)(x − y)`, `d = 10`, `392 ≤ 400`, `784 ≤ 800`, `S = 14/5 > 2`); `sqrt2_squares_to_two` (DER-85) | specialization (integer; rational by cleared denominators); real/pair-scalar transfer of the general bound pending; exact attainment `2√2` pending (G2) |
| `reconstructedInnerProduct`, `reconstructed_polarization`, `inner_product_implies_parallelogram` | the pairing from the law | `pol`, `pairing_from_law`, `pol_symm`, `pol_add_left`, `pol_smul_left`, `pol_self` (DER-84, DER-85) | ported (finite exact steps); the host-library reconstruction itself is not ported |
| `probability`, `Sign`, `probability_nonnegative`, `probability_normalized`, `marginal_alice`, `marginal_bob`, `probability_recovers_correlator` | readout tables (cleared by 4) | `prob4`, `prob4_nonneg`, `prob4_normalized`, `prob4_marginal_left`, `prob4_marginal_right` (DER-83); recovery of the correlator from the table: not restated (it is the definition of `prob4`) | ported |
| `deterministic_local_bound`, `positive_mixture_bound` | the bound 2 for sign-valued tables and their mixtures | none in the chain | none |
| `Plane`, `effect`, `l1_effect_plus`, `l1_effect_minus`, `l1_pr_witness`, `l1_fails_parallelogram` | the two-sector counting account | `e1`, `e2`, `fplus`, `fminus`, `probeBound_fplus`, `probeBound_fminus`, `pr_correlators`, `pr_account_reaches_four`, `basis_defect_four` (DER-83); `countCapacity_violates_law` (DER-85) | ported |
| `linfty_effect_first`, `linfty_effect_second`, `linfty_pr_witness` | the probe-side account reaching 4 | not restated (the two-sector probe bound and the comparison on probes are the same finite facts read contravariantly) | none |
| `l2_effect`, `l2_norm_sq`, `l2_parallelogram`, `l2_upper_bound`, `l2_witness_effects`, `l2_attainment` | the quadratic account: its capacity satisfies the law; attainment of `2√2` | `quadCapacity`, `quadCapacity_conserves`, `quadCapacity_nonneg` (DER-85); attainment: gap G2 (`03_master_chain.md`) | ported (law); attainment supplied |
| `UpperParallelogram`, `BitSymmetry`, `bitSymmetry_of_normedSpace`, `parallelogram_of_upperParallelogram`, `reconstructedInnerProduct_of_upperParallelogram`, `reconstructed_polarization_of_upperParallelogram`, `chsh_le_two_sqrt_two_of_upperParallelogram`, `l2_upper_parallelogram`, `l2_bit_symmetry`, `l1_fails_upper_parallelogram` | upper half and doubling give the law | `UpperHalf`, `Doubling`, `law_of_upper_half` (DER-84); `countCapacity_doubling` (DER-83) | ported |
| `PtolemyInequality`, `l1_fails_ptolemy`, `linfty_fails_ptolemy` | a four-point shadow of the law | glossary register only | shadow |
| `polar_so2_alignment`, `SO2PlaneInvariant`, `RadialAxisHomogeneous`, `so2_invariant_norm_sq_eq_euclidean`, `SO2TwoModeReversibility`, `upperParallelogram_of_so2TwoModeReversibility`, `parallelogram_of_so2TwoModeReversibility`, `reconstructedInnerProduct_of_so2TwoModeReversibility`, `chsh_le_two_sqrt_two_of_so2TwoModeReversibility`, `l2_so2_norm_sq_invariant`, `l2_so2TwoModeReversibility`, `l1_fails_so2TwoModeReversibility` | continuous rotation as a premise | boundary B3: `no_counting_symmetry_mixes_sectors` (DER-85), `counting_symmetries_are_signed_permutations` (DER-83); the continuous premise stays Supplied | shadow; B3 ported in finite form |
| `BirkhoffJamesOrthogonal`, `BirkhoffJamesSymmetry`, `l1_fails_birkhoff_james_symmetry`, `birkhoff_james_iff_inner_eq_zero_of_parallelogram`, `birkhoff_james_symm_of_parallelogram`, `l2_birkhoff_james_iff_inner_eq_zero`, `l2_birkhoff_james_symmetry` | Move 1; its failure for counting; its derivation from the law | `Independent2`, `e1_independent_of_fminus`, `fminus_not_independent_of_e1` (DER-83); `Independent`, `Reciprocity`, `independent_iff_pol_zero`, `reciprocity_of_law`, `quadCapacity_reciprocity` (DER-84, DER-85) | ported |
| `holder_self_dual_iff_p_eq_two` | exponent arithmetic | none (the chain names the pairing bound by its weights) | none |
| `spinFactorProd`, `spinFactorTraceNormSq`, `spinFactor_comm`, `spinFactor_jordan_identity`, `spinFactor_trace_parallelogram` | an algebra whose trace form satisfies the law | glossary register (Move 2 cell) | shadow |
| `jordanHermitianDim`, `jordanHermitianDim_bipartite_defect`, `localTomography_iff_d_eq_two` | dimension count selecting `d = 2` | `composite_dimension_multiplicativity_selects_d_eq_two` (DER-72, existing) | ported earlier (statement to be quoted before the chain cites it, A13) |
| `chsh_sq_le_four_mul_sum_sq` | `S² ≤ 4 ΣE²` | none (the bit clause is the finer route) | none |
| `InformationCausalityQuadratic`, `chsh_sq_le_eight_of_informationCausality`, `local_box_informationCausality`, `pr_box_violates_informationCausality`, `chsh_le_two_sqrt_two_of_informationCausality`, `rac_quadratic_bound_of_parallelogram`, `informationCausality_of_parallelogram` | the bit clause; tables; law gives the clause | `BitClause`, `chsh_sq_le_eight_of_bitClause`, `counting_table_violates_bitClause`, `all_agree_table_meets_bitClause`, `counting_account_violates_bitClause`, `bit_clause_of_law` (DER-84) | ported |
| `ApolloniusIdentity`, `apollonius_iff_parallelogram`, `l1_fails_apollonius`, `FrechetIdentity`, `frechet_iff_parallelogram`, `l1_fails_frechet` | identities equivalent to the law | glossary register | shadow |
| `schoenbergFourPointForm`, `l2_schoenberg_four_point_negative_type`, `l1_fails_schoenberg_four_point_negative_type` | four-point negative type | glossary register | shadow |
| `FickenSymmetry`, `ficken_symm_of_parallelogram`, `l1_fails_ficken_symm`, `ficken_symm_implies_birkhoff_james_symm`, `ficken_symm_implies_homogeneous_isosceles` | equal-cost exchange symmetry (stronger than Move 1) | glossary Move 1 cell; not a move of the chain | shadow |
| `isosceles_iff_pythagorean_of_parallelogram`, `l1_isosceles_without_pythagorean` | balance versus right-angle readings | `comparison_changes_total` (DER-83) covers the counting side | shadow; counting side ported |
| `euler_four_square_identity`, `hopf_fibration_bloch_norm_identity` | multiplicativity identities of capacity | glossary register | shadow |
| `schur_complement_gram_psd_iff_tsirelson`, `schur_hadamard_product_psd`, `l1_cosine_gram_fails_psd` | positivity shadows of the bound | glossary register; `weak_positivity_does_not_give_pairing` (DER-85) is the native boundary B2 | shadow; B2 ported in finite form |
| `PositiveOrthant2D`, `positive_orthant_self_dual` | nonnegative pairs self-dual and split | `NonnegPair`, `nonneg_pairs_self_dual`, `nonneg_pair_splits` (DER-83) | ported |
| `qsqrt2Eval`, `qsqrt2ConjEval`, `qsqrt2BornReadout`, `qsqrt2ConjReadout`, `qsqrt2ConvexReadout`, `qsqrt2HadamardPlus`, `qsqrt2HadamardMinus`, `qsqrt2_galois_conjugate_hadamard_conservation`, `qsqrt2_galois_conjugate_state_divergence`, `qsqrt2GeneralReadout`, `qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze` | pair scalars; quadratic, conjugate and mixture readouts; conservation; the state `c`; order reversal; the monotonicity squeeze | `Rt2`, `gQuad`, `gConj`, `gMid2`, `cmpPlus`, `cmpMinus`, `quadratic_readout_conserves`, `quadratic_readout_conserves_normalized`, `conservation_on_grid`, `conjugate_state_divergence`, `conjugate_readout_reverses_order` (DER-85); the squeeze over the parameter family: not ported | ported (except the squeeze) |
| `quartic_rival_breaks_hadamard_conservation` | the quartic rival | `quartic_rival_not_conserved` (DER-85) | ported |
| `cayleyMengerFourPointDet`, `l2_cayley_menger_four_point_zero`, `l1_fails_cayley_menger_four_point` | four-point determinant | glossary register | shadow |
| `polarizedOverlap` | the polarized pairing | `pol` (DER-84); `gram_pairing_is_polarization`, `polarization_identity` (DER-85) | ported |
| `landau_chsh_sq_commutator_identity`, `IsSelfAdjointReflection`, `selfAdjointReflection_norm_le`, `landau_chsh_operator_norm_sq_le_eight` | the bound read on relabelings that square to the identity | glossary register | shadow |
| `hexagonNorm`, `hexagon_radon_reciprocity_without_ficken_reaches_three` | two-sector counterexample: reciprocity without the law, `S = 3` | glossary Move 1 cell; OWE-14 statement | supplied (recorded, not ported) |
| `three_sector_norm_conservation_implies_quadratic_additivity` | three sectors force an additive readout | glossary row 5.3 | supplied (recorded, not ported) |

## 3. Upstream checks → `O` checks

| `R/evidence/chsh_norm_admission/checks/` | Content (per the brief) | `O` |
|---|---|---|
| `cm01_l1_plane_pr_box.py` | the counting table, no-signalling, `S = 4` | `check_counting_account()`, `check_bit_clause()` |
| `cm02`–`cm05` | not described in the brief; not inspected | none until read |
| `cm07_galois_conjugate_qsqrt2_readout.py` | the 625-pair grid for the conjugate readout | `check_conservation_grid()`; `conservation_on_grid` (Lean) |

## 4. Upstream DAG nodes → `O`

| `R` node | `O` record |
|---|---|
| TFQ-0004 (GAP) | glossary row 2.1; the window is declared in `Core` as `Staging S` with the sector list |
| TFQ-0005 (GAP) | glossary row 2.4; weights are declared; S1 derives the form, not the weights |
| TFQ-0422 | glossary rows 2.2, 2.3 (`Quot.mk (Repair d0) : C^1 → Q1 d0`; `mk_repair`) |
| TFQ-0539 | glossary row 4.1 label (Supplied) |
| TFQ-0580 | glossary row 5.2; `shared_part_has_no_integer_normalizer`, `no_integer_scalar_squares_to_two` (DER-85) |
| L1-WDP-WITNESS-MASS | glossary row X7 (weight / mass / cost) (Supplied) |

Pending at implementation: verbatim quotes of the six `R` node texts, the commit pin of the reproduced `R` module and its recount, the hypotheses of `gs003_coordinate_l1.lean`.

