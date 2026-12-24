# Companion evidence guide

This guide supports [the reader review](dissection.md). It separates source assertions, written arguments, kernel-checked statements and numerical replay. Nineteen finding records are selected entry points into the full audit, not its entire claim inventory.

Page and fragment ranges below refer to the preserved PDF extraction. Formula corrections and visual-only records remain separate. Some section reviews retain historical progress notes; later continuation assessments and current ledger/receipt bindings determine present status. The final cross-document consistency audit remains open.

<a id="r01"></a>
## R01. Characters, charge and bundle topology

Circle descent and a concrete trivial topological bundle are checked. A physical charge model, principal connection and field-theory interpretation are separate.

### Source and assessment

- **fd_representative_charge**, PDF 22:26–29: The admissible-charge predicate uses arbitrary real q and holonomy phases specified only modulo 2π. Assessment: not_well_defined_as_printed. [Ledger](foundation_claims.md#fd_representative_charge).
- **fd_trivial_any_charge**, PDF 22:35–37: On any trivial bundle, no global constraint is said to restrict q to integers. Assessment: physical_inference_not_established. [Ledger](foundation_claims.md#fd_trivial_any_charge).
- **fd_nontrivial_group_nonproduct**, PDF 15:26–28: A nontrivial structure group is claimed to imply a nonproduct bundle. Assessment: refuted_implication. [Ledger](foundation_claims.md#fd_nontrivial_group_nonproduct).
- **sf_th36_twist**, PDF 90:23–25: Chern class one forces the integer labels through single-valuedness. Assessment: necessity_of_twist_is_false. [Ledger](spectral_foundation_claims.md#sf_th36_twist).

### Bounded formal evidence

- GaugeChargePhaseDescent.charge_descends_iff_integer: [source](../../../../lean4/GaugeChargePhaseDescent.lean), [checked receipt](phase_descent_lean_receipt.json).
- GaugeChargePhaseDescent.half_charge_changes_identity_test: [source](../../../../lean4/GaugeChargePhaseDescent.lean), [checked receipt](phase_descent_lean_receipt.json).
- GaugeFoundationChecks.circle_bundle_has_global_chart: [source](../../../../lean4/GaugeFoundationChecks.lean), [checked receipt](foundation_lean_receipt.json).
- GaugeFoundationChecks.circle_section_continuous: [source](../../../../lean4/GaugeFoundationChecks.lean), [checked receipt](foundation_lean_receipt.json).

Written analysis: [foundation_review.md](foundation_review.md), [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md).

<a id="r02"></a>
## R02. Classification and physical completeness

The author's conditional classifier is retained. These structures do not implement physical fields or prove the classification hypotheses for the proposed theory.

### Source and assessment

- **fd_admissible_classification**, PDF 23:21–22: Principal U(1) bundles on admissible X are classified by [X,BU(1)]. Assessment: valid_conditional_classification. [Ledger](foundation_claims.md#fd_admissible_classification).
- **fd_classification_is_geometry**, PDF 24:14–17: The classification result is identified with a forced concrete Hopf geometry. Assessment: geometry_or_physics_extra_data. [Ledger](foundation_claims.md#fd_classification_is_geometry).
- **fb_map_classifying**, PDF 226:37–37: classifying_unique formalizes Theorem 7, Steps 1–3. Assessment: conditional_representability_kernel_checked. [Ledger](formal_bayes_claims.md#fb_map_classifying).
- **fb_kernel4_summary**, PDF 227:14–16: Completeness itself is a theorem realizing every physical field in the bundle. Assessment: physical_interpretation_overstated. [Ledger](formal_bayes_claims.md#fb_kernel4_summary).

### Bounded formal evidence

- TUFT.classifying_unique: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.U1_forcing: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- GaugeFormalBayesChecks.formal_completeness_has_trivial_model: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).
- GaugeFormalBayesChecks.forgetting_a_field_label_is_not_injective: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).

Written analysis: [foundation_review.md](foundation_review.md), [formal_bayes_pending_review.md](formal_bayes_pending_review.md).

<a id="r03"></a>
## R03. Concrete group actions and retained connection data

The matrix check concerns the specified scalar action and standard SU(2) embedding. It does not exclude a differently specified action. The stronger Grassmannian/universal-connection interpretation is preserved in the written review.

### Source and assessment

- **weak_action_unique**, PDF 31:9–11: SU(2) is the unique compact transitive group on S3 containing the Hopf circle and introducing no independent bundle factor. Assessment: proof_gap. [Ledger](group_gravity_spectral_claims.md#weak_action_unique).
- **determinant_phase_exclusion**, PDF 32:6–7: The determinant U(1) is the Hopf fiber, and indecomposability excludes it as an independent factor, forcing G⊆SU(3). Assessment: unjustified_factor_exclusion. [Ledger](group_gravity_spectral_claims.md#determinant_phase_exclusion).
- **unitary_universal_connection**, PDF 42:7–10: The induced unitary bundle and connection are pullbacks of a sufficiently large Stiefel universal connection. Assessment: primary_import_verified_in_scope. [Ledger](group_gravity_spectral_claims.md#unitary_universal_connection).
- **gg_th21_reduction_claim**, PDF 41:26–26: The non-Abelian connection is retained as a G-reduction in that Hopf realization. Assessment: strong_and_weak_realizations_distinguished. [Ledger](group_gravity_spectral_claims.md#gg_th21_reduction_claim).

### Bounded formal evidence

- GaugeGroupGravityChecks.scalar_phase_determinant: [source](../../../../lean4/GaugeGroupGravityChecks.lean), [checked receipt](group_gravity_lean_receipt.json).
- GaugeGroupGravityChecks.scalar_i_not_in_standard_su2: [source](../../../../lean4/GaugeGroupGravityChecks.lean), [checked receipt](group_gravity_lean_receipt.json).

Written analysis: [group_gravity_spectral_review.md](group_gravity_spectral_review.md).

<a id="r04"></a>
## R04. Action typing and uniqueness

Actual matrix/Lie-algebra checks establish bounded obstructions. Smooth torsion realization, admissibility under all intended hypotheses and the integrated action remain written or open.

### Source and assessment

- **action_torsion_unique**, PDF 67:5–13, 67:41–48: The torsion norm is the unique positive SO(4)-invariant quadratic action of the permitted order. Assessment: counterexample_under_standard_tensor_domain. [Ledger](action_operator_claims.json).
- **af_action22_degree**, PDF 62:45–45: The torsion norm has an additional contact one-form prefactor. Assessment: wrong_form_degree. [Ledger](action_foundation_claims.md#af_action22_degree).
- **af_action22_pairing**, PDF 62:45–45: The curvature Hodge norm is the quadratic gauge term. Assessment: central_and_relative_scales_missing. [Ledger](action_foundation_claims.md#af_action22_pairing).
- **action_kinetic_normalizations**, PDF 71:5–10: Killing forms fix all relative kinetic normalizations and couplings. Assessment: normalization_not_forced. [Ledger](action_operator_claims.json).

### Bounded formal evidence

- GaugeTorsionQuadraticObstruction.alternative_positive: [source](../../../../lean4/GaugeTorsionQuadraticObstruction.lean), [checked receipt](torsion_quadratic_lean_receipt.json).
- GaugeTorsionQuadraticObstruction.alternative_frame_invariant: [source](../../../../lean4/GaugeTorsionQuadraticObstruction.lean), [checked receipt](torsion_quadratic_lean_receipt.json).
- GaugeTorsionQuadraticObstruction.alternative_not_proportional: [source](../../../../lean4/GaugeTorsionQuadraticObstruction.lean), [checked receipt](torsion_quadratic_lean_receipt.json).
- GaugeActionFoundationChecks.abelian_killing_zero: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [checked receipt](action_foundation_lean_receipt.json).
- GaugeActionFoundationChecks.central_pairing_not_killing_multiple: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [checked receipt](action_foundation_lean_receipt.json).

Written analysis: [action_section_pending_review.md](action_section_pending_review.md), [action_operator_review.md](action_operator_review.md).

<a id="r05"></a>
## R05. The Hessian and the variational equation

The norm result uses actual Frechet derivatives. The field-space Hessian, boundary terms and norm-constrained spectral equation need the specified geometric specialization.

### Source and assessment

- **action_norm_hessian**, PDF 68:41–45, 69:18–19: Under A=star T the Hessian of the torsion norm is star d. Assessment: wrong_hessian. [Ledger](action_operator_claims.json).
- **neutrino_norm_hessian**, PDF 136:16–20: The Hessian of gamma9 times the squared L2 norm of T is Delta2. Assessment: false_for_stated_variable. [Ledger](neutrino_massless_claims.md#neutrino_norm_hessian).
- **sf_th40_el**, PDF 94:15–16: The unconstrained quadratic Euler–Lagrange equation is BA=lambda A. Assessment: unconstrained_euler_lagrange_equation_wrong. [Ledger](spectral_foundation_claims.md#sf_th40_el).

### Bounded formal evidence

- GaugeNeutrinoModeObstructions.norm_squared_hessian: [source](../../../../lean4/GaugeNeutrinoModeObstructions.lean), [checked receipt](neutrino_mode_lean_receipt.json).
- GaugeNeutrinoModeObstructions.norm_squared_hessian_apply: [source](../../../../lean4/GaugeNeutrinoModeObstructions.lean), [checked receipt](neutrino_mode_lean_receipt.json).

Written analysis: [action_operator_review.md](action_operator_review.md), [neutrino_massless_pending_review.md](neutrino_massless_pending_review.md), [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md).

<a id="r06"></a>
## R06. Riemannian reduction and physical spacetime

Pointwise signature obstructions do not formalize a manifold reduction or rule out a separately defined analytic continuation.

### Source and assessment

- **gg_lorentz_projection**, PDF 34:38–39: Classical spacetime is thereby derived as a Lorentzian projection of the Hopf total geometry. Assessment: analytic_continuation_bridge_open. [Ledger](group_gravity_spectral_claims.md#gg_lorentz_projection).
- **reduction_laplace_split**, PDF 96:31–35: Fiber Fourier decomposition gives a plain base Laplacian plus k squared. Assessment: missing_connection_terms. [Ledger](reduction_knot_claims.json).
- **reduction_mass_definition**, PDF 96:36–40: Calling a Klein-Gordon coefficient mass removes every physical import. Assessment: definition_not_derivation. [Ledger](reduction_knot_claims.json).
- **sf_r28_submersion**, PDF 90:41–43: The mass identification requires only a Riemannian submersion, irrespective of whether the fiber is spatial or gauge-internal. Assessment: lorentzian_reduction_not_supplied. [Ledger](spectral_foundation_claims.md#sf_r28_submersion).

### Bounded formal evidence

- GaugeSpectralReductionObstructions.no_surjective_nonnegative_pullback: [source](../../../../lean4/GaugeSpectralReductionObstructions.lean), [checked receipt](spectral_reduction_lean_receipt.json).
- GaugeSpectralReductionObstructions.lorentz_negative_direction: [source](../../../../lean4/GaugeSpectralReductionObstructions.lean), [checked receipt](spectral_reduction_lean_receipt.json).

Written analysis: [reduction_knot_pending_review.md](reduction_knot_pending_review.md), [gravity_measurement_pending_review.md](gravity_measurement_pending_review.md), [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md).

<a id="r07"></a>
## R07. Curl, Dirac and spin representations

Sphere spectra and geometric kernel actions are imported/written. Lean checks arithmetic and an actual-representation theorem with explicit action hypotheses; it does not build the spinor bundle.

### Source and assessment

- **sf_th38_curl**, PDF 91:32–32: The curl eigenvalues are plus or minus (k+1) for nonnegative integer k. Assessment: printed_spectrum_incorrect. [Ledger](spectral_foundation_claims.md#sf_th38_curl).
- **sf_th38_same**, PDF 91:34–34: The two operators act on the same SU(2)-left-times-right eigenspaces. Assessment: eigenspace_identification_false_as_stated. [Ledger](spectral_foundation_claims.md#sf_th38_same).
- **sf_th38_shift**, PDF 91:35–36: Every Dirac eigenvalue equals the corresponding curl eigenvalue plus one-half. Assessment: common_signed_shift_false. [Ledger](spectral_foundation_claims.md#sf_th38_shift).
- **sf_th39_claim**, PDF 93:6–8: The Beltrami spectrum intrinsically contains half-integer spin without an external spinor bundle. Assessment: spinor_and_statistics_bridge_missing. [Ledger](spectral_foundation_claims.md#sf_th39_claim).

### Bounded formal evidence

- GaugeSpectralFoundationChecks.supplied_multiplicities_differ: [source](../../../../lean4/GaugeSpectralFoundationChecks.lean), [checked receipt](spectral_foundation_lean_receipt.json).
- GaugeSpectralFoundationChecks.no_common_signed_shift: [source](../../../../lean4/GaugeSpectralFoundationChecks.lean), [checked receipt](spectral_foundation_lean_receipt.json).
- GaugeSpectralFoundationChecks.kernel_element_intertwiner_zero: [source](../../../../lean4/GaugeSpectralFoundationChecks.lean), [checked receipt](spectral_foundation_lean_receipt.json).
- GaugeSpectralFoundationChecks.double_central_matrix_action: [source](../../../../lean4/GaugeSpectralFoundationChecks.lean), [checked receipt](spectral_foundation_lean_receipt.json).

Written analysis: [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md).

<a id="r08"></a>
## R08. Winding, quotient and cutoff projectors

The character witness separates cyclic invariance from fixed weight. The full restricted differential-operator spectrum remains unconstructed.

### Source and assessment

- **sf_fig_lens**, PDF 94:27–28: Fixed chi_n equivariance is identified with weights zero modulo n and the lens-space spectrum. Assessment: fixed_weight_not_cyclic_invariants. [Ledger](spectral_foundation_claims.md#sf_fig_lens).
- **sf_th36_fourier**, PDF 90:21–25: Every L2 field has a unique decomposition into integer circle-weight components. Assessment: valid_conditional_circle_decomposition. [Ledger](spectral_foundation_claims.md#sf_th36_fourier).
- **sf_coeff_multiplicity**, PDF 95:27–27: The coefficient n+1 is the SU(2) representation dimension at a winding. Assessment: weight_does_not_fix_irreducible_dimension. [Ledger](spectral_foundation_claims.md#sf_coeff_multiplicity).
- **reduction_lens_sector**, PDF 97:18–20: The lens quotient by Z_n is the same as a single fiber-winding sector. Assessment: different_restrictions. [Ledger](reduction_knot_claims.json).

### Bounded formal evidence

- GaugeTorusSpectralChecks.cyclic_invariance_does_not_select_weight: [source](../../../../lean4/GaugeTorusSpectralChecks.lean), [checked receipt](torus_spectral_lean_receipt.json).

Written analysis: [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md), [reduction_knot_pending_review.md](reduction_knot_pending_review.md), [torus_determinant_pending_review.md](torus_determinant_pending_review.md).

<a id="r09"></a>
## R09. Determinants, Gaussian normalization and masses

The finite matrices and actual one-dimensional Gaussian are not a field-theory integral. The cutoff calculation has separate actual-zeta evidence in torus_spectral_lean_receipt.json; the source's physical projector and determinant-to-mass map remain open.

### Source and assessment

- **sf_th41_allmass**, PDF 95:12–13: That single determinant encodes the complete sector mass spectrum. Assessment: single_determinant_does_not_reconstruct_spectrum. [Ledger](spectral_foundation_claims.md#sf_th41_allmass).
- **sf_th41_covariance**, PDF 94:62–63: The sector two-point function equals the unparameterized inverse kernel B_n^-1. Assessment: measure_and_normalization_missing. [Ledger](spectral_foundation_claims.md#sf_th41_covariance).
- **reduction_exponent_sign**, PDF 97:21–26: The inverse-square-root partition determinant gives the printed negative quadratic mass suppression. Assessment: algebraic_sign_and_factor_error. [Ledger](reduction_knot_claims.json).
- **sf_fig_suppression**, PDF 94:39–39: The negative zeta(3)n-squared exponential is a lens-determinant Casimir suppression. Assessment: determinant_exponent_inconsistent. [Ledger](spectral_foundation_claims.md#sf_fig_suppression).

### Bounded formal evidence

- GaugeSpectralDeterminantObstruction.equal_determinants: [source](../../../../lean4/GaugeSpectralDeterminantObstruction.lean), [checked receipt](spectral_determinant_lean_receipt.json).
- GaugeSpectralDeterminantObstruction.unequal_traces: [source](../../../../lean4/GaugeSpectralDeterminantObstruction.lean), [checked receipt](spectral_determinant_lean_receipt.json).
- GaugeSpectralDeterminantObstruction.shifted_determinants: [source](../../../../lean4/GaugeSpectralDeterminantObstruction.lean), [checked receipt](spectral_determinant_lean_receipt.json).
- GaugeSpectralReductionObstructions.inverse_sqrt_determinant_exponent: [source](../../../../lean4/GaugeSpectralReductionObstructions.lean), [checked receipt](spectral_reduction_lean_receipt.json).
- GaugeSpectralFoundationChecks.unhalved_quadratic_gaussian_variance: [source](../../../../lean4/GaugeSpectralFoundationChecks.lean), [checked receipt](spectral_foundation_lean_receipt.json).
- GaugeTorusSpectralChecks.cutoffCurlZeta_series: [source](../../../../lean4/GaugeTorusSpectralChecks.lean), [checked receipt](torus_spectral_lean_receipt.json).
- GaugeTorusSpectralChecks.cutoff_determinant_ratio_two: [source](../../../../lean4/GaugeTorusSpectralChecks.lean), [checked receipt](torus_spectral_lean_receipt.json).
- GaugeTorusSpectralChecks.cutoff_determinant_ratio_three: [source](../../../../lean4/GaugeTorusSpectralChecks.lean), [checked receipt](torus_spectral_lean_receipt.json).

Written analysis: [mass_spectrum_pending_review.md](mass_spectrum_pending_review.md), [torus_determinant_pending_review.md](torus_determinant_pending_review.md), [mass_formula_pending_review.md](mass_formula_pending_review.md).

<a id="r10"></a>
## R10. Five-sphere action and coefficient

Exterior algebra and a conditional Leibniz/Stokes consequence are checked; the manifold integration theorem is a written import. The coefficient conflict is checked using the supplied analytic expression.

### Source and assessment

- **quark_even_action**, PDF 126:36–41: The natural S5 quadratic action is (1/(2g5)) integral C wedge dC for global real two-forms. Assessment: zero_action. [Ledger](quark_mass_claims.md#quark_even_action).
- **quark_action_repeated**, PDF 132:43–48: The S5 fluctuations are governed by the repeated C wedge dC action with Hessian star d. Assessment: zero_action_repeated. [Ledger](quark_mass_claims.md#quark_action_repeated).
- **quark_coefficient_product**, PDF 133:20–30: a5 is kappa5 times gamma5 times six. Assessment: conditional_product. [Ledger](quark_mass_claims.md#quark_coefficient_product).
- **quark_coefficient_cancellation**, PDF 133:31–40: Cancelling 8 pi cubed changes the product to the printed coefficient near 3.564112. Assessment: false_cancellation. [Ledger](quark_mass_claims.md#quark_coefficient_cancellation).

### Bounded formal evidence

- GaugeFiveSphereObstructions.two_three_wedge_commute: [source](../../../../lean4/GaugeFiveSphereObstructions.lean), [checked receipt](five_sphere_lean_receipt.json).
- GaugeFiveSphereObstructions.even_square_leibniz: [source](../../../../lean4/GaugeFiveSphereObstructions.lean), [checked receipt](five_sphere_lean_receipt.json).
- GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes: [source](../../../../lean4/GaugeFiveSphereObstructions.lean), [checked receipt](five_sphere_lean_receipt.json).
- GaugeFiveSphereObstructions.five_helicity_assembly_ne: [source](../../../../lean4/GaugeFiveSphereObstructions.lean), [checked receipt](five_sphere_lean_receipt.json).

Written analysis: [quark_mass_pending_review.md](quark_mass_pending_review.md).

<a id="r11"></a>
## R11. The common-phase CP obstruction

The actual displayed shared-phase Hermitian matrix family is covered. A different matrix family with additional nonremovable phases would require a new audit.

### Source and assessment

- **flavor_shared_leading_phases**, PDF 149:59–60: The two sectors share the same holonomy phases. Assessment: shared_phase_premise. [Ledger](flavor_constants_claims.md#flavor_shared_leading_phases).
- **flavor_torsion_relative_phase**, PDF 150:3–4: Different real diagonal torsion terms induce a subleading relative CP phase. Assessment: false_phase_inference. [Ledger](flavor_constants_claims.md#flavor_torsion_relative_phase).
- **flavor_summary_cp**, PDF 153:9–9: The table's nonzero CP invariant follows from lambda_T. Assessment: contradicted_by_checked_family. [Ledger](flavor_constants_claims.md#flavor_summary_cp).

### Bounded formal evidence

- GaugeFlavorPhaseObstructions.shared_phase_removal: [source](../../../../lean4/GaugeFlavorPhaseObstructions.lean), [checked receipt](flavor_phase_lean_receipt.json).
- GaugeFlavorPhaseObstructions.shared_phase_mixing_quartet_zero: [source](../../../../lean4/GaugeFlavorPhaseObstructions.lean), [checked receipt](flavor_phase_lean_receipt.json).
- GaugeFlavorPhaseObstructions.shared_phase_pair_has_real_mixing: [source](../../../../lean4/GaugeFlavorPhaseObstructions.lean), [checked receipt](flavor_phase_lean_receipt.json).

Written analysis: [flavor_constants_pending_review.md](flavor_constants_pending_review.md).

<a id="r12"></a>
## R12. Global phase and projective measurement

Actual complex phases, rank-one matrices and projective quotients are checked. These are obstructions to the stated operations, not a replacement measurement theory.

### Source and assessment

- **holonomy_phase_projection_entropy**, PDF 78:24–27: Discarding the Hopf fiber phase produces a mixed reduced state via a partial trace. Assessment: quotient_not_tensor_trace. [Ledger](holonomy_quantization_claims.md).
- **gm_real_slice_map**, PDF 159:7–9, 159:15–19, 159:41–43: Restriction to tau=0 defines a global map from CPn to a real locus. Assessment: checked_real_part_descent_obstruction. [Ledger](gravity_measurement_claims.md#gm_real_slice_map).
- **gm_collapse_as_projection**, PDF 159:23–25: A real-slice projection produces one eigenvalue without a collapse mechanism. Assessment: unproved_measurement_claim. [Ledger](gravity_measurement_claims.md#gm_collapse_as_projection).

### Bounded formal evidence

- GaugePhaseInformationLoss.circle_outer_invariant: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [checked receipt](phase_information_lean_receipt.json).
- GaugePhaseInformationLoss.finite_phase_average: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [checked receipt](phase_information_lean_receipt.json).
- GaugeGravityMeasurementObstructions.same_complex_ray: [source](../../../../lean4/GaugeGravityMeasurementObstructions.lean), [checked receipt](gravity_measurement_lean_receipt.json).
- GaugeGravityMeasurementObstructions.different_real_rays: [source](../../../../lean4/GaugeGravityMeasurementObstructions.lean), [checked receipt](gravity_measurement_lean_receipt.json).
- GaugeGravityMeasurementObstructions.real_part_does_not_descend: [source](../../../../lean4/GaugeGravityMeasurementObstructions.lean), [checked receipt](gravity_measurement_lean_receipt.json).

Written analysis: [holonomy_quantization_review.md](holonomy_quantization_review.md), [gravity_measurement_pending_review.md](gravity_measurement_pending_review.md).

<a id="r13"></a>
## R13. Compactness, gaps and the ultraviolet claim

Actual circle modes have a positive gap and unbounded eigenvalues. This refutes the asserted high-energy cutoff inference, not every possible finite quantum theory on a compact space.

### Source and assessment

- **rp_strict_gap**, PDF 207:43–44: Compactness ensures a strictly positive fluctuation-Laplacian gap. Assessment: kernel_restriction_missing. [Ledger](renormalization_predictions_claims.md#rp_strict_gap).
- **rp_gap_high_cutoff**, PDF 208:18–21: The spectral gap cuts off high-energy modes and forbids arbitrarily high frequencies. Assessment: false_spectral_inference. [Ledger](renormalization_predictions_claims.md#rp_gap_high_cutoff).
- **ca_conclusion_uv**, PDF 218:18–19: Compactness guarantees ultraviolet finiteness. Assessment: invalid_compactness_inference. [Ledger](calibration_appendix_claims.md#ca_conclusion_uv).
- **ca_conclusion_unique_vacuum**, PDF 218:19–20: Theorem 10 enforces a unique physical vacuum. Assessment: reference_scope_mismatch. [Ledger](calibration_appendix_claims.md#ca_conclusion_unique_vacuum).

### Bounded formal evidence

- GaugeRenormalizationPredictionObstructions.positive_circle_modes_have_gap: [source](../../../../lean4/GaugeRenormalizationPredictionObstructions.lean), [checked receipt](renormalization_predictions_lean_receipt.json).
- GaugeRenormalizationPredictionObstructions.positive_circle_spectrum_unbounded: [source](../../../../lean4/GaugeRenormalizationPredictionObstructions.lean), [checked receipt](renormalization_predictions_lean_receipt.json).

Written analysis: [renormalization_predictions_pending_review.md](renormalization_predictions_pending_review.md), [regularization_anomaly_pending_review.md](regularization_anomaly_pending_review.md), [black_hole_regularity_pending_review.md](black_hole_regularity_pending_review.md).

<a id="r14"></a>
## R14. Numerical reproduction and calibration

The alpha expression is independently bounded in Lean. The existing Rust replay has now been freshly compiled with its dependency crates and reproduces all 39 rows byte for byte. Compiler/toolchain trust, physical matching, theory uncertainty and full numerical-owner proofs remain explicit limits.

### Source and assessment

- **ca_index_alpha**, PDF 217:43–43: Alpha is derived spectrally as approximately 1/137.036. Assessment: rounded_similarity_not_precision_agreement. [Ledger](calibration_appendix_claims.md#ca_index_alpha).
- **ca_index_quarks**, PDF 217:41–41: All six quark masses agree within PDG uncertainties. Assessment: conditional_arithmetic_supported. [Ledger](calibration_appendix_claims.md#ca_index_quarks).
- **ca_index_neutrinos**, PDF 217:42–42: Neutrino mass splittings agree with PDG and the ordering is normal. Assessment: conditional_splittings_supported_ordering_assigned. [Ledger](calibration_appendix_claims.md#ca_index_neutrinos).
- **ca_conclusion_masses_noinput**, PDF 218:31–32: Theorem 41 yields exact masses with no phenomenological input. Assessment: contradicted_by_explicit_scale_input. [Ledger](calibration_appendix_claims.md#ca_conclusion_masses_noinput).

### Bounded formal evidence

- GaugeCalibrationAppendixChecks.printed_inverse_decimal_bounds: [source](../../../../lean4/GaugeCalibrationAppendixChecks.lean), [checked receipt](calibration_appendix_lean_receipt.json).
- GaugeCalibrationAppendixChecks.printed_reference_alpha_pull: [source](../../../../lean4/GaugeCalibrationAppendixChecks.lean), [checked receipt](calibration_appendix_lean_receipt.json).
- GaugeCalibrationAppendixChecks.codata_2022_alpha_pull: [source](../../../../lean4/GaugeCalibrationAppendixChecks.lean), [checked receipt](calibration_appendix_lean_receipt.json).
- GaugeCalibrationAppendixChecks.anchor_removes_one_scale: [source](../../../../lean4/GaugeCalibrationAppendixChecks.lean), [checked receipt](calibration_appendix_lean_receipt.json).

Written analysis: [calibration_appendix_pending_review.md](calibration_appendix_pending_review.md).

<a id="r15"></a>
## R15. What the author's Lean appendix proves

The reviewed reconstruction compiles on installed Lean 4.35.0. It is not the unavailable original source or a Lean 4.32.2 replay. Parameters and supplied classification premises are not proved physical facts.

### Source and assessment

- **fb_map_holonomy**, PDF 226:34–35: The charge-holonomy kernel formalizes Theorem 6. Assessment: conditional_kernel_not_full_specialization. [Ledger](formal_bayes_claims.md#fb_map_holonomy).
- **fb_map_ring**, PDF 226:35–37: The domain/idempotent and product results are the algebraic heart of Corollary 4, using H*(CP∞;Z) ≅ Z[c1]. Assessment: valid_ring_kernel_missing_topological_bridge. [Ledger](formal_bayes_claims.md#fb_map_ring).
- **fb_map_classifying**, PDF 226:37–37: classifying_unique formalizes Theorem 7, Steps 1–3. Assessment: conditional_representability_kernel_checked. [Ledger](formal_bayes_claims.md#fb_map_classifying).
- **fb_map_completeness**, PDF 226:40–43: Every field configuration over any admissible base is a pullback of the universal bundle. Assessment: physical_completeness_not_established. [Ledger](formal_bayes_claims.md#fb_map_completeness).

### Bounded formal evidence

- TUFT.trivial_holonomy_admits_all: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.charge_quantization_forces_holonomy: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.domain_idempotents_trivial: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.product_has_zero_divisors: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.classifying_unique: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).
- TUFT.every_field_configuration_is_in_the_bundle: [source](../../../../lean4/GaugeAuthorForcingCore.lean), [checked receipt](author_forcing_core_lean_receipt.json).

Written analysis: [formal_bayes_pending_review.md](formal_bayes_pending_review.md).

<a id="r16"></a>
## R16. Counts, likelihood and posterior algebra

These are checked algebra and supplied-input probability calculations. They do not establish the empirical likelihood, independence, covariance, alternative theory or probability of physical truth.

### Source and assessment

- **fb_likelihood_formula**, PDF 232:38–48: The Bayes factor is (sigma_alt/sigma_TUFT)^N times exp(-sum r_i^2/2). Assessment: not_general_two_gaussian_likelihood_ratio. [Ledger](formal_bayes_claims.md#fb_likelihood_formula).
- **fb_mean_square_substitution**, PDF 232:49–55: The sum of squared residuals can be approximated by N times the square of the mean residual. Assessment: dispersion_dropped_without_bound. [Ledger](formal_bayes_claims.md#fb_mean_square_substitution).
- **fb_posterior_inputs**, PDF 233:3–5: The posterior uses B=8.6*10^29 and prior 10^-6. Assessment: supplied_arithmetic_inputs. [Ledger](formal_bayes_claims.md#fb_posterior_inputs).
- **fb_posterior_gap**, PDF 233:5–5: The resulting posterior is approximately 1 - 1.2*10^-17. Assessment: arithmetic_refuted. [Ledger](formal_bayes_claims.md#fb_posterior_gap).
- **fb_posterior_lower_bound**, PDF 233:6–6: The posterior exceeds 0.99999999999999998 despite the small prior. Assessment: conditional_arithmetic_true. [Ledger](formal_bayes_claims.md#fb_posterior_lower_bound).

### Bounded formal evidence

- GaugeFormalBayesChecks.listed_constraint_count_not_thirty: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).
- GaugeFormalBayesChecks.sum_squared_deviations: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).
- GaugeFormalBayesChecks.printed_exponent_differs_at_nonzero_residual: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).
- GaugeFormalBayesChecks.printed_posterior_gap_incorrect: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).
- GaugeFormalBayesChecks.printed_posterior_lower_bound_still_holds_conditionally: [source](../../../../lean4/GaugeFormalBayesChecks.lean), [checked receipt](formal_bayes_lean_receipt.json).

Written analysis: [formal_bayes_pending_review.md](formal_bayes_pending_review.md).

<a id="r17"></a>
## R17. Retained gauge interactions and energy nonuniqueness

The eight pure-gauge interaction groups match under the declared classical conventions. The six weak-sector groups recur on p.85 with the same coefficients and contractions; the repeated display reuses that check. Lean checks component algebra and real calculus; the nonlinear energy's smooth bundle variation and integration are written. This does not derive physical fields, numerical couplings or quantization, and does not refute a theorem explicitly restricted to quadratic curvature.

### Source and assessment

- **af_qcd_cubic**, PDF 59:49–49: The printed cubic gluon term has the claimed Yang–Mills coefficient and index contraction. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_qcd_cubic).
- **af_qcd_quartic**, PDF 59:49–49: The printed quartic gluon term has the claimed Yang–Mills coefficient and index contraction. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_qcd_quartic).
- **af_zww_cubic**, PDF 60:7–10: The displayed ZWW derivative interactions have the conventional coefficients and contractions. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_zww_cubic).
- **af_aww_cubic**, PDF 60:11–14: The displayed photon-WW derivative interactions have the conventional coefficients and contractions. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_aww_cubic).
- **af_wwww_quartic**, PDF 60:15–15: The two four-W contractions have the conventional relative coefficients. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_wwww_quartic).
- **af_zzww_quartic**, PDF 60:16–16: The two ZZWW contractions have the conventional relative coefficients. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_zzww_quartic).
- **af_aaww_quartic**, PDF 60:17–17: The two photon-photon-WW contractions have the conventional relative coefficients. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_aaww_quartic).
- **af_azww_quartic**, PDF 60:18–18: The mixed photon-Z-WW contractions and Hermitian conjugate have the conventional coefficients. Assessment: component_coefficient_matches_under_stated_conventions. [Ledger](action_foundation_claims.md#af_azww_quartic).
- **af_proof_energy_continuation**, PDF 65:48–49: The source claims that Yang–Mills is the unique gauge-invariant energy with second-order Euler–Lagrange equations; the sentence continues on p.66. Assessment: false_without_quadratic_restriction. [Ledger](action_foundation_claims.md#af_proof_energy_continuation).

- **holonomy_expanded_cubic_vertices**, PDF 85:8–15: The repeated ZWW and AWW cubic groups match the checked component expansion; derivation from the universal action remains open. [Ledger](holonomy_quantization_claims.md#holonomy_expanded_cubic_vertices).
- **holonomy_expanded_quartic_vertices**, PDF 85:16–19: The repeated four-W, ZZWW, AAWW and AZWW groups match, including the mixed Hermitian-conjugate term; the physical reduction remains open. [Ledger](holonomy_quantization_claims.md#holonomy_expanded_quartic_vertices).

### Bounded formal evidence

- GaugeActionInteractionChecks.curvature_pair_expansion: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.antisymmetric_cross_sum: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.charged_pair_normalization: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.charged_pair_components: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.charged_pair_conjugation: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.symmetrized_contraction: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.weak_cubic_pair: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.four_w_pair: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.neutral_four_pair: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.cubic_neutral_linear: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.neutral_quartic_mixing: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.nonlinear_density_nonnegative: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.nonlinear_density_not_quadratic: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.nonlinear_density_derivative: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.nonlinear_flux_derivative: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).
- GaugeActionInteractionChecks.nonlinear_principal_coefficient_positive: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [checked receipt](action_interaction_lean_receipt.json).

Written analysis: [action_interaction_review.md](action_interaction_review.md), [action_section_pending_review.md](action_section_pending_review.md), [holonomy_quantization_review.md](holonomy_quantization_review.md).

<a id="topic-map"></a>
<a id="r18"></a>
## R18. Connections and compatible metrics

A global real-coordinate model checks the action and derivatives, nonunique equivariant complements, and fixed versus adapted metrics. The general principal-bundle API, full affine classification and Hopf-specific geometry are not claimed.

### Source and assessment

- **contact_metric_forces_all_connections**, PDF 50:18–22: An invariant metric forces the chosen connection complement to equal the orthogonal complement. Assessment: false_as_universal_statement. [Ledger](contact_transport_review.md#contact_metric_forces_all_connections).
- **contact_connection_additional_datum**, PDF 51:42–46, 53:38–40: The vertical distribution follows from the projection; a connection is additional affine data. Assessment: conditional_standard_result. [Ledger](contact_transport_review.md#contact_connection_additional_datum).

### Bounded formal evidence

- GaugeConnectionMetricChoices.connection_complement: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).
- GaugeConnectionMetricChoices.different_connections: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).
- GaugeConnectionMetricChoices.fixed_metric_counterexample: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).
- GaugeConnectionMetricChoices.metric_positive_definite: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).
- GaugeConnectionMetricChoices.adapted_metric_orthogonal: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).
- GaugeConnectionMetricChoices.metric_depends_on_connection: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json).

Written analysis: [the explicit counterexample and repair](contact_transport_review.md#connection-metric-calculation).

<a id="r19"></a>
## R19. Prequantization, state dependence and topology

All polynomial observables and sections in two variables are checked, with no degree cutoff. A separate exact Hermitian matrix witness addresses state-dependent expectations. Smooth bundle interpretation, Hilbert-domain analysis, the general uncertainty theorem and global holonomy example remain written or open.

### Source and assessment

- **contact_prequantization_convention**, PDF 52:40–46: The displayed Kostant-Souriau commutator is equivalent to curvature i omega/hbar. Assessment: conditional_convention_resolved. [Ledger](contact_transport_review.md#contact_prequantization_convention).
- **contact_transport_uncertainty**, PDF 53:3–7: The four stated transport-momentum and curvature conditions are equivalent. Assessment: quantifier_and_domain_gap. [Ledger](contact_transport_review.md#contact_transport_uncertainty).
- **contact_flat_global_frame**, PDF 53:5–7: No covariantly constant global trivialization is equivalent to nonzero curvature. Assessment: false_without_holonomy_hypothesis. [Ledger](contact_transport_review.md#contact_flat_global_frame).

### Bounded formal evidence

- GaugePrequantizationChecks.prequantum_commutator: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).
- GaugePrequantizationChecks.dirac_condition_iff: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).
- GaugePrequantizationChecks.connection_curvature: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).
- GaugePrequantizationChecks.connection_to_prequantum: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).
- GaugePrequantizationChecks.commutator_expectation_zero: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).
- GaugePrequantizationChecks.variance_values: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).

Written analysis: [prequantization review](prequantization_review.md). All 44 contact assessments have an [assumption and repair ledger](contact_assumption_ledger.md).

## Full coverage and topic map

The ledger has 3,852 provisional assessments across all 247 pages. It includes thirty assessments anchored only to separately recovered visual text. Every extracted fragment is initially classified; this is not a certificate that every compound sentence has reached its final atomic decomposition.

| Companion ledger | Anchored PDF pages | Assessments |
| --- | --- | --- |
| [introduction_claims.md](introduction_claims.md) | 1–2, 6–12 | 239 |
| [foundation_claims.md](foundation_claims.md) | 13–29 | 335 |
| [group_gravity_spectral_claims.md](group_gravity_spectral_claims.md) | 30–49 | 329 |
| [contact_transport_claims.json](contact_transport_claims.json) | 50–55 | 44 |
| [action_foundation_claims.md](action_foundation_claims.md) | 56–65 | 283 |
| [action_operator_claims.json](action_operator_claims.json) | 66–75 | 62 |
| [holonomy_quantization_claims.json](holonomy_quantization_claims.md) | 76–85 | 69 |
| [spectral_foundation_claims.md](spectral_foundation_claims.md) | 86–95 | 321 |
| [reduction_knot_claims.json](reduction_knot_claims.json) | 96–105 | 98 |
| [torus_determinant_claims.md](torus_determinant_claims.md) | 106–115 | 111 |
| [mass_formula_claims.md](mass_formula_claims.md) | 116–125 | 107 |
| [quark_mass_claims.md](quark_mass_claims.md) | 126–135 | 118 |
| [neutrino_massless_claims.md](neutrino_massless_claims.md) | 136–145 | 177 |
| [flavor_constants_claims.md](flavor_constants_claims.md) | 146–155 | 174 |
| [gravity_measurement_claims.md](gravity_measurement_claims.md) | 156–165 | 175 |
| [cosmology_worldline_claims.md](cosmology_worldline_claims.md) | 166–175 | 159 |
| [dark_sector_claims.md](dark_sector_claims.md) | 176–185 | 149 |
| [black_hole_regularity_claims.md](black_hole_regularity_claims.md) | 186–195 | 146 |
| [regularization_anomaly_claims.md](regularization_anomaly_claims.md) | 196–205 | 164 |
| [renormalization_predictions_claims.md](renormalization_predictions_claims.md) | 206–215 | 212 |
| [calibration_appendix_claims.md](calibration_appendix_claims.md) | 216–219, 221–226 | 240 |
| [formal_bayes_claims.md](formal_bayes_claims.md) | 226–233 | 131 |
| [bibliography_claims.md](bibliography_claims.md) | 235, 243, 246–247 | 9 |

## Formal corpus and numerical provenance

The current corpus has 29 bound Lean modules and 479 printed declarations with successful recorded checks. Counts include definitions as well as theorems and are not a percentage of the manuscript proved. Each source receipt states its assumptions, library/tool provenance and limits. The prequantization continuation adds 25 checked declarations and revalidates the earlier bindings; it does not rebuild every earlier module.

| Lean source | Printed declarations | Receipt |
| --- | ---: | --- |
| [GaugeBlackHoleRegularityObstructions.lean](../../../../lean4/GaugeBlackHoleRegularityObstructions.lean) | 33 | [black_hole_regularity_lean_receipt.json](black_hole_regularity_lean_receipt.json) |
| [GaugeCalibrationAppendixChecks.lean](../../../../lean4/GaugeCalibrationAppendixChecks.lean) | 10 | [calibration_appendix_lean_receipt.json](calibration_appendix_lean_receipt.json) |
| [GaugeChargePhaseDescent.lean](../../../../lean4/GaugeChargePhaseDescent.lean) | 4 | [phase_descent_lean_receipt.json](phase_descent_lean_receipt.json) |
| [GaugeCosmologyWorldlineObstructions.lean](../../../../lean4/GaugeCosmologyWorldlineObstructions.lean) | 27 | [cosmology_worldline_lean_receipt.json](cosmology_worldline_lean_receipt.json) |
| [GaugeDarkSectorObstructions.lean](../../../../lean4/GaugeDarkSectorObstructions.lean) | 30 | [dark_sector_lean_receipt.json](dark_sector_lean_receipt.json) |
| [GaugeDeterminantInformationLoss.lean](../../../../lean4/GaugeDeterminantInformationLoss.lean) | 4 | [determinant_lean_receipt.json](determinant_lean_receipt.json) |
| [GaugeFiveSphereObstructions.lean](../../../../lean4/GaugeFiveSphereObstructions.lean) | 20 | [five_sphere_lean_receipt.json](five_sphere_lean_receipt.json) |
| [GaugeFlavorPhaseObstructions.lean](../../../../lean4/GaugeFlavorPhaseObstructions.lean) | 30 | [flavor_phase_lean_receipt.json](flavor_phase_lean_receipt.json) |
| [GaugeGravityMeasurementObstructions.lean](../../../../lean4/GaugeGravityMeasurementObstructions.lean) | 28 | [gravity_measurement_lean_receipt.json](gravity_measurement_lean_receipt.json) |
| [GaugeNeutrinoModeObstructions.lean](../../../../lean4/GaugeNeutrinoModeObstructions.lean) | 16 | [neutrino_mode_lean_receipt.json](neutrino_mode_lean_receipt.json) |
| [GaugePhaseInformationLoss.lean](../../../../lean4/GaugePhaseInformationLoss.lean) | 5 | [phase_information_lean_receipt.json](phase_information_lean_receipt.json) |
| [GaugeRegularizationAnomalyObstructions.lean](../../../../lean4/GaugeRegularizationAnomalyObstructions.lean) | 41 | [regularization_anomaly_lean_receipt.json](regularization_anomaly_lean_receipt.json) |
| [GaugeRenormalizationPredictionObstructions.lean](../../../../lean4/GaugeRenormalizationPredictionObstructions.lean) | 23 | [renormalization_predictions_lean_receipt.json](renormalization_predictions_lean_receipt.json) |
| [GaugeRightActionEquivariance.lean](../../../../lean4/GaugeRightActionEquivariance.lean) | 3 | [right_action_lean_receipt.json](right_action_lean_receipt.json) |
| [GaugeSpectralDeterminantObstruction.lean](../../../../lean4/GaugeSpectralDeterminantObstruction.lean) | 5 | [spectral_determinant_lean_receipt.json](spectral_determinant_lean_receipt.json) |
| [GaugeSpectralReductionObstructions.lean](../../../../lean4/GaugeSpectralReductionObstructions.lean) | 8 | [spectral_reduction_lean_receipt.json](spectral_reduction_lean_receipt.json) |
| [GaugeTorsionQuadraticObstruction.lean](../../../../lean4/GaugeTorsionQuadraticObstruction.lean) | 8 | [torsion_quadratic_lean_receipt.json](torsion_quadratic_lean_receipt.json) |
| [GaugeTorsorOriginObstruction.lean](../../../../lean4/GaugeTorsorOriginObstruction.lean) | 4 | [torsor_origin_lean_receipt.json](torsor_origin_lean_receipt.json) |
| [GaugeTorusSpectralChecks.lean](../../../../lean4/GaugeTorusSpectralChecks.lean) | 21 | [torus_spectral_lean_receipt.json](torus_spectral_lean_receipt.json) |
| [GaugeAuthorForcingCore.lean](../../../../lean4/GaugeAuthorForcingCore.lean) | 10 | [author_forcing_core_lean_receipt.json](author_forcing_core_lean_receipt.json) |
| [GaugeFormalBayesChecks.lean](../../../../lean4/GaugeFormalBayesChecks.lean) | 22 | [formal_bayes_lean_receipt.json](formal_bayes_lean_receipt.json) |
| [GaugeIntroductionChecks.lean](../../../../lean4/GaugeIntroductionChecks.lean) | 4 | [introduction_lean_receipt.json](introduction_lean_receipt.json) |
| [GaugeFoundationChecks.lean](../../../../lean4/GaugeFoundationChecks.lean) | 20 | [foundation_lean_receipt.json](foundation_lean_receipt.json) |
| [GaugeGroupGravityChecks.lean](../../../../lean4/GaugeGroupGravityChecks.lean) | 8 | [group_gravity_lean_receipt.json](group_gravity_lean_receipt.json) |
| [GaugeActionFoundationChecks.lean](../../../../lean4/GaugeActionFoundationChecks.lean) | 12 | [action_foundation_lean_receipt.json](action_foundation_lean_receipt.json) |
| [GaugeSpectralFoundationChecks.lean](../../../../lean4/GaugeSpectralFoundationChecks.lean) | 10 | [spectral_foundation_lean_receipt.json](spectral_foundation_lean_receipt.json) |
| [GaugeActionInteractionChecks.lean](../../../../lean4/GaugeActionInteractionChecks.lean) | 16 | [action_interaction_lean_receipt.json](action_interaction_lean_receipt.json) |
| [GaugeConnectionMetricChoices.lean](../../../../lean4/GaugeConnectionMetricChoices.lean) | 32 | [connection_metric_lean_receipt.json](connection_metric_lean_receipt.json) |
| [GaugePrequantizationChecks.lean](../../../../lean4/GaugePrequantizationChecks.lean) | 25 | [prequantization_lean_receipt.json](prequantization_lean_receipt.json) |

The [appendix replay](calibration_appendix_numeric_replay.json) records 39 exact rational interval rows and the calibrated values described in the reader. The [earlier Rust receipt](calibration_appendix_rust_receipt.json) preserves the cached-library run; the [source-build audit](calibration_source_build.md) and [new receipt](calibration_source_build_receipt.json) record the completed fresh compilation and identical replay. Formula evaluation, physical derivation and statistical validation remain separate.

The DAG validator checks identities, endpoints, declared bindings and acyclicity of the condensed review view. The original source graph preserves qualified reference cycles. Neither the DAG nor its successful validation proves that a cited theorem supports its use.

## Remaining reader-edition work

- Challenge the final atomic and dependency completeness of every provisional assessment.
- Resolve ambiguous references and verify remaining primary-source editions, including the corrected determinant publication.
- Complete applicable formal specializations, including the smooth-bundle variation and physical field maps. The eight pure-gauge coefficient groups and the unqualified energy-uniqueness assertion are assessed in R17.
- Finish the source-faithful corrected Markdown edition and visual layout review.
- Reconcile historical progress notes, verify every reader claim against its exact evidence and prepare the final presentation.

