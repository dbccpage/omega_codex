# Quark-shell claim ledger: PDF pages 126–135

Quark-shell derivation and beginning of the neutrino section. Exact mappings are provisional; unproved geometric and physical bridges are retained as repair obligations.

The source formulas are assessed as printed. All assignments are provisional; full semantic completeness and manifold/physical formalization remain open.

## quark_boson_linear

Source: PDF p. 126, extracted lines 3–4.

The bosonic helicity coefficient is the linear term of the complement zeta derivative.

Premises: Complement spectral problem.

Verdict: **uncomputed_coefficient**. No domain, eigenvalue family or derivative producing this coefficient is exhibited.

Repair cost: Define the bosonic boundary problem and calculate the coefficient.

Formal status: Written assessment; full claim formalization pending.

## quark_boson_quadratic

Source: PDF p. 126, extracted lines 4–6.

The quadratic determinant coefficient equals (alpha/pi) times the tree W factor.

Premises: Electromagnetic coupling and W normalization.

Verdict: **unproved_identification**. An electromagnetic prefactor does not calculate the spectral derivative.

Repair cost: Derive the n-dependent determinant with units and multiplicities.

Formal status: Written assessment; full claim formalization pending.

## quark_boson_level_shift

Source: PDF p. 126, extracted lines 6–8.

Linking number one adds zetaB to the Chern-Simons level, giving 8.002012.

Premises: Hopf linking and phase prescription.

Verdict: **phase_level_conflation**. A link number does not supply the claimed phase coefficient or an allowed noninteger CS level.

Repair cost: Specify gauge group, large-gauge transformations and effective-action convention.

Formal status: Written assessment; full claim formalization pending.

## quark_boson_common_origin

Source: PDF p. 126, extracted lines 8–10.

The same coefficient governs knot and link sectors because both are electromagnetic.

Premises: Common physical interpretation.

Verdict: **universality_unproved**. A shared interaction does not imply equality of different spectral invariants.

Repair cost: Compute both sectors and prove the equality.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_hopf

Source: PDF p. 126, extracted lines 11–14.

Quarks are modeled on the S1 to S5 to CP2 Hopf bundle.

Premises: Chosen particle-shell identification.

Verdict: **supplied_model**. The standard Hopf bundle does not by itself identify a quark observable.

Repair cost: Separate bundle construction from the physical identification.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_chain

Source: PDF p. 126, extracted lines 15–19.

Torsion action forces a coexact two-form and two masses per generation.

Premises: Torsion-to-curl and mode-to-mass bridges.

Verdict: **chain_fails**. The displayed action has zero global integral and form degree alone does not force two masses.

Repair cost: Replace the action and derive the field, spectrum and observable map.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_knot_import

Source: PDF p. 126, extracted lines 20–26.

Canonical S3 inclusion forces a knot-complement torsion factor without new input.

Premises: Distinguished S3 inclusion and defect data.

Verdict: **extra_structure_unpaid**. An embedded circle in S5 has different complement topology; retaining its S3 knot data needs a marked sub-shell and coupling.

Repair cost: Specify the defect and prove determinant factorization for that boundary problem.

Formal status: Written assessment; full claim formalization pending.

## quark_torsion_norm

Source: PDF p. 126, extracted lines 27–32.

The starting action is alpha5 times the integral of TA wedge star TA.

Premises: Metric, coefficient pairing and normalization.

Verdict: **supplied_action**. The norm functional is a choice already subject to the earlier uniqueness counterexample.

Repair cost: Specify admissible actions and justify this selection.

Formal status: Written assessment; full claim formalization pending.

## quark_hodge_degree

Source: PDF p. 126, extracted lines 33–36.

Hodge star maps two-forms to one-forms on S3 and three-forms on S5.

Premises: Oriented Riemannian metrics.

Verdict: **standard_degree_count**. These degree counts are correct but do not select coexact dynamics.

Repair cost: Retain the count and prove the dynamical restriction separately.

Formal status: Written assessment; full claim formalization pending.

## quark_even_action

Source: PDF p. 126, extracted lines 36–41.

The natural S5 quadratic action is (1/(2g5)) integral C wedge dC for global real two-forms.

Premises: Global ordinary C, exterior Leibniz rule and closed-manifold Stokes.

Verdict: **zero_action**. d(C wedge C)=2 C wedge dC, so the integral is zero.

Repair cost: Change the field/pairing or action and redo the subsequent Hessian and spectrum.

Formal status: GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_even_hessian

Source: PDF p. 126, extracted lines 42–45.

The Hessian of that action is star d and forces the quark sector.

Premises: Equation 104.

Verdict: **false_hessian**. The zero functional has zero Hessian; the real star d operator is formally skew in dimension five.

Repair cost: Use a valid nonzero action and derive its symmetric Hessian and domain.

Formal status: GaugeFiveSphereObstructions.skew_inner_self_zero; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_curl_square

Source: PDF p. 127, extracted lines 3–6.

B5 squared equals the coexact Hodge Laplacian plus four.

Premises: B5 defined as real star d.

Verdict: **wrong_operator_identity**. For coexact two-forms in dimension five, (star d)^2 is minus Delta; multiplying by i changes the operator.

Repair cost: Fix real/complex conventions and recompute the operator square.

Formal status: Written assessment; full claim formalization pending.

## quark_coexact_spectrum

Source: PDF p. 127, extracted lines 6–9.

The coexact two-form Laplace eigenvalues are k(k+4).

Premises: Round unit S5 and k starting at one.

Verdict: **scalar_spectrum_substitution**. The coexact two-form values are (k+2)^2; the displayed expression is the scalar spectrum.

Repair cost: Use the appropriate form spectrum with a verified indexing convention.

Formal status: Written assessment; full claim formalization pending.

## quark_curl_eigenvalues

Source: PDF p. 127, extracted lines 10–11.

Real star d has positive eigenvalues j for j at least three.

Premises: Equation 105 and selected sign.

Verdict: **wrong_real_spectrum**. Nonzero real eigenvalues are impossible for a real skew operator; i star d has both signs.

Repair cost: Define complex curl, absolute curl or a spectral projection explicitly.

Formal status: GaugeFiveSphereObstructions.skew_real_eigenvalue_zero; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_curl_multiplicity

Source: PDF p. 127, extracted lines 12–13.

Each displayed positive curl eigenvalue has multiplicity (j^2-1)(j^2-4)/2.

Premises: Positive branch of i star d.

Verdict: **double_multiplicity**. The displayed multiplicity counts both signs of complex curl, rather than one sign.

Repair cost: Choose the spectral problem and use multiplicity divided by four per sign.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_zeta

Source: PDF p. 127, extracted lines 14–15.

The printed multiplicities give half of zeta(s-4)-5zeta(s-2)+4zeta(s).

Premises: Analytic continuation of the displayed positive absolute spectrum.

Verdict: **conditional_formula**. The algebra fits the displayed multiplicities, but not the real operator or single signed branch claimed.

Repair cost: Bind the series and continuation to a correctly defined operator.

Formal status: Written assessment; full claim formalization pending.

## quark_contact_form

Source: PDF p. 127, extracted lines 16–18.

The canonical contact form satisfies d eta=2 omegaFS.

Premises: Orientation and Fubini-Study normalization.

Verdict: **conventions_required**. The printed sign and fiber orientation must agree with the selected curvature convention.

Repair cost: State orientation, pullback and curvature normalization.

Formal status: Written assessment; full claim formalization pending.

## quark_contact_volume

Source: PDF p. 127, extracted lines 19–35.

The contact normalization is 8 pi cubed.

Premises: Normalized fiber integral and base symplectic volume.

Verdict: **conditional_geometric_value**. This follows for the matching Hopf/contact conventions, not from a generic two-form helicity.

Repair cost: Supply the normalization calculation and keep the two integrals distinct.

Formal status: Written assessment; full claim formalization pending.

## quark_zeta_omission

Source: PDF p. 127, extracted lines 36–37.

The derivative of the displayed zeta is half of zeta'(-4)-5zeta'(-2).

Premises: Equation 108.

Verdict: **missing_log_term**. The derivative includes 2 zeta'(0)=-log(2 pi), which is nonzero.

Repair cost: Restore the term and propagate it through determinant-derived scales.

Formal status: GaugeFiveSphereObstructions.fiveSphereZeta_derivative_not_truncated; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_coupling_distribution

Source: PDF p. 127, extracted lines 38–39.

Dividing the spectral contribution over six framing units fixes kappa5.

Premises: Framing equals six and chosen exponential normalization.

Verdict: **normalization_unproved**. A finite cyclic symmetry does not fix the overall scale or convert determinant to coupling.

Repair cost: Specify the measure and normalization law, then recompute with the missing term.

Formal status: Written assessment; full claim formalization pending.

## quark_scale_degree

Source: PDF p. 127, extracted lines 40–42.

Form degree two forces the exponent six divided by two in the scale.

Premises: Framing and degree counts.

Verdict: **unproved_exponent**. The arithmetic is correct; the rule converting it into a coupling power is not derived.

Repair cost: Derive scale matching and dimensional dependence from the action.

Formal status: Written assessment; full claim formalization pending.

## quark_scale_clifford

Source: PDF p. 127, extracted lines 43–46.

The Clifford radius fixes volume factor 2 pi/sqrt(3) and Lambda5.

Premises: Chosen orbit and volume prescription.

Verdict: **unproved_scale**. A radius alone does not choose this factor or establish a mass observable.

Repair cost: Define the measure, domain and physical normalization.

Formal status: Written assessment; full claim formalization pending.

## quark_scale_numeric

Source: PDF p. 127, extracted lines 47–48.

The shell scale evaluates to 0.0609144 MeV.

Premises: Equation 110 and electroweak VEV.

Verdict: **numeric_replay_pending**. The printed value is not yet independently reconstructed from unrounded inputs.

Repair cost: Replay the formula using bounded arithmetic and a specified VEV convention.

Formal status: Written assessment; full claim formalization pending.

## quark_linear_coefficient

Source: PDF p. 128, extracted lines 3–15.

The determinant fixes a5=exp(spectral5/6)sqrt(3)(2+zeta(3)/(4 pi^2)).

Premises: Later coefficient assembly.

Verdict: **false_assembly**. The later stated factors multiply to 6 sqrt(3) exp(spectral5/6), a different value.

Repair cost: Correct the assembly and recalculate all predictions.

Formal status: GaugeFiveSphereObstructions.five_helicity_assembly_ne; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_quadratic_coefficient

Source: PDF p. 128, extracted lines 16–19.

The S5 Ray-Singer contribution is C5=zeta(3)/12 and fixes common growth.

Premises: Unshown winding-sector torsion evaluation.

Verdict: **unproved_coefficient**. A shell zeta value is not an n-sector determinant or torsion combination.

Repair cost: Give the twisted complexes and calculate their sector dependence.

Formal status: Written assessment; full claim formalization pending.

## quark_s3_single_sector

Source: PDF p. 128, extracted lines 20–22.

A one-form on S3 has only one effective sector per winding.

Premises: Hodge degree reduction.

Verdict: **false_dimension_inference**. A one-form also has horizontal and vertical components; Hodge degree does not select one mass.

Repair cost: Specify an invariant projection and prove its spectral effect.

Formal status: Written assessment; full claim formalization pending.

## quark_u1_decomposition

Source: PDF p. 128, extracted lines 23–27.

Horizontal-horizontal and horizontal-vertical components are the standard two U1 weight sectors.

Premises: Hopf action and coexact restriction.

Verdict: **representation_misidentified**. Index type and fiber-reversal parity are not weights of the connected U1 action; coexactness need not preserve the pointwise splitting.

Repair cost: Construct the actual group action and invariant operator decomposition.

Formal status: Written assessment; full claim formalization pending.

## quark_stronger_coupling

Source: PDF p. 128, extracted lines 28–29.

The mixed sector necessarily couples more strongly and lifts the degeneracy.

Premises: Torsion sourced by fiber twist.

Verdict: **splitting_unproved**. Neither an operator nor its unequal sector eigenvalues is calculated.

Repair cost: Define the coupling and compute both blocks.

Formal status: Written assessment; full claim formalization pending.

## quark_contraction_zero

Source: PDF p. 128, extracted lines 30–36.

Contracting eta wedge d eta with a horizontal two-form vanishes at leading order.

Premises: Unspecified Clifford contraction.

Verdict: **false_index_argument**. With eta=e5 and d eta=e1 wedge e2+e3 wedge e4, contraction by e1 wedge e2 has a nonzero e5 component.

Repair cost: Define the Clifford operation and evaluate it explicitly before claiming a splitting.

Formal status: Written assessment; full claim formalization pending.

## quark_fiber_integral

Source: PDF p. 128, extracted lines 37–41.

The torsion three-form integrates to 4 pi squared over a Hopf-fiber fundamental domain.

Premises: A one-dimensional Hopf fiber.

Verdict: **degree_mismatch**. A three-form cannot be integrated as stated over a one-dimensional fiber domain.

Repair cost: Specify a three-cycle or a fiber-integration map and compute it.

Formal status: Written assessment; full claim formalization pending.

## quark_leading_ratio

Source: PDF p. 128, extracted lines 42–49.

The displayed normalization ratio equals one over pi.

Premises: Supplied numerator 4 pi^2 and denominator 4 pi^3.

Verdict: **conditional_arithmetic**. The division is correct for the supplied values; the integral supplying them is untyped.

Repair cost: Repair the integral and derive the physical coupling.

Formal status: Written assessment; full claim formalization pending.

## quark_orientation_factor

Source: PDF p. 128, extracted lines 50–52.

Two orientations double the coupling to two over pi.

Premises: Unspecified contraction sum.

Verdict: **factor_unproved**. Orientation counting alone does not give coherent addition with equal signs.

Repair cost: Calculate the signed contraction or interaction matrix.

Formal status: Written assessment; full claim formalization pending.

## quark_resolved_shift

Source: PDF p. 129, extracted lines 3–7.

Resolved generations receive a correction proportional to 5/2-n.

Premises: Unshown complement spectral weights.

Verdict: **uncomputed_interpolation**. The midpoint dependence is asserted rather than obtained from spectra.

Repair cost: Compute each sector with a common normalization and derive any interpolation.

Formal status: Written assessment; full claim formalization pending.

## quark_shift_coefficient

Source: PDF p. 129, extracted lines 8–9.

Multiplying C5 by one over pi gives zeta(3)/(12 pi).

Premises: Unproved identification of the two factors.

Verdict: **conditional_arithmetic**. The product is correct but its role in a chirality correction is not derived.

Repair cost: Establish the operator-level product law.

Formal status: Written assessment; full claim formalization pending.

## quark_schur_splitting

Source: PDF p. 129, extracted lines 10–12.

Schur's lemma guarantees different coupling strengths for different index types.

Premises: Claimed U1 irreducible sectors.

Verdict: **false_schur_inference**. An identity intertwiner has equal scalar values on every irreducible summand; Schur does not force inequality.

Repair cost: Compute the coupling scalars rather than infer inequality from Schur.

Formal status: Written assessment; full claim formalization pending.

## quark_degree_forces_doublet

Source: PDF p. 129, extracted lines 13–21.

Form degree forces a quark doublet, no lepton split, and the midpoint correction.

Premises: Theorem 29 and parity argument.

Verdict: **unsupported_representation_chain**. Index counts neither prove distinct U1 weights nor count physical masses; the midpoint is an extra rule.

Repair cost: Derive invariant sectors, eigenvalues and observable identification.

Formal status: Written assessment; full claim formalization pending.

## quark_first_unresolved

Source: PDF p. 129, extracted lines 22–24.

Winding leaves the first-generation sectors unresolved.

Premises: Unknot generation identification.

Verdict: **unproved_exception**. No resolution criterion distinguishes the unknot from the other cases.

Repair cost: State and test a single spectral criterion for all generations.

Formal status: Written assessment; full claim formalization pending.

## quark_first_coupling

Source: PDF p. 129, extracted lines 25–29.

The first coupling is 2/(3 sqrt(3)) from component ratio and reciprocal radius.

Premises: Equation 116 and stated reciprocal radius.

Verdict: **normalization_unproved**. The formula multiplies the component ratio by the radius. A count and a radius do not derive a dynamical coupling; the displayed denominator is retained faithfully.

Repair cost: Derive the stated radius dependence from the coupling operator.

Formal status: Written assessment; full claim formalization pending.

## quark_first_weight

Source: PDF p. 129, extracted lines 30–34.

An unresolved state is a linear combination weighted by component counts.

Premises: Chosen state ensemble.

Verdict: **statistical_assumption**. Dimensions alone do not determine a state or its amplitudes.

Repair cost: Specify the measure or state-preparation rule.

Formal status: Written assessment; full claim formalization pending.

## quark_component_dimensions

Source: PDF p. 129, extracted lines 35–39.

The horizontal and mixed two-form fibers have dimensions six and four.

Premises: A rank-four horizontal distribution and one fiber direction.

Verdict: **correct_pointwise_count**. The count is for fibers, not the infinite-dimensional spaces of smooth forms or fixed spectral sectors.

Repair cost: Use correct fiber notation and derive any spectral multiplicities separately.

Formal status: Written assessment; full claim formalization pending.

## quark_component_ratio

Source: PDF p. 129, extracted lines 40–43.

The ratio 4/6 forces a first-generation prefactor 2/3.

Premises: Identification of ratio with a component fraction.

Verdict: **wrong_fraction_inference**. The ratio is 2/3, but the fraction of the total ten components is 4/10; neither forces a physical prefactor.

Repair cost: Define the intended normalization and derive it from the state or action.

Formal status: GaugeFiveSphereObstructions.component_ratio_not_normalized_fraction; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_knot_labels

Source: PDF p. 129, extracted lines 44–48.

The first three quark generations are labeled by unknot, Hopf link and trefoil in S5.

Premises: Distinguished inclusion and generation assignment.

Verdict: **supplied_labeling**. The ambient S5 geometry alone does not preserve ordinary three-dimensional knot-complement invariants.

Repair cost: Retain the marked S3 defect data and prove its physical relevance.

Formal status: Written assessment; full claim formalization pending.

## quark_determinant_factor

Source: PDF p. 130, extracted lines 3–4.

The effective determinant is bare det B5 times tau(K)^sigma5.

Premises: Boundary/defect factorization.

Verdict: **factorization_unproved**. No spectral gluing identity establishes this power for the supplied operators.

Repair cost: Specify domain, coefficient system and a determinant comparison theorem.

Formal status: Written assessment; full claim formalization pending.

## quark_two_corrections

Source: PDF p. 130, extracted lines 5–7.

Exactly two subleading corrections are unavoidable.

Premises: Chosen shell and knot contributions.

Verdict: **exhaustiveness_unproved**. The action and perturbative expansion are not specified sufficiently to exclude other terms.

Repair cost: Construct a controlled expansion with a remainder and admissible counterterms.

Formal status: Written assessment; full claim formalization pending.

## quark_beta

Source: PDF p. 130, extracted lines 8–9.

The next shell coefficient is zeta(5)/(8 pi^4).

Premises: Unshown winding determinant expansion.

Verdict: **coefficient_uncomputed**. The displayed shell polynomial does not calculate this n-dependent term.

Repair cost: Derive the coefficient from a well-defined sector determinant.

Formal status: Written assessment; full claim formalization pending.

## quark_sigma

Source: PDF p. 130, extracted lines 10–11.

The torsion exponent is zeta(3)/(16 pi^2).

Premises: Degree-mismatch normalization.

Verdict: **coefficient_unproved**. No torsion theorem identifies this real exponent from form degree alone.

Repair cost: Compute the matching and Gaussian determinant exponents.

Formal status: Written assessment; full claim formalization pending.

## quark_additive_correction

Source: PDF p. 130, extracted lines 12–13.

The exponent correction is beta n(n+1)/2 plus sigma log tau.

Premises: Determinant-to-mass identification.

Verdict: **physical_exponent_unproved**. Even determinant factorization does not establish the same mass exponent; the Gaussian has exponent minus one half.

Repair cost: Derive the observable and track all logarithmic factors and signs.

Formal status: Written assessment; full claim formalization pending.

## quark_torsion_table

Source: PDF p. 130, extracted lines 14–20.

The natural torsion values are 1,4,3 and are forced rather than fitted.

Premises: Unspecified representations and torsion bases.

Verdict: **invariant_not_defined**. A Reidemeister torsion number requires coefficient and basis data; the Hopf calculation below fails.

Repair cost: Define each invariant uniformly and calculate it.

Formal status: Written assessment; full claim formalization pending.

## quark_unknot_topology

Source: PDF p. 130, extracted lines 21–23.

The unknot exterior has trivial topology and therefore torsion one.

Premises: Solid-torus exterior S1 times D2.

Verdict: **false_topology_reason**. A solid torus has fundamental group Z; a numerical torsion value depends on representation and normalization.

Repair cost: Replace the topology claim and calculate the twisted complex.

Formal status: Written assessment; full claim formalization pending.

## quark_trefoil_torsion

Source: PDF p. 130, extracted lines 23–26.

Abelian Reidemeister torsion equals absolute Alexander polynomial at minus one, hence three.

Premises: Chosen abelian representation.

Verdict: **normalization_missing**. The Alexander value is three, but torsion can include a t-1 factor and basis conventions.

Repair cost: State the precise torsion/Alexander identity and coefficient system.

Formal status: Written assessment; full claim formalization pending.

## quark_hopf_single_variable

Source: PDF p. 130, extracted lines 27–29.

The single-variable Hopf Alexander polynomial vanishes at one, invalidating evaluation at minus one.

Premises: Single-variable polynomial convention.

Verdict: **irrelevant_zero**. A zero at one does not prevent evaluation at minus one; link and knot torsion formulas require separate conventions.

Repair cost: Give the appropriate multivariable or twisted definition.

Formal status: Written assessment; full claim formalization pending.

## quark_hopf_multivariable

Source: PDF p. 130, extracted lines 30–32.

The Hopf two-variable Alexander polynomial is (st-1)/((s-1)(t-1)).

Premises: Displayed rational function.

Verdict: **wrong_invariant**. The standard two-coloured Hopf Alexander polynomial is one up to units, not this rational expression.

Repair cost: Replace the formula and identify the intended torsion normalization.

Formal status: Written assessment; full claim formalization pending.

## quark_hopf_zero

Source: PDF p. 130, extracted lines 33–35.

The evaluation zero over four is indeterminate.

Premises: s=t=-1.

Verdict: **false_arithmetic**. The denominator is nonzero, so the value is exactly zero and needs no regularization.

Repair cost: Remove the false indeterminacy and redo the invariant calculation.

Formal status: GaugeFiveSphereObstructions.printed_hopf_rational_is_zero; full specialization limited as documented in five_sphere_lean_receipt.json.

## quark_hopf_group

Source: PDF p. 130, extracted lines 35–38.

The Hopf exterior has commuting meridians and fundamental group Z squared.

Premises: Standard Hopf-link exterior.

Verdict: **standard_topology_import**. The group presentation is appropriate, but does not supply the asserted torsion four.

Repair cost: Use its based cellular complex with a specified representation.

Formal status: Written assessment; full claim formalization pending.

## quark_hopf_representation

Source: PDF p. 131, extracted lines 3–4.

An abelian SU2 representation with meridian minus one has Hopf torsion four.

Premises: Choice of SU2 coefficient representation.

Verdict: **false_for_standard_complex**. The one-dimensional character complex has absolute based torsion one; standard SU2 gives two copies, while adjoint coefficients are trivial and not acyclic.

Repair cost: Specify the representation and recompute the based twisted torsion.

Formal status: GaugeFiveSphereObstructions.hopf_complex_exact; hopf_based_torsion_ratio; specialization limits are in five_sphere_lean_receipt.json.

## quark_hopf_component_product

Source: PDF p. 131, extracted lines 5–8.

Each component contributes two and multiplying gives a topological invariant four.

Premises: Unproved component product rule.

Verdict: **unsupported_product**. Link torsion is computed from the full complex, not independently multiplied per component.

Repair cost: Supply a valid gluing theorem or abandon the asserted invariant.

Formal status: Written assessment; full claim formalization pending.

## quark_mass_formula

Source: PDF p. 131, extracted lines 9–16.

The unique S5 action yields the boxed six quark masses.

Premises: Equations 104-120 and physical mass identification.

Verdict: **derivation_fails**. The action vanishes, the operator convention fails, and several coefficients are unproved or contradictory.

Repair cost: Replace the action, derive the sectors and repeat the observable calculation.

Formal status: Written assessment; full claim formalization pending.

## quark_sole_empirical_input

Source: PDF p. 131, extracted lines 17–18.

All coefficients are geometrically fixed and the VEV is the sole empirical input.

Premises: Claimed uniqueness of all normalizations.

Verdict: **unsupported_uniqueness**. The derivation uses unproved choices of state, defect invariant and normalization.

Repair cost: Expose each supplied choice and prove or measure it independently.

Formal status: Written assessment; full claim formalization pending.

## quark_sector_gaussian

Source: PDF p. 131, extracted lines 19–21.

Winding gives independent Gaussian sectors with det B5,n to minus one half.

Premises: Nondegenerate positive quadratic operator.

Verdict: **invalid_gaussian**. The displayed global real action is zero and star d is skew; neither supplies this Gaussian.

Repair cost: Construct a valid gauge-fixed quadratic problem and its measure.

Formal status: Written assessment; full claim formalization pending.

## quark_su2_multiplicity

Source: PDF p. 131, extracted lines 21–22.

The factor n+1 is the SU2 Peter-Weyl multiplicity for S5.

Premises: Unspecified SU2 restriction of S5 modes.

Verdict: **representation_bridge_missing**. S5 is SU3/SU2; the relevant mode decomposition is not the S3 regular representation.

Repair cost: Calculate the actual representation restriction and multiplicities.

Formal status: Written assessment; full claim formalization pending.

## quark_scale_repeated

Source: PDF p. 131, extracted lines 22–25.

The determinant and VEV fix Lambda5=(2pi/sqrt(3))v kappa5 cubed.

Premises: Earlier scale prescription.

Verdict: **normalization_unproved**. The missing zeta term and unexplained cubic power persist.

Repair cost: Recalculate the scale after fixing the spectral and physical model.

Formal status: Written assessment; full claim formalization pending.

## quark_helicity_repeated

Source: PDF p. 131, extracted lines 25–29.

Contact volume and Clifford radius determine the coefficient a5.

Premises: Identification of contact volume with two-form helicity.

Verdict: **false_integral_bridge**. Integral eta(d eta)^2 is not integral C dC, which vanishes for global real C.

Repair cost: Supply a different action and an actual helicity computation.

Formal status: GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes; specialization limits are in five_sphere_lean_receipt.json.

## quark_parity_isospin

Source: PDF p. 131, extracted lines 29–32.

Fiber-reversal behavior of two index types produces quark isospin.

Premises: Parity-to-isospin and operator identification.

Verdict: **physical_bridge_missing**. A pointwise decomposition does not yield particle isospin or a pair of distinct eigenvalues.

Repair cost: Define the symmetry representation and match its observables.

Formal status: Written assessment; full claim formalization pending.

## quark_lens_casimir

Source: PDF p. 131, extracted lines 32–33.

C5=zeta(3)/12 is calculated from a lens zeta evaluation.

Premises: Winding-sector equals lens-quotient premise.

Verdict: **uncomputed_sector**. The required twisted spectral series and its derivative are absent.

Repair cost: Prove the sector correspondence and perform the spectral calculation.

Formal status: Written assessment; full claim formalization pending.

## quark_duality_quarter

Source: PDF p. 131, extracted lines 34–36.

Poincare-duality degree mismatch fixes sigma5=sigma3/4.

Premises: One-cycle versus two-form comparison.

Verdict: **factor_unproved**. Duality changes degree but does not supply this universal scalar factor.

Repair cost: State the pairing, boundary complex and determinant identity.

Formal status: Written assessment; full claim formalization pending.

## quark_first_fraction_repeated

Source: PDF p. 131, extracted lines 36–37.

Two thirds is the component fraction of the U3-invariant two-form.

Premises: Invariant form and component normalization.

Verdict: **false_fraction_argument**. The previously counted mixed fraction is four tenths, and invariance does not force the claimed mixed amplitude.

Repair cost: Compute invariant forms and the chosen normalized state.

Formal status: GaugeFiveSphereObstructions.component_ratio_not_normalized_fraction; specialization limits are in five_sphere_lean_receipt.json.

## quark_table_evaluation

Source: PDF p. 131, extracted lines 38–42.

Evaluating the boxed formula with torsions 1,4,3 gives the listed table.

Premises: All printed constants and VEV.

Verdict: **independent_replay_pending**. The predictions are source strings until independently evaluated; the boxed row also overflows its rendered boundary.

Repair cost: Replay exact formulas with bounded errors and preserve all input conventions.

Formal status: Written assessment; full claim formalization pending.

## quark_up_comparison

Source: PDF p. 131, extracted lines 43–43.

The up prediction agrees with 2.16 plus or minus 0.07 MeV.

Premises: Supplied PDG value and mass matching.

Verdict: **conditional_interval_agreement**. The printed number is in that interval, but formula replay and the physical matching are still open.

Repair cost: Verify the prediction and state the MS scale and 90-percent interval convention.

Formal status: Written assessment; full claim formalization pending.

## quark_down_comparison

Source: PDF p. 131, extracted lines 44–44.

The down prediction agrees with the cited 4.67 plus or minus 0.09 MeV.

Premises: Claimed PDG 2024 citation.

Verdict: **cited_values_mismatch**. The cited edition gives 4.70 plus or minus 0.07; the displayed prediction remains inside that interval.

Repair cost: Correct the source values and identify the physical mass scheme.

Formal status: Written assessment; full claim formalization pending.

## quark_strange_comparison

Source: PDF p. 131, extracted lines 45–45.

The strange prediction agrees with 93.4 plus or minus 0.8 MeV.

Premises: Claimed PDG 2024 citation.

Verdict: **cited_central_value_mismatch**. The cited edition gives 93.5 plus or minus 0.8; the displayed prediction remains inside that interval.

Repair cost: Correct the central value and verify the prediction.

Formal status: Written assessment; full claim formalization pending.

## quark_charm_comparison

Source: PDF p. 131, extracted lines 46–46.

The charm prediction agrees with 1270 plus or minus 20 MeV.

Premises: Claimed PDG 2024 citation.

Verdict: **cited_values_mismatch**. The cited edition gives 1273.0 plus or minus 4.6 MeV; the displayed prediction remains inside that interval.

Repair cost: Use the cited values and the MS mass at its own scale.

Formal status: Written assessment; full claim formalization pending.

## quark_bottom_comparison

Source: PDF p. 131, extracted lines 47–47.

The bottom prediction is within the cited experimental interval.

Premises: Printed 4172.22 MeV and PDG 2024.

Verdict: **outside_cited_interval**. The cited edition gives 4183 plus or minus 7 MeV, not 4180 plus or minus 30; the prediction is below the interval even with its printed rounding.

Repair cost: Correct the comparison and derive a matched physical prediction.

Formal status: GaugeFiveSphereObstructions.printed_bottom_below_reported_interval; specialization limits are in five_sphere_lean_receipt.json.

## quark_top_comparison

Source: PDF p. 131, extracted lines 48–48.

The top prediction agrees with the cited 172760 plus or minus 300 MeV.

Premises: Claimed PDG 2024 citation.

Verdict: **cited_values_mismatch**. The direct-measurement summary gives 172570 plus or minus 290 MeV; the rounded-boundary comparison needs the underlying precision and observable matching.

Repair cost: Report the correct scheme, precision and input data; do not claim a common confidence convention.

Formal status: Written assessment; full claim formalization pending.

## quark_helicity_interpretation

Source: PDF p. 132, extracted lines 3–10.

a5 n is the helicity flux per added Hopf winding, obtained by the S3 method.

Premises: Transferred S3 argument.

Verdict: **dimension_transfer_fails**. The even-degree action has a different parity and cannot inherit the nonzero S3 helicity calculation.

Repair cost: Derive the five-dimensional action independently.

Formal status: Written assessment; full claim formalization pending.

## quark_horizontal_framing

Source: PDF p. 132, extracted lines 11–15.

The horizontal distribution gives a canonical transverse push-off framing.

Premises: Rank-four horizontal distribution.

Verdict: **choice_not_fixed**. A distribution alone does not select one nowhere-zero normal push-off along every knot.

Repair cost: Choose a framing or prove a canonical selection with its invariance.

Formal status: Written assessment; full claim formalization pending.

## quark_clifford_dimension

Source: PDF p. 132, extracted lines 16–16.

The locus of three fixed coordinate moduli is a two-torus in S5.

Premises: Three independent complex phases.

Verdict: **wrong_dimension**. The displayed locus is a three-torus; its Hopf quotient is a two-torus in CP2.

Repair cost: Distinguish the total-space torus from its quotient and redefine the orbit problem.

Formal status: Written assessment; full claim formalization pending.

## quark_two_form_orbits

Source: PDF p. 132, extracted lines 17–18.

Minimal-level rigidity forces Beltrami two-form orbits onto that torus with slope n/2.

Premises: Unspecified flow associated to a two-form.

Verdict: **flow_not_defined**. A two-form on a five-manifold does not canonically define the vector field or two-coordinate slope used here.

Repair cost: Specify a vector-field construction and prove the required rigidity.

Formal status: Written assessment; full claim formalization pending.

## quark_self_linking

Source: PDF p. 132, extracted lines 18–21.

Horizontal push-off gives self-linking 2n and maximal value six.

Premises: Chosen S3 framing and maximal trefoil.

Verdict: **framing_unproved**. The push-off and winding calculation are not specified, and the maximum relies on the earlier failed cutoff.

Repair cost: Define the framing and prove both the linking calculation and cutoff.

Formal status: Written assessment; full claim formalization pending.

## quark_subshell_retention

Source: PDF p. 132, extracted lines 22–24.

Proposition 5 canonically carries S3 self-linking into S5.

Premises: Marked S3 sub-shell and its framing.

Verdict: **extra_structure_required**. An ambient inclusion alone does not define a three-dimensional knot invariant intrinsically in S5.

Repair cost: Prove preservation with explicit sub-shell and framing data.

Formal status: Written assessment; full claim formalization pending.

## quark_helicity_nonzero

Source: PDF p. 132, extracted lines 25–31.

Integral Cn wedge dCn is 8 pi cubed times n times six.

Premises: Global ordinary coexact real two-form.

Verdict: **false_nonzero_helicity**. The integral is zero by the even-degree Leibniz identity and Stokes.

Repair cost: Change the field or action and calculate the new invariant.

Formal status: GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes; specialization limits are in five_sphere_lean_receipt.json.

## quark_contact_identification

Source: PDF p. 132, extracted lines 32–35.

The nonzero helicity factor equals the contact volume.

Premises: Identification of two different differential forms.

Verdict: **false_substitution**. A contact five-form eta(d eta)^2 is not C wedge dC for a global ordinary two-form.

Repair cost: Exhibit a valid relation instead of substituting the volume.

Formal status: Written assessment; full claim formalization pending.

## quark_clifford_scale

Source: PDF p. 132, extracted lines 36–42.

Dividing contact volume by radius uniquely gives gamma5=8 pi cubed sqrt(3).

Premises: Radius and chosen normalization rule.

Verdict: **conditional_arithmetic**. The division is correct, but neither orbital confinement nor uniqueness of this scale is proved.

Repair cost: Specify the physical/geometric normalization law.

Formal status: Written assessment; full claim formalization pending.

## quark_action_repeated

Source: PDF p. 132, extracted lines 43–48.

The S5 fluctuations are governed by the repeated C wedge dC action with Hessian star d.

Premises: Equation 104 repeated.

Verdict: **zero_action_repeated**. The repeated formula remains a total derivative on a closed manifold.

Repair cost: Replace the invalid action before spectral quantization.

Formal status: GaugeFiveSphereObstructions.even_action_zero_of_leibniz_stokes; specialization limits are in five_sphere_lean_receipt.json.

## quark_gaussian_repeated

Source: PDF p. 133, extracted lines 3–3.

Gaussian integration yields det B5 to minus one half.

Premises: Nonzero symmetric quadratic Hessian.

Verdict: **gaussian_not_defined**. The supplied action is zero and does not support this determinant Gaussian.

Repair cost: Define a nondegenerate action, contour and gauge treatment.

Formal status: Written assessment; full claim formalization pending.

## quark_spectrum_repeated

Source: PDF p. 133, extracted lines 4–6.

The spectrum and multiplicities give the repeated shell zeta.

Premises: Real star d and positive spectrum.

Verdict: **operator_convention_mismatch**. The values correspond to absolute complex curl rather than the declared real operator.

Repair cost: Choose the spectral object and use its actual signed or absolute multiplicities.

Formal status: Written assessment; full claim formalization pending.

## quark_derivative_repeated

Source: PDF p. 133, extracted lines 7–8.

Differentiation gives the truncated spectral5 value.

Premises: Equation 124.

Verdict: **missing_log_term**. The 4 zeta(s) summand contributes a nonzero logarithmic term.

Repair cost: Restore minus log(2 pi) and all induced scale changes.

Formal status: GaugeFiveSphereObstructions.fiveSphereZeta_derivative_log_term; specialization limits are in five_sphere_lean_receipt.json.

## quark_cyclic_normalization

Source: PDF p. 133, extracted lines 9–16.

Z6 symmetry uniquely forces uniform exponent spectral5/6.

Premises: Global framing and probability/measure prescription.

Verdict: **symmetry_insufficient**. Invariance alone leaves an overall normalization free and does not convert a sum into this exponential split.

Repair cost: Specify the normalization constraint and derive uniqueness.

Formal status: Written assessment; full claim formalization pending.

## quark_coupling_repeated

Source: PDF p. 133, extracted lines 17–19.

The contact normalization fixes the displayed kappa5.

Premises: Contact-to-action normalization bridge.

Verdict: **unproved_coupling**. The missing spectral term and unexplained measure conversion recur.

Repair cost: Derive the coupling from the corrected action and determinant.

Formal status: Written assessment; full claim formalization pending.

## quark_coefficient_product

Source: PDF p. 133, extracted lines 20–30.

a5 is kappa5 times gamma5 times six.

Premises: Equations 123 and 126.

Verdict: **conditional_product**. The stated factors multiply exactly to 6 sqrt(3) exp(spectral5/6).

Repair cost: Use this product consistently or revise and justify its factors.

Formal status: GaugeFiveSphereObstructions.five_helicity_product; specialization limits are in five_sphere_lean_receipt.json.

## quark_coefficient_cancellation

Source: PDF p. 133, extracted lines 31–40.

Cancelling 8 pi cubed changes the product to the printed coefficient near 3.564112.

Premises: Same stated factors.

Verdict: **false_cancellation**. The factor six cannot become 2+zeta(3)/(4 pi^2); actual zeta bounds prove the values differ.

Repair cost: Correct the algebra and recalculate the spectrum.

Formal status: GaugeFiveSphereObstructions.five_helicity_assembly_ne; specialization limits are in five_sphere_lean_receipt.json.

## quark_six_restatement

Source: PDF p. 133, extracted lines 41–55.

Self-linking divided by the radius is six sqrt(3).

Premises: Supplied self-linking and radius.

Verdict: **conditional_arithmetic**. This agrees with the actual product, not the following attempted replacement.

Repair cost: Keep the equality and resolve its conflict with equation 128.

Formal status: Written assessment; full claim formalization pending.

## quark_residual_normalization

Source: PDF p. 133, extracted lines 56–67.

A residual helicity normalization converts the six factor into the zeta expression.

Premises: An additional unnamed normalization.

Verdict: **new_factor_inserted**. No new factor appears in the definition of a5, so the prose does not repair the equality.

Repair cost: Define any extra factor openly and derive its value independently.

Formal status: Written assessment; full claim formalization pending.

## quark_leading_two

Source: PDF p. 134, extracted lines 3–8.

The leading contact contribution is two from N5/(4 pi cubed).

Premises: New denominator 4 pi cubed.

Verdict: **unjustified_new_normalization**. The division is correct but does not follow from the earlier kappa-gamma-six product.

Repair cost: Explain the new scale and revise the defining expression if justified.

Formal status: Written assessment; full claim formalization pending.

## quark_helicity_zeta_addend

Source: PDF p. 134, extracted lines 9–12.

Ray-Singer torsion adds zeta(3)/(4 pi squared) to helicity.

Premises: Cross-shell universal spectral constant.

Verdict: **unproved_additive_law**. A shared constant does not prove this correction to the zero two-form helicity integral.

Repair cost: Calculate the relevant invariant and its coupling.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_radii_table

Source: PDF p. 134, extracted lines 13–25.

The four shells have Clifford coordinate radii 1/sqrt(2),1/sqrt(3),1/2,1/sqrt(5).

Premises: Equal-modulus loci in unit complex spheres.

Verdict: **conditional_radius_count**. Coordinate moduli follow from the unit-norm constraint; these are not a unique orbital transverse scale.

Repair cost: Keep coordinate radii distinct from physical normalization.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_contacts_table

Source: PDF p. 134, extracted lines 26–26.

Contact normalizations across four shells are 4 pi^2,8 pi^3,16 pi^4,32 pi^5.

Premises: Chosen contact/FS conventions.

Verdict: **conditional_volume_formula**. The pattern requires one consistent orientation and symplectic normalization.

Repair cost: Supply the general fiber-integration proof.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_framings_table

Source: PDF p. 134, extracted lines 27–27.

The framings are six,six,fifty-six,sixteen for the four shells.

Premises: Knot, exterior-power and chirality identifications.

Verdict: **unproved_cross_shell_identifications**. These counts come from different constructions; the later S7 and S9 derivations remain unread.

Repair cost: Audit each construction and prove its role in the determinant.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_spectral_table

Source: PDF p. 134, extracted lines 28–28.

Each shell uses the listed spectral object.

Premises: Operator and domain selections.

Verdict: **later_claims_pending**. The S5 choice is already inconsistent and later operators need independent review.

Repair cost: Define and audit each spectral domain.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_phase_table

Source: PDF p. 134, extracted lines 29–29.

The universal phase orders progress as alpha,alpha squared,alpha cubed,alpha fourth.

Premises: Form-degree-to-phase rule.

Verdict: **unproved_rule**. No calculation establishes the displayed perturbative orders.

Repair cost: Derive the interaction expansion and its leading powers.

Formal status: Written assessment; full claim formalization pending.

## quark_shell_results_table

Source: PDF p. 134, extracted lines 30–32.

The resulting lepton/quark coefficients, massless gluons and a9 near sqrt(5) follow.

Premises: Earlier and later shell calculations.

Verdict: **results_not_established**. The S5 assembly is false and the later masslessness/neutrino results are not yet reviewed.

Repair cost: Recompute valid earlier results and audit the later arguments.

Formal status: Written assessment; full claim formalization pending.

## quark_coefficient_universality

Source: PDF p. 134, extracted lines 34–38.

A global maximum framing fixes one a5 for all sectors.

Premises: One chosen maximal orbit controls every sector.

Verdict: **global_to_sector_unproved**. A maximal orbit does not determine the normalization of every sector determinant.

Repair cost: Give a uniform operator family and prove the claimed independence.

Formal status: Written assessment; full claim formalization pending.

## quark_forced_framing

Source: PDF p. 134, extracted lines 39–45.

The framing six is forced by the three-generation cutoff at level four.

Premises: Theorem 45 and hyperbolic transition.

Verdict: **failed_premise**. The earlier knot/curl cutoff argument is not established and its T(2,4) identification is false.

Repair cost: Repair the independent geometric cutoff before using it as normalization.

Formal status: Written assessment; full claim formalization pending.

## quark_forced_radius

Source: PDF p. 134, extracted lines 46–50.

Minimal rigidity makes radius 1/sqrt(3) the unique normalization.

Premises: The claimed Clifford two-torus and confinement theorem.

Verdict: **false_uniqueness**. The displayed torus has three dimensions, and coordinate radii do not force a unique functional scale.

Repair cost: Correct the geometry and specify admissible normalizations.

Formal status: Written assessment; full claim formalization pending.

## quark_forced_level

Source: PDF p. 134, extracted lines 51–55.

Chern-Simons quantization requires level equal to framing six.

Premises: Global frame and CS charge identification.

Verdict: **unproved_equality**. Topological level and a chosen knot self-linking are distinct data.

Repair cost: State the quantization theorem and prove this equality for the actual action.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_statement

Source: PDF p. 134, extracted lines 56–57.

Theorem 56 asserts uniqueness of the S5 helicity coefficient.

Premises: Hypotheses continued on page 135.

Verdict: **statement_continuation**. The continuation has been read and fails as recorded below.

Repair cost: Replace the theorem by an accurately scoped conditional statement.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_logdet

Source: PDF p. 135, extracted lines 3–4.

a5 is the linear-in-winding coefficient of log det B5,n.

Premises: Well-defined winding-sector determinant.

Verdict: **missing_family**. The operator family and logarithmic branch are not constructed, and classical/determinant terms were previously separated.

Repair cost: Define the family and reconcile the coefficient definition.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_intrinsic

Source: PDF p. 135, extracted lines 5–6.

a5 uses only intrinsic spectral and geometric invariants.

Premises: Unspecified admissible functions of invariants.

Verdict: **underdetermined_class**. Many real functions of intrinsic invariants satisfy this description.

Repair cost: Specify the candidate class and a normalization principle.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_consistency

Source: PDF p. 135, extracted lines 7–18.

Consistency with framing and CS quantization fixes the displayed value.

Premises: Unproved level/framing relation.

Verdict: **conclusion_not_derived**. The conditions contain no valid calculation selecting the coefficient, and its stated assembly is false.

Repair cost: Supply explicit constraints and a valid uniqueness proof.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_import

Source: PDF p. 135, extracted lines 19–20.

The S3 uniqueness proof transfers in three steps.

Premises: Theorem 51.

Verdict: **failed_proof_import**. The earlier proof has unresolved geometry and normalization defects; parity additionally changes the action.

Repair cost: Prove the five-dimensional result independently after repairing its premises.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_cutoff

Source: PDF p. 135, extracted lines 21–25.

Theorem 45 makes framing six unique and equal to the CS level.

Premises: Earlier cutoff and level identification.

Verdict: **unproved_dependency**. The cutoff and equality are not established; mass references also participate in the source-reference cycle.

Repair cost: Give an independent geometric proof and clarify inference versus comparison references.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_confinement

Source: PDF p. 135, extracted lines 26–31.

All three orbits lie on the Clifford torus and helicity factors into orbit and transverse integrals.

Premises: Minimal-level rigidity and disintegration of C wedge dC.

Verdict: **factorization_unproved**. No two-form flow or factorization is defined; the global integral is zero.

Repair cost: Define a valid dynamical field and prove the integral formula.

Formal status: Written assessment; full claim formalization pending.

## quark_full_su3_torus

Source: PDF p. 135, extracted lines 32–33.

The Clifford torus is the unique SU3-invariant maximal torus in S5=SU3/SU2.

Premises: Standard transitive SU3 action.

Verdict: **false_full_group_invariance**. A nonempty invariant subset for a transitive action must be the entire sphere, so a proper torus cannot be SU3-invariant.

Repair cost: Use an actual torus subgroup and prove the required selection without full-group invariance.

Formal status: GaugeFiveSphereObstructions.transitive_invariant_nonempty_eq_univ; specialization limits are in five_sphere_lean_receipt.json.

## quark_uniqueness_scale

Source: PDF p. 135, extracted lines 34–38.

Contact volume then uniquely fixes gamma5=8 pi cubed sqrt(3).

Premises: Claimed invariant torus and normalization.

Verdict: **uniqueness_unproved**. The invariant-torus premise is false and volume does not fix a unique rescaling rule.

Repair cost: Supply explicit normalization data and an admissible class.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_distribution

Source: PDF p. 135, extracted lines 39–44.

Z6 symmetry uniquely fixes kappa5 from the determinant.

Premises: Truncated derivative and cyclic distribution.

Verdict: **false_uniqueness_argument**. The derivative omits minus log(2pi), and cyclic symmetry permits many common scalings.

Repair cost: Correct the derivative and state an independent normalization constraint.

Formal status: Written assessment; full claim formalization pending.

## quark_uniqueness_assembly

Source: PDF p. 135, extracted lines 45–46.

Multiplying the three unique factors proves the displayed a5.

Premises: Equations 123,126 and framing six.

Verdict: **false_identity**. Their actual product differs from the claimed final expression.

Repair cost: Correct the formula and withdraw uniqueness until its premises are proved.

Formal status: GaugeFiveSphereObstructions.five_helicity_assembly_ne; specialization limits are in five_sphere_lean_receipt.json.

## quark_neutrino_shell

Source: PDF p. 135, extracted lines 47–50.

Neutrinos arise from the S9 Hopf shell over CP4.

Premises: Particle-to-shell identification.

Verdict: **supplied_model**. The Hopf bundle exists, but the neutrino identification is a physical assumption.

Repair cost: Specify the field and measurable mass map.

Formal status: Written assessment; full claim formalization pending.

## quark_neutrino_winding

Source: PDF p. 135, extracted lines 51–52.

The neutrino generations are exactly winding numbers one,two,three.

Premises: Universal three-generation cutoff.

Verdict: **unproved_transfer**. The earlier cutoff is unresolved and a new shell requires its own spectral selection.

Repair cost: Derive the allowed sectors for the S9 problem.

Formal status: Written assessment; full claim formalization pending.

## quark_neutrino_program

Source: PDF p. 135, extracted lines 53–56.

Torsion, a spectral operator and its determinant force all three S9 structural differences.

Premises: Claims continued after page 135.

Verdict: **continuation_reviewed_with_obstructions**. Pages 136-145 are now assessed in neutrino_massless_claims.json; the norm Hessian, statistics, framing and coefficient arguments do not establish the announced derivation.

Repair cost: Repair the field/action, measure, framing and physical mass maps recorded in neutrino_massless_claims.json.

Formal status: Written assessment; full claim formalization pending.

