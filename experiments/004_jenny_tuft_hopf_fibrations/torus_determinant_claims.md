# Provisional torus and determinant claim ledger

111 provisional assessments on PDF pp. 106–115. All substantive fragments are assigned, but final semantic atomic completeness and full formalization remain open. See torus_determinant_pending_review.md and the pp. 116–125 continuation review.

## torus_proof_program

**Source:** PDF p.106, extracted lines 3–5.

**Claim:** The torus-mode proof reduces to construction and global extension.

**Inputs:** Theorem 47.

**Assessment:** reasonable_proof_obligations. These are necessary tasks; naming them does not discharge either one.

**Repair cost:** Supply a field, its eigen-equation, regularity and orbit calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_003, page_106_line_004, page_106_line_005.

## torus_highest_weight_dimension

**Source:** PDF p.106, extracted lines 6–7.

**Claim:** Fixing highest right weight n gives a one-dimensional field eigenspace.

**Inputs:** Scalar Peter-Weyl data; coexact one-form eigenspace.

**Assessment:** multiplicity_not_established. A right weight in Vn tensor Vn dual retains left multiplicity n+1; one-forms require additional representation data.

**Repair cost:** Decompose the actual coexact one-form representation and specify both weights.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_006, page_106_line_007.

## torus_weight_to_slope

**Source:** PDF p.106, extracted lines 7–9.

**Claim:** The simultaneous weight vector has flow slope n/2 and orbit type T(2,n).

**Inputs:** Highest-weight condition.

**Assessment:** transformation_not_trajectory. A character specifies transformation under translations, not the field's trajectory velocities; no field is exhibited.

**Repair cost:** Construct a real field and compute its angular velocities.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_007, page_106_line_008, page_106_line_009.

## torus_clifford_separation

**Source:** PDF p.106, extracted lines 10–10.

**Claim:** A Clifford torus separates S3 into two solid tori.

**Inputs:** Standard Clifford torus embedding.

**Assessment:** standard_geometric_import. The standard Heegaard decomposition supplies this fact; it does not prove field extension.

**Repair cost:** State the embedding and attach a proof or precise source for the decomposition.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_010.

## torus_extension_criterion

**Source:** PDF p.106, extracted lines 11–13.

**Claim:** Endpoint regularity and global co-closedness suffice for Beltrami extension.

**Inputs:** A weight vector prescribed on one torus.

**Assessment:** missing_interior_equation. These conditions do not by themselves impose the curl eigen-equation in the interior or compatible Cauchy data.

**Repair cost:** Give a boundary or initial-value theorem for the actual curl equation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_011, page_106_line_012, page_106_line_013.

## torus_first_dimensions

**Source:** PDF p.106, extracted lines 13–15.

**Claim:** The first three positive curl eigenspaces have dimensions 3,8,15.

**Inputs:** Round S3 positive curl indexing ell=n.

**Assessment:** conditional_spectral_fact. These values agree with ell(ell+2); the multiplicities do not imply existence or uniqueness for specified torus data.

**Repair cost:** Retain the indexing and prove the restriction-map properties separately.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_013, page_106_line_014, page_106_line_015.

## torus_extension_unique

**Source:** PDF p.106, extracted lines 14–17.

**Claim:** The n=1,2,3 weight vectors extend uniquely, as can be verified by Peter-Weyl.

**Inputs:** Beltrami and coexact equations.

**Assessment:** verification_not_supplied. No explicit field, restriction-map rank, extension formula or endpoint check appears.

**Repair cost:** Perform the claimed representation calculation and prove existence and uniqueness.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_014, page_106_line_015, page_106_line_016, page_106_line_017.

## torus_rigid_slope_statement

**Source:** PDF p.106, extracted lines 18–24.

**Claim:** Every minimal torus-preserving weight-n eigenfield has slope (2,n).

**Inputs:** Theorem 48 hypotheses.

**Assessment:** unproved_and_real_flow_conflict. A real field with constant angular velocities on each standard torus is translation invariant, hence weight zero; the nonzero character interpretation is unresolved.

**Repair cost:** Specify realification and coordinates, resolve the conflict, and prove the classification.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_018, page_106_line_019, page_106_line_020, page_106_line_021, page_106_line_022, page_106_line_023, page_106_line_024.

## torus_rigidity_argument

**Source:** PDF p.106, extracted lines 25–29.

**Claim:** Fixing the right highest weight fixes the slope because no higher weight exists.

**Inputs:** One-dimensionality assertion.

**Assessment:** insufficient_weight_data. The left weight and the relation from representation weights to trajectory slopes are not determined by this argument.

**Repair cost:** Give the actual simultaneous-weight decomposition and orbit map.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_025, page_106_line_026, page_106_line_027, page_106_line_028, page_106_line_029.

## torus_torus_link_orbit

**Source:** PDF p.106, extracted lines 22–24, PDF p.106, extracted lines 28–29.

**Claim:** For even n each periodic orbit is the two-component link T(2,n), with linking n/2.

**Inputs:** Torus-curve classification.

**Assessment:** orbit_configuration_confusion. A single periodic orbit is connected. T(2,n) has two components when n is even; linking refers to a selected pair.

**Repair cost:** Distinguish individual primitive orbits from a two-orbit configuration and specify orientations.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_022, page_106_line_023, page_106_line_024, page_106_line_028, page_106_line_029.

## torus_flat_local_system

**Source:** PDF p.106, extracted lines 30–32.

**Claim:** A meridian holonomy specifies the twisted knot-complement operator.

**Inputs:** Kn=T(2,n); unitary holonomy.

**Assessment:** definition_requires_more_data. For links all component meridians need data; a local system does not specify the differential operator's domain or boundary conditions.

**Repair cost:** State the representation of the complement group, metric, domain and boundary problem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_030, page_106_line_031, page_106_line_032.

## torus_determinant_existence

**Source:** PDF p.106, extracted lines 33–34.

**Claim:** The twisted-to-untwisted zeta determinant ratio is well-defined.

**Inputs:** B and BTheta on the knot complement.

**Assessment:** analytic_hypotheses_missing. The punctured round manifold is incomplete; the compact exterior has boundary. Discrete spectral and zeta hypotheses are not established.

**Repair cost:** Construct self-adjoint realizations, control zero modes and continuation, and choose spectral cuts.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_033, page_106_line_034.

## torus_determinant_phase

**Source:** PDF p.106, extracted lines 35–36.

**Claim:** Equation (52) expresses the signed ratio using squared-operator zeta derivatives and eta differences.

**Inputs:** Ray-Singer and APS imports.

**Assessment:** conventions_incomplete. A signed determinant phase depends on a spectral cut and generally also zeta of B squared at zero; cancellation is not shown.

**Repair cost:** Fix compatible cuts, kernels and domains, then derive the phase including all terms.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_035, page_106_line_036.

## torus_flat_twist_selfadjoint

**Source:** PDF p.106, extracted lines 36–38.

**Claim:** Ellipticity and essential self-adjointness persist under flat twisting.

**Inputs:** Knot complement realization of curl.

**Assessment:** domain_not_automatic. Flat twisting preserves a local principal symbol, not a missing self-adjoint boundary domain or compact resolvent; unrestricted curl also has a gradient kernel.

**Repair cost:** Separate symbol ellipticity on the appropriate complex from the global operator-domain theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_036, page_106_line_037, page_106_line_038.

## torus_minimal_ladder

**Source:** PDF p.106, extracted lines 39–42.

**Claim:** The unknot, Hopf-link and trefoil ladder is forced, integrable, classified and minimal.

**Inputs:** Theorems 46-48.

**Assessment:** unsupported_combined_conclusion. The construction, slope and individual-orbit identification are not established, so the conjunction does not follow.

**Repair cost:** Repair each dependency and identify what the orbit configuration represents.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_106_line_039, page_106_line_040, page_106_line_041, page_106_line_042.

## torus_level_four_foliation

**Source:** PDF p.107, extracted lines 3–4.

**Claim:** At level four the Beltrami eigenspace no longer preserves the Clifford foliation.

**Inputs:** Minimal-level ladder.

**Assessment:** universal_exclusion_unproved. No classification or obstruction calculation excludes the relevant fields at level four.

**Repair cost:** State whether the claim is about every field or a chosen family and prove it.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_003, page_107_line_004.

## torus_figure_eight_geometry

**Source:** PDF p.107, extracted lines 4–7, PDF p.107, extracted lines 14–16.

**Claim:** The figure-eight is the unique minimal-crossing amphichiral hyperbolic knot and has volume 2.0298... with a minimal-volume property.

**Inputs:** External knot and volume classifications [189,190].

**Assessment:** external_comparison_pending. The precise comparison class and corrected primary theorem have not been independently checked here; even a valid knot-table fact gives no curl realization.

**Repair cost:** Verify the classification and volume theorem with its class and distinguish them from spectral admissibility.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_004, page_107_line_005, page_107_line_006, page_107_line_007, page_107_line_014, page_107_line_015, page_107_line_016.

## torus_level_four_extension

**Source:** PDF p.107, extracted lines 8–13.

**Claim:** T(2,4) cannot extend to a smooth minimal-level coexact curl eigenfield.

**Inputs:** Earlier claimed n=1,2,3 realizations; later mass theorems.

**Assessment:** nonexistence_asserted. The proof repeats failure of extension without displaying the compatibility equations or a contradiction.

**Repair cost:** Give an explicit nonexistence theorem for the specified real eigenfield class.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_008, page_107_line_009, page_107_line_010, page_107_line_011, page_107_line_012, page_107_line_013.

## torus_crossing_to_level

**Source:** PDF p.107, extracted lines 13–16.

**Claim:** The low-crossing knot table selects the figure-eight as the admissible level-four orbit.

**Inputs:** Prime knots through four crossings.

**Assessment:** missing_spectral_bridge. No relation from eigenlevel to crossing number or orbit realization has been proved.

**Repair cost:** Prove a spectral knot bound and realization theorem before using the table.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_013, page_107_line_014, page_107_line_015, page_107_line_016.

## torus_generation_physics

**Source:** PDF p.107, extracted lines 17–22.

**Claim:** The topological transition gives exactly three fermion generations and identifies a graviton sector.

**Inputs:** Corollary 17; claimed transition.

**Assessment:** physical_identification_supplied. Knot-complement type does not determine spin, species, decay width or exclusion of additional fermions.

**Repair cost:** Supply field-to-observable and spin/statistics maps plus the actual dynamical exclusion.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_017, page_107_line_018, page_107_line_019, page_107_line_020, page_107_line_021, page_107_line_022.

## torus_integrable_definition

**Source:** PDF p.107, extracted lines 23–27.

**Claim:** An integrable eigenfield is a torus weight eigenvector preserving the Clifford foliation with linear flow on each torus.

**Inputs:** Definition 12.

**Assessment:** definition_with_compatibility_obligation. As a proposed class this is definable, but real constant-velocity torus-preserving fields are weight zero under translation; nonzero examples are not supplied.

**Repair cost:** Specify real versus complex fields and show the desired class is nonempty.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_023, page_107_line_024, page_107_line_025, page_107_line_026, page_107_line_027.

## torus_linear_flow_closure

**Source:** PDF p.107, extracted lines 28–29.

**Claim:** Linear torus flow closes exactly for rational slope and yields torus knots or links.

**Inputs:** Nonzero constant angular velocities.

**Assessment:** conditional_closure_fact. The rational-slope fact holds with zero-velocity cases treated; a single primitive closed orbit is one knot, not a disconnected link.

**Repair cost:** State nonzero velocity and primitive winding conventions; distinguish collections of orbits.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_028, page_107_line_029.

## torus_fourier_completeness

**Source:** PDF p.107, extracted lines 30–38.

**Claim:** Every coexact one-form decomposes into the positive fiber weights n>=1 in (53).

**Inputs:** Hopf circle action.

**Assessment:** missing_zero_and_negative_modes. The invariant Hopf contact form is a nonzero coexact weight-zero form; real fields require conjugate opposite weights.

**Repair cost:** Use all integer weights or explicitly restrict and justify a positive complex sector.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_030, page_107_line_031, page_107_line_032, page_107_line_033, page_107_line_034, page_107_line_035, page_107_line_036, page_107_line_037, page_107_line_038.

## torus_fiber_coordinate

**Source:** PDF p.107, extracted lines 32–38.

**Claim:** Each mode is globally an(x) exp(in theta).

**Inputs:** Nontrivial Hopf bundle.

**Assessment:** local_not_global_trivialization. A global fiber angle with a globally ordinary base coefficient would trivialize the bundle; weight coefficients have transition laws.

**Repair cost:** Use local trivializations and associated bundles, or invariant character projections.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_032, page_107_line_033, page_107_line_034, page_107_line_035, page_107_line_036, page_107_line_037, page_107_line_038.

## torus_quadratic_orthogonality

**Source:** PDF p.107, extracted lines 38–40.

**Claim:** Different Fourier sectors decouple in any quadratic functional.

**Inputs:** Orthogonal exponentials.

**Assessment:** false_without_invariance. A quadratic can couple distinct weights; orthogonality alone does not make its defining operator commute with the circle action.

**Repair cost:** Require an invariant pairing and commuting operator; exhibit the appropriate real or Hermitian form.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_038, page_107_line_039, page_107_line_040.

## torus_action_diagonalization

**Source:** PDF p.107, extracted lines 41–47, PDF p.108, extracted lines 3–5.

**Claim:** The action and B diagonalize sectorwise as a purely geometric symmetry decomposition.

**Inputs:** Quadratic action; Hopf symmetry.

**Assessment:** conditional_operator_statement. The geometric curl can commute with the isometric circle action, but the omitted weights and pairing hypotheses must be repaired.

**Repair cost:** Prove commutation on an invariant domain and include the complete spectrum.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_107_line_041, page_107_line_042, page_107_line_043, page_107_line_044, page_107_line_045, page_107_line_046, page_107_line_047, page_108_line_003, page_108_line_004, page_108_line_005.

## torus_formal_gaussian

**Source:** PDF p.108, extracted lines 6–16.

**Claim:** The functional integral over all coexact real forms is a Gaussian partition function.

**Inputs:** Printed homogeneous curl action.

**Assessment:** formal_divergent_integral. Signed curl has negative directions, along which exp(-S) grows; no infinite-dimensional measure is constructed.

**Repair cost:** Choose a positive operator or justified contour and define the measure or oscillatory prescription.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_006, page_108_line_007, page_108_line_008, page_108_line_009, page_108_line_010, page_108_line_011, page_108_line_012, page_108_line_013, page_108_line_014, page_108_line_015, page_108_line_016.

## torus_inverse_square_root

**Source:** PDF p.108, extracted lines 17–20, PDF p.108, extracted lines 42–46, PDF p.114, extracted lines 17–18.

**Claim:** The Gaussian gives the inverse square root of det B.

**Inputs:** Positive finite Gaussian identity extrapolated to signed infinite spectrum.

**Assessment:** conditional_only. The inverse square root is the real positive Gaussian rule, but positivity, measure and regularization remain unproved for this B.

**Repair cost:** Specify field reality, contour, scale, determinant and measure before using the formula.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_017, page_108_line_018, page_108_line_019, page_108_line_020, page_108_line_042, page_108_line_043, page_108_line_044, page_108_line_045, page_108_line_046, page_114_line_017, page_114_line_018.

## torus_zero_modes

**Source:** PDF p.108, extracted lines 21–22.

**Claim:** Coexact restriction removes the zero modes on S3 and det-prime multiplies nonzero eigenvalues.

**Inputs:** Round closed S3; Hodge theory.

**Assessment:** conditional_kernel_fact. For the stated closed sphere coexact curl has no kernel, but punctured or bounded complements require a fresh domain analysis.

**Repair cost:** Separate the round-sphere kernel proof from every changed domain.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_021, page_108_line_022.

## torus_regularization_only

**Source:** PDF p.108, extracted lines 22–23.

**Claim:** The only subtlety in the Gaussian is canonical zeta regularization.

**Inputs:** Formal eigenvalue product.

**Assessment:** missing_analytic_choices. Regularization does not fix negative directions, measure existence, zero modes, dimensionful scale or spectral cut.

**Repair cost:** List and discharge each analytic choice instead of claiming uniqueness.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_022, page_108_line_023.

## torus_sector_product

**Source:** PDF p.108, extracted lines 24–31.

**Claim:** The functional measure factorizes and Z is the product of sector determinants.

**Inputs:** Diagonal quadratic form.

**Assessment:** infinite_product_not_established. Measure factorization and convergence of an infinite sector product are additional statements; zeta products need not obey naive rearrangement.

**Repair cost:** Define the measure and regularized product and prove compatibility with the chosen decomposition.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_024, page_108_line_025, page_108_line_026, page_108_line_027, page_108_line_028, page_108_line_029, page_108_line_030, page_108_line_031.

## torus_orbit_domain_change

**Source:** PDF p.108, extracted lines 32–35.

**Claim:** A whole winding sector equals coexact forms with T(2,n) orbit structure at its minimal level.

**Inputs:** The claimed forced generation label.

**Assessment:** different_nonlinear_restriction. The fixed weight, one eigenlevel and orbit-type constraint are different sets; the orbit-type condition is not generally a linear subspace.

**Repair cost:** Define each domain and prove the proposed equalities, or retain their differences.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_032, page_108_line_033, page_108_line_034, page_108_line_035.

## torus_curl_evolution

**Source:** PDF p.108, extracted lines 36–40.

**Claim:** exp(-t kappa Bn) is a propagation operator with an integral kernel.

**Inputs:** First-order Beltrami flow.

**Assessment:** semigroup_domain_missing. On a signed spectrum unbounded below a positive-time exponential need not be bounded; it is not automatically unitary evolution either.

**Repair cost:** Specify a positive branch, contour or imaginary-time convention and prove the kernel exists.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_036, page_108_line_037, page_108_line_038, page_108_line_039, page_108_line_040.

## torus_even_heat

**Source:** PDF p.108, extracted lines 40–41.

**Claim:** The even part of exp(-t kappa Bn) is governed by exp(-t kappa squared Delta).

**Inputs:** Bn squared equals the coexact Laplacian.

**Assessment:** false_exponential_identity. At an eigenvalue a the even exponential is cosh(ta), not exp(-t a squared); for t>0 and a nonzero they differ.

**Repair cost:** Use the correct wave/even evolution or define the heat semigroup separately.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.even_evolution_ne_heat: Exact analytic or character witness; geometric specialization remains written.

**Source identities:** page_108_line_040, page_108_line_041.

## torus_sector_multiplicity

**Source:** PDF p.108, extracted lines 47–49.

**Claim:** The fixed-winding determinant carries a multiplicity dn=n+1 from SU(2).

**Inputs:** Equation (51).

**Assessment:** representation_to_sector_gap. A fixed weight ranges over many irreducibles; a single irreducible dimension is not the entire sector multiplicity.

**Repair cost:** Compute character multiplicities at every eigenlevel and prove their use in the determinant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_047, page_108_line_048, page_108_line_049.

## torus_linear_helicity_phase

**Source:** PDF p.108, extracted lines 50–51.

**Claim:** n windings yield a linear helicity/Chern-Simons phase.

**Inputs:** Topological winding interpretation.

**Assessment:** normalization_and_phase_unproved. Helicity depends quadratically on field amplitude; winding alone fixes neither normalization nor whether a contribution is real or a phase.

**Repair cost:** Specify normalized fields, action conventions and a computed winding dependence.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_050, page_108_line_051.

## torus_casimir_growth

**Source:** PDF p.108, extracted lines 52–52, PDF p.109, extracted lines 3–7.

**Claim:** The winding-n sector has Casimir n(n+2), which supplies its determinant's quadratic growth.

**Inputs:** Identification of winding with irreducible level n.

**Assessment:** sector_representation_conflation. n(n+2) is a Casimir value in a normalization for one irrep; a fixed weight contains multiple levels and determinant asymptotics do not follow from one eigenvalue.

**Repair cost:** State generator normalization and sum the actual sector spectrum with controlled asymptotics.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_108_line_052, page_109_line_003, page_109_line_004, page_109_line_005, page_109_line_006, page_109_line_007.

## torus_determinant_asymptotic

**Source:** PDF p.109, extracted lines 8–10, PDF p.109, extracted lines 18–22.

**Claim:** log det Bn equals an at-most-linear L(n) minus zeta(3)n squared plus bounded remainder.

**Inputs:** Fixed-weight coexact curl and regularized determinant.

**Assessment:** not_established_by_printed_proof. The proof changes to a cyclic quotient and then an incorrect level filter; these are different spectra.

**Repair cost:** Specify one operator throughout and derive its continuation and asymptotics with a bounded remainder.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_109_line_008, page_109_line_009, page_109_line_010, page_109_line_018, page_109_line_019, page_109_line_020, page_109_line_021, page_109_line_022.

## torus_complete_proof_claim

**Source:** PDF p.109, extracted lines 11–17.

**Claim:** The following lens-space argument proves the exact coefficient in full.

**Inputs:** Nash-O'Connor determinants; fixed-winding/lens identification.

**Assessment:** proof_claim_exceeds_evidence. The identification fails and the cited corrected journal formula has not been verified; a quoted coefficient cannot repair either issue.

**Repair cost:** Repair the operator identification and audit the exact primary formula and erratum.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_109_line_011, page_109_line_012, page_109_line_013, page_109_line_014, page_109_line_015, page_109_line_016, page_109_line_017.

## torus_lens_strategy

**Source:** PDF p.109, extracted lines 23–28.

**Claim:** A winding-n sector naturally identifies with L(n,1), allowing scalar determinants and torsion to fix its coefficient.

**Inputs:** Cyclic quotient and Cheeger-Mueller theorem.

**Assessment:** wrong_sector_and_insufficient_ratio. The quotient retains every weight divisible by n; a torsion ratio alone cannot determine individual determinant coefficients.

**Repair cost:** Use the correct character projector and compute the relevant determinant rather than infer it from a ratio.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_109_line_023, page_109_line_024, page_109_line_025, page_109_line_026, page_109_line_027, page_109_line_028.

## torus_character_equivalence

**Source:** PDF p.109, extracted lines 29–34.

**Claim:** Weight-n character sections are equivalently the forms on the cyclic quotient, with equal determinants.

**Inputs:** Zn acts diagonally on S3.

**Assessment:** fixed_weight_not_invariants. The restriction of character n to Zn is trivial, as are all weights divisible by n, including zero; one weight is a proper part of that invariant sum.

**Repair cost:** Separate the associated character bundle from the full quotient spectrum.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.cyclic_invariance_does_not_select_weight: Exact analytic or character witness; geometric specialization remains written.

**Source identities:** page_109_line_029, page_109_line_030, page_109_line_031, page_109_line_032, page_109_line_033, page_109_line_034.

## torus_character_sum

**Source:** PDF p.109, extracted lines 35–40, PDF p.110, extracted lines 3–3.

**Claim:** Zn invariants are the sum of circle weights congruent to zero, and the Laplacian preserves weights.

**Inputs:** Isometric circle action.

**Assessment:** conditional_correct_decomposition. The character condition is correct; for L2 forms the sum must be interpreted with Hilbert closure and the domain preserved.

**Repair cost:** State the completion and operator-domain commutation; do not rename this sum a single weight.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_109_line_035, page_109_line_036, page_109_line_037, page_109_line_038, page_109_line_039, page_109_line_040, page_110_line_003.

## torus_pullback_isometry

**Source:** PDF p.110, extracted lines 3–5.

**Claim:** The ordinary quotient pullback is an L2 isometry.

**Inputs:** n-sheeted Riemannian covering.

**Assessment:** normalization_missing. With ordinary volume, squared pullback norm is multiplied by n.

**Repair cost:** Use n^(-1/2) times pullback or normalized volume measures.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_003, page_110_line_004, page_110_line_005.

## torus_quotient_spectrum

**Source:** PDF p.110, extracted lines 5–7.

**Claim:** The quotient spectrum agrees with the full invariant-subspace spectrum, including multiplicities.

**Inputs:** Local-isometry pullback and matching domains.

**Assessment:** conditional_correct_intertwining. This is the legitimate quotient correspondence; it does not prove a correspondence with one weight.

**Repair cost:** Keep the full invariant subspace and prove domain/unitary equivalence.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_005, page_110_line_006, page_110_line_007.

## torus_weight_to_level_filter

**Source:** PDF p.110, extracted lines 7–9, PDF p.110, extracted lines 30–32.

**Claim:** Cyclic invariance keeps exactly eigenlevels divisible by n.

**Inputs:** Character decomposition.

**Assessment:** false_level_filter. The Hopf contact form is invariant under Z2 but lies at ell=1 with curl eigenvalue 2, which the proposed even-level filter omits.

**Repair cost:** Project each representation onto invariant weights and retain its actual multiplicity.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_007, page_110_line_008, page_110_line_009, page_110_line_030, page_110_line_031, page_110_line_032.

## torus_square_to_determinant

**Source:** PDF p.110, extracted lines 10–11.

**Claim:** log det B is one-half log det of the coexact Laplacian up to an at-most-linear eta term.

**Inputs:** B squared equals Delta.

**Assessment:** absolute_part_conditional_phase_pending. The relation controls absolute spectral magnitudes with matched multiplicities; signed phases and their growth need separate conventions and proofs.

**Repair cost:** Specify positive, absolute or signed determinant and compute the spectral-cut terms.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_010, page_110_line_011.

## torus_scalar_determinant_citation

**Source:** PDF p.110, extracted lines 12–17.

**Claim:** Equation (63) is equation (4.17) of Nash-O'Connor's lens scalar determinant calculation.

**Inputs:** Reference [171].

**Assessment:** available_edition_mismatch. Equation (4.17) of the available 1992 preprint is a vanishing special value, not this formula; the 1995 journal edition and erratum remain unchecked.

**Repair cost:** Check the corrected published equation and reproduce it with the same conventions.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_012, page_110_line_013, page_110_line_014, page_110_line_015, page_110_line_017.

## torus_unspecified_remainder

**Source:** PDF p.110, extracted lines 18–19.

**Claim:** An unspecified polynomial/logarithmic R(p) can be set aside when extracting quadratic growth.

**Inputs:** Equation (63).

**Assessment:** coefficient_not_controlled. Such a remainder can itself contain the p-squared coefficient being claimed.

**Repair cost:** Specify R(p) exactly or prove a remainder bound small enough for the coefficient extraction.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_018, page_110_line_019.

## torus_cosine_sum

**Source:** PDF p.110, extracted lines 20–25.

**Claim:** The double cosine sum over k cubed is minus zeta(3) plus O(1).

**Inputs:** p positive integer; absolutely convergent series.

**Assessment:** true_but_too_weak. The roots-of-unity filter gives the sharper exact value (p^(-2)-1)zeta(3); the displayed estimate alone does not produce a p-squared term.

**Repair cost:** Prove and use the exact identity, then trace its coefficient through the correct determinant formula.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_020, page_110_line_021, page_110_line_022, page_110_line_023, page_110_line_024, page_110_line_025.

## torus_one_form_asymptotic

**Source:** PDF p.110, extracted lines 26–32.

**Claim:** The one-form determinant has alpha p plus beta log p minus 2zeta(3)p squared plus O(1).

**Inputs:** Nash-O'Connor Section 5; eigenlevel filter.

**Assessment:** unverified_for_changed_operator. The supplied derivation uses the false level filter, while the available source uses character multiplicities and shifted residue classes.

**Repair cost:** Audit the corrected formula for the exact coexact operator and derive its large-p expansion.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_026, page_110_line_027, page_110_line_029, page_110_line_030, page_110_line_031, page_110_line_032.

## torus_zeta_rescaling

**Source:** PDF p.110, extracted lines 33–36.

**Claim:** The series over ell=mp rescales to 2/p^(2s-2) times the shifted series.

**Inputs:** Equation (65) as visually printed.

**Assessment:** algebra_correct_spectral_input_false. The rescaling itself is correct; the manuscript's invariant spectrum is not this single progression. Extraction loses the fraction bar.

**Repair cost:** Preserve the printed fraction and replace the spectral input before differentiating.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_033, page_110_line_034, page_110_line_035, page_110_line_036.

## torus_asymptotic_derivative

**Source:** PDF p.110, extracted lines 37–38.

**Claim:** Differentiating and expanding the shifted series gives the coefficient 2zeta(3), from two helicities.

**Inputs:** Analytic continuation of equation (65).

**Assessment:** calculation_and_uniformity_missing. Neither the continued derivative nor a justified large-p expansion with a controlled remainder is supplied; both helicity multiplicities also depend on the quotient.

**Repair cost:** Compute the actual projected spectrum and justify continuation and asymptotic interchange.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_037, page_110_line_038.

## torus_signed_phase_convention

**Source:** PDF p.110, extracted lines 39–43.

**Claim:** Equation (66) gives the signed determinant with plus i pi eta/2.

**Inputs:** B squared equals Delta; chosen spectral cut.

**Assessment:** phase_conventions_unmatched. Equation (52) displays the opposite eta sign; zero-value zeta terms and matching cuts are not tracked.

**Repair cost:** Derive both formulas with one cut, kernel convention and operator domain.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_039, page_110_line_040, page_110_line_041, page_110_line_043.

## torus_eta_growth

**Source:** PDF p.110, extracted lines 44–45.

**Claim:** APS computes this eta invariant as a rational Dedekind sum with at-most-linear n growth.

**Inputs:** Lens quotient identified with fixed weight.

**Assessment:** operator_specific_import_unverified. An eta formula for a lens operator cannot be transferred to the different fixed-weight curl sector without proof.

**Repair cost:** Identify the exact APS operator and derive the relevant asymptotic bound.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_044, page_110_line_045.

## torus_half_coefficient

**Source:** PDF p.110, extracted lines 46–47.

**Claim:** One-half times minus 2zeta(3) yields minus zeta(3).

**Inputs:** The asserted one-form determinant coefficient.

**Assessment:** conditional_arithmetic. The arithmetic is correct but inherits the missing spectral coefficient and phase analysis.

**Repair cost:** Retain as a conditional substitution until the determinant coefficient is established.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_046, page_110_line_047.

## torus_cheeger_mueller

**Source:** PDF p.110, extracted lines 48–51.

**Claim:** Ray-Singer and Reidemeister torsions agree for the lens calculation.

**Inputs:** Cheeger-Mueller theorem.

**Assessment:** theorem_requires_coefficients. The equality needs a specified flat bundle and appropriate acyclicity or cohomology normalization; it is not a formula for an arbitrary single determinant.

**Repair cost:** State coefficients, cohomology bases, conventions and the precise theorem used.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_110_line_048, page_110_line_049, page_110_line_050, page_110_line_051.

## torus_root_product

**Source:** PDF p.111, extracted lines 3–3.

**Claim:** The product of absolute values 1-exp(2pi i j/n), for j=1,...,n-1, is n.

**Inputs:** n positive integer.

**Assessment:** conditional_algebraic_identity. Evaluation of (x^n-1)/(x-1) at x=1 gives n; this algebraic product is not by itself a manifold torsion.

**Repair cost:** Prove the roots-of-unity product and keep its interpretation separate.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_003.

## torus_lens_torsion_value

**Source:** PDF p.111, extracted lines 3–3.

**Claim:** The Reidemeister torsion of L(n,1) is 1/n.

**Inputs:** Bare inverse root product.

**Assessment:** coefficient_normalization_missing. Torsion depends on the chosen flat representation and on cohomology normalization when nonacyclic; the manifold name alone does not fix this value.

**Repair cost:** Specify the local system, acyclicity or bases, cellular complex and reciprocal convention.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_003.

## torus_analytic_torsion_combination

**Source:** PDF p.111, extracted lines 4–4.

**Claim:** Three-dimensional log analytic torsion is one-half of log det Delta1 minus log det Delta0.

**Inputs:** Hodge determinants.

**Assessment:** wrong_weighted_combination. Up to reciprocal convention, full Hodge determinants give (3D0-D1)/2; coexact degree-one determinants give (2D0-D1coex)/2.

**Repair cost:** Use the degree-weighted de Rham torsion with specified coefficient bundle and zero modes.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_004.

## torus_torsion_cancellation

**Source:** PDF p.111, extracted lines 5–7.

**Claim:** Logarithmic torsion cancellation confirms each individual determinant's quadratic coefficient.

**Inputs:** Asserted difference of determinants.

**Assessment:** underdetermined_individual_terms. A difference is unchanged by adding the same quadratic term to both determinants; cancellation cannot identify either coefficient.

**Repair cost:** Compute at least one individual determinant independently and use the correct torsion combination.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_005, page_111_line_006, page_111_line_007.

## torus_asymptotic_assembly

**Source:** PDF p.111, extracted lines 8–14.

**Claim:** Steps 1-4 establish exactly minus zeta(3)n squared with only linear and bounded remainder.

**Inputs:** Lens identification; coefficient calculation; torsion.

**Assessment:** unsupported_assembly. The weight/quotient and multiplicity errors invalidate the inputs. Half times two is correct arithmetic but not a spectral proof.

**Repair cost:** Repair the inputs and derive a controlled remainder for one fixed operator family.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_008, page_111_line_009, page_111_line_010, page_111_line_011, page_111_line_012, page_111_line_013, page_111_line_014.

## torus_apery_constant

**Source:** PDF p.111, extracted lines 15–17.

**Claim:** Zeta(3) is the sum of reciprocal cubes, approximately 1.202056903, and was proved irrational in 1979.

**Inputs:** Reference [147].

**Assessment:** definition_with_numeric_and_history_imports. The convergent-series definition is standard; the stated digits, historical date and cited irrationality proof are not independently certified by this ledger entry.

**Repair cost:** Attach rigorous numerical bounds and inspect the cited primary irrationality source.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_015, page_111_line_016, page_111_line_017.

## torus_zeta_origin

**Source:** PDF p.111, extracted lines 17–19.

**Claim:** Quadratic multiplicities and the cyclic projection yield zeta(3) on differentiation, first computed by Nash-O'Connor.

**Inputs:** Proposed projected spectrum.

**Assessment:** calculation_not_shown. The projection is wrong in equation (65), and analytic continuation and the claimed historical priority need separate evidence.

**Repair cost:** Compute the correct character-filtered series and verify the primary-source attribution.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_017, page_111_line_018, page_111_line_019.

## torus_higher_shell_zeta

**Source:** PDF p.111, extracted lines 20–23.

**Claim:** Higher shells yield a dominant odd-zeta hierarchy through zeta(5) on S5 and zeta(9) on S9.

**Inputs:** Quartic and eighth-degree multiplicities.

**Assessment:** operator_and_dominance_unproved. No exact operators, multiplicities, character projectors or bounds establish the listed values or dominance.

**Repair cost:** Supply each spectrum and continued determinant with estimates of all terms.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_020, page_111_line_021, page_111_line_022, page_111_line_023.

## torus_zeta_hierarchy_bound

**Source:** PDF p.111, extracted lines 20–23.

**Claim:** Each S(2n+1) shell reaches at most zeta(dim sphere minus 2).

**Inputs:** Remark 33 examples.

**Assessment:** internally_inconsistent_bound. The stated bound gives zeta(3) for S5 and zeta(7) for S9, while the same paragraph explicitly includes zeta(5) and zeta(9).

**Repair cost:** Determine the actual multiplicity degree and derivative special values, then correct the bound or examples.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_020, page_111_line_021, page_111_line_022, page_111_line_023.

## torus_partition_exponent

**Source:** PDF p.111, extracted lines 24–27.

**Claim:** Exponentiating the determinant formula gives Z proportional to exp(a n minus zeta(3)n squared).

**Inputs:** Z proportional to det(Bn)^(-1/2).

**Assessment:** wrong_sign_and_factor. The inverse square root instead changes minus zeta(3)n squared in log det to plus zeta(3)n squared/2 in log Z.

**Repair cost:** Apply the stated Gaussian exponent consistently or define and justify a different observable.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeSpectralReductionObstructions.inverse_sqrt_determinant_exponent: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_111_line_024, page_111_line_025, page_111_line_026, page_111_line_027.

## torus_knot_restriction

**Source:** PDF p.111, extracted lines 28–33.

**Claim:** The orbit-restricted p-form integral therefore carries a knot-complement invariant on all three shells.

**Inputs:** Higher-shell forms and T(2,n) orbit label.

**Assessment:** missing_reduction_map. Neither a nonlinear orbit restriction nor an embedded S3 automatically induces the claimed complement boundary-value problem.

**Repair cost:** Construct the restriction, measure and induced operator with a proved determinant comparison.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_028, page_111_line_029, page_111_line_030, page_111_line_031, page_111_line_032, page_111_line_033.

## torus_higher_form_flow

**Source:** PDF p.111, extracted lines 29–30, PDF p.112, extracted lines 12–14.

**Claim:** A coexact p-form on every shell has a Beltrami flow whose orbit type defines the restriction.

**Inputs:** p=2 as well as p=1.

**Assessment:** flow_assignment_missing. A general higher-degree form is not a vector field; metric duality alone does not give it a unique trajectory flow.

**Repair cost:** Define the form-to-vector-field map or an appropriate higher-degree dynamics and prove its compatibility.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_029, page_111_line_030, page_112_line_012, page_112_line_013, page_112_line_014.

## torus_arbitrary_operator_factorization

**Source:** PDF p.111, extracted lines 34–38.

**Claim:** Any self-adjoint elliptic O restricted to orbit type has det_eff=det(O) times torsion to sigma.

**Inputs:** Lemma 7; Proposition 5 embedding.

**Assessment:** not_general_determinant_identity. A generic operator determinant is not the weighted analytic torsion of a complex, and no constrained/unconstrained operator relation is provided.

**Repair cost:** Specify the elliptic complex and derive its actual determinant factorization.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_034, page_111_line_035, page_111_line_036, page_111_line_037, page_111_line_038.

## torus_native_holonomy

**Source:** PDF p.111, extracted lines 39–40.

**Claim:** The torsion is evaluated at a native Chern-Simons meridian holonomy.

**Inputs:** Shell connection.

**Assessment:** local_system_not_specified. The representation of the complement group and boundary data are not given by the phrase native holonomy.

**Repair cost:** Provide explicit holonomies for all components and check compatibility and acyclicity.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_039, page_111_line_040.

## torus_universal_sigma

**Source:** PDF p.111, extracted lines 40–41, PDF p.112, extracted lines 3–11.

**Claim:** The torsion exponent is zeta(3)/(4pi squared) divided by dPD, with values 1,4,2.

**Inputs:** Lemma 7; proposed Poincare-duality factors.

**Assessment:** numerical_factors_supplied. No index computation or determinant theorem derives these exponents; later proof uses invalid duality and Gaussian steps.

**Repair cost:** Compute the boundary problem's actual index/determinant dependence and identify any additional normalization choices.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_111_line_040, page_111_line_041, page_112_line_003, page_112_line_004, page_112_line_005, page_112_line_006, page_112_line_007, page_112_line_008, page_112_line_009, page_112_line_010, page_112_line_011.

## torus_constrained_gaussian

**Source:** PDF p.112, extracted lines 12–16.

**Claim:** The orbit class is a linear subspace, and its integral is the unrestricted determinant times a constraint correction.

**Inputs:** Minimal-level orbit type.

**Assessment:** nonlinear_domain_and_gaussian_error. Orbit type is not stable under addition and includes no nontrivial orbit at zero; even an ordinary real Gaussian gives det to minus one-half rather than det.

**Repair cost:** Define a constrained measure and derive its Jacobian and determinant factors.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_012, page_112_line_013, page_112_line_014, page_112_line_015, page_112_line_016.

## torus_boundary_constraint

**Source:** PDF p.112, extracted lines 17–20.

**Claim:** An orbit constraint acts as twisted tubular-boundary conditions fixed by Chern-Simons holonomy.

**Inputs:** Knot exterior and shell eigenforms.

**Assessment:** equivalence_not_constructed. A trajectory condition has not been shown equivalent to a local-system boundary condition or to a restriction of the higher-shell operator.

**Repair cost:** Exhibit both maps and prove equality of the constrained spectral problems.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_017, page_112_line_018, page_112_line_019, page_112_line_020.

## torus_cheeger_boundary_ratio

**Source:** PDF p.112, extracted lines 20–23.

**Claim:** Cheeger-Mueller makes a general twisted/untwisted determinant ratio on a bounded 3-manifold a torsion power fixed by an index.

**Inputs:** Boundary-value problem.

**Assessment:** theorem_misapplied. Cheeger-Mueller concerns correctly weighted analytic torsion, not arbitrary operator determinants; boundaries and cohomology need extra hypotheses.

**Repair cost:** State the applicable boundary torsion theorem and compute its correction terms and index.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_020, page_112_line_021, page_112_line_022, page_112_line_023.

## torus_zeta_derivative_sign

**Source:** PDF p.112, extracted lines 24–27.

**Claim:** Zeta_B prime at zero equals positive zeta(3)/(4pi squared) and fixes a universal torsion scale.

**Inputs:** Printed curl spectrum.

**Assessment:** wrong_value_and_missing_logarithm. The printed positive series is zeta_R(s-2)-zeta_R(s). Its derivative contains zeta_R prime at zero, and page 114 uses the opposite sign for the same claimed constant.

**Repair cost:** Use the correct continued series and logarithmic term; distinguish determinant from analytic torsion.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.positiveCurlZeta_derivative: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

GaugeTorusSpectralChecks.positiveCurl_logdet: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_112_line_024, page_112_line_025, page_112_line_026, page_112_line_027.

## torus_spectral_torsion_identification

**Source:** PDF p.112, extracted lines 25–27.

**Claim:** The one curl zeta derivative is the trivial-twist analytic torsion of the shell.

**Inputs:** Claimed determinant normalization.

**Assessment:** wrong_object. Analytic torsion is a weighted combination over form degrees with cohomology data, not this single derivative by definition.

**Repair cost:** Compute the full twisted de Rham torsion and state why it governs the desired observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_025, page_112_line_026, page_112_line_027.

## torus_index_by_degree

**Source:** PDF p.112, extracted lines 28–30.

**Claim:** The boundary problem's index depends on the relationship between field degree and knot homological degree.

**Inputs:** Unspecified elliptic boundary problem.

**Assessment:** index_not_computed. Degrees alone do not specify an elliptic operator, symbol, boundary conditions or its index.

**Repair cost:** State the complete Fredholm problem and apply an appropriate index theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_028, page_112_line_029, page_112_line_030.

## torus_relative_degree

**Source:** PDF p.112, extracted lines 31–34.

**Claim:** H1(S3 minus K) is isomorphic to H^1(S3,K).

**Inputs:** Connected knot K; claimed Poincare duality.

**Assessment:** false_relative_degree. The left group is Z while the right is zero by the long exact sequence; the relevant relative degree is two.

**Repair cost:** Use the correctly indexed duality and specify coefficients and complement/exterior conventions.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_031, page_112_line_032, page_112_line_033, page_112_line_034.

## torus_matching_indices_coupling

**Source:** PDF p.112, extracted lines 33–34.

**Claim:** Matching knot and form degrees makes both indices couple and forces dPD=1.

**Inputs:** Invalid degree-one duality.

**Assessment:** coupling_not_derived. An isomorphism of homology groups does not supply a numerical coupling or a count of horizontal/vertical interaction terms.

**Repair cost:** Define the coupling functional and calculate its coefficient.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_033, page_112_line_034.

## torus_duality_shift

**Source:** PDF p.112, extracted lines 35–37.

**Claim:** The correct relative degree-two duality halves the S5 coupling.

**Inputs:** A degree shift from a knot 1-cycle.

**Assessment:** degree_not_coefficient. The degree-two duality can be appropriate, but changing a cohomological degree is not multiplication by one-half.

**Repair cost:** Derive a numerical coefficient from an explicit action or index calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_035, page_112_line_036, page_112_line_037.

## torus_gaussian_halving

**Source:** PDF p.112, extracted lines 37–40.

**Claim:** Chern-Simons uses det^(-1/2), while an L2 action uses det^(+1/2), giving another halving.

**Inputs:** Real quadratic bosonic integrals.

**Assessment:** wrong_gaussian_comparison. Positive real bosonic Gaussians both give inverse square roots; the two printed exponents also have equal magnitudes, not a ratio of two.

**Repair cost:** Specify fields and integration conventions and recompute both Gaussian factors.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_037, page_112_line_038, page_112_line_039, page_112_line_040.

## torus_s9_factor

**Source:** PDF p.112, extracted lines 41–43.

**Claim:** S9 gets dPD=2 because it has the same duality shift but no Chern-Simons halving.

**Inputs:** Supplied degree-shift and action rules.

**Assessment:** inherits_unsupported_factors. Neither the degree-shift coefficient nor the action-dependent halving has been derived.

**Repair cost:** Compute S9 independently from its operator and boundary problem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_041, page_112_line_042, page_112_line_043.

## torus_shell_ratios

**Source:** PDF p.112, extracted lines 44–47.

**Claim:** Sigma3=4 sigma5=2 sigma9 is geometrically forced by one structural principle.

**Inputs:** Supplied factors 1,4,2.

**Assessment:** conditional_arithmetic_not_derivation. The equality follows arithmetically from the supplied numbers, while the geometric derivation fails.

**Repair cost:** Label the ratios conditional until the three coefficients are independently derived.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_112_line_044, page_112_line_045, page_112_line_046, page_112_line_047.

## torus_pdg_agreement

**Source:** PDF p.112, extracted lines 48–49.

**Claim:** All three shell predictions fall within PDG error bars and confirm the mechanism.

**Inputs:** Downstream mass formulas and empirical inputs.

**Assessment:** experimental_error_agreement_false. The displayed muon prediction on p.122 is outside the 2024 PDG experimental error by more than 900 error units even after rounding. The formula itself still needs an independent numerical replay.

**Repair cost:** Replace the error-bar claim and give unrounded outputs, empirical inputs, calibration and theory uncertainty.

**Formal scope:** Written assessment; full claim formalization pending.

**Continuation:** mass_formula_claims.json#mass_muon_pdg.

**Source identities:** page_112_line_048, page_112_line_049.

## torus_torsion_invariant_choice

**Source:** PDF p.113, extracted lines 3–10, PDF p.113, extracted lines 14–18.

**Claim:** The Gaussian path integral is Reidemeister torsion, uniquely forced because spectral determinants are analytic torsion by definition.

**Inputs:** Cheeger-Mueller theorem.

**Assessment:** false_definition_and_forcing_chain. A single generic determinant is not analytic torsion; the ordinary Gaussian exponent is also omitted. Alexander and Reidemeister invariants are related rather than exclusive menu items.

**Repair cost:** Specify a complex, local system, gauge fixing and determinant powers before invoking a torsion theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_003, page_113_line_004, page_113_line_005, page_113_line_006, page_113_line_007, page_113_line_008, page_113_line_009, page_113_line_010, page_113_line_014, page_113_line_015, page_113_line_016, page_113_line_017, page_113_line_018.

## torus_other_knot_invariants

**Source:** PDF p.113, extracted lines 11–14.

**Claim:** Jones invariants require a different Chern-Simons computation and hyperbolic volume requires a volume functional.

**Inputs:** Alternative physical theories.

**Assessment:** overrestricted_comparison. Some standard constructions have these forms, but they do not establish that the present undefined determinant uniquely excludes other related invariants.

**Repair cost:** State the precise observable and use only the applicable invariant theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_011, page_113_line_012, page_113_line_013, page_113_line_014.

## torus_explicit_exponents

**Source:** PDF p.113, extracted lines 19–23.

**Claim:** The three sigma values are the printed fractions and decimals in (72)-(74).

**Inputs:** Supplied dPD values 1,4,2.

**Assessment:** conditional_substitution_numeric_pending. The fractions follow from the chosen formula; their geometric status is unproved and the decimal rounding still needs a bounded numerical receipt.

**Repair cost:** Verify the numerical bounds separately and retain the supplied-factor dependency.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_019, page_113_line_020, page_113_line_021, page_113_line_022, page_113_line_023.

## torus_linear_helicity_coefficient

**Source:** PDF p.113, extracted lines 24–28.

**Claim:** The exponent a n is helicity per additional winding, normalized by a canonical domain scale.

**Inputs:** Globally framed eigenfields.

**Assessment:** observable_and_normalization_supplied. Orbit winding does not fix helicity without field normalization, and neither the coupling to mass nor the normalization scale is derived.

**Repair cost:** Specify normalized eigenfields, the classical action and the field-to-observable map.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_024, page_113_line_025, page_113_line_026, page_113_line_027, page_113_line_028.

## torus_contact_framing

**Source:** PDF p.113, extracted lines 29–34.

**Claim:** The Hopf connection canonically frames every transverse knot by a nonzero horizontal push-off.

**Inputs:** Contact distribution ker eta.

**Assessment:** direction_not_canonical. A plane distribution does not select a nonzero section along the knot. Standard transverse self-linking requires an extension over a Seifert surface.

**Repair cost:** Specify the framing section and extension convention and prove independence from allowed choices.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_029, page_113_line_030, page_113_line_031, page_113_line_032, page_113_line_033, page_113_line_034.

## torus_clifford_orbit_location

**Source:** PDF p.113, extracted lines 35–37.

**Claim:** Minimal-level rigidity forces all generational orbits onto the equal-radius Clifford torus.

**Inputs:** Theorem 48.

**Assessment:** stronger_location_not_proved. Preservation of the Clifford foliation does not select its equal-radius member; the cited rigidity and construction were themselves unproved.

**Repair cost:** Construct the fields and show where their selected periodic trajectories lie.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_035, page_113_line_036, page_113_line_037.

## torus_self_linking_six

**Source:** PDF p.113, extracted lines 38–39, PDF p.114, extracted lines 31–32, PDF p.115, extracted lines 3–4, PDF p.115, extracted lines 9–13.

**Claim:** Horizontal self-linking is 2n, so the maximal trefoil gives framing number six.

**Inputs:** Hopf framing; three-generation cutoff.

**Assessment:** framing_convention_conflict. Standard tight-contact transverse self-linking for the positive trefoil is at most 1, not 6; a torus framing would be different data. The cutoff is also unproved.

**Repair cost:** Define the intended framing and compute its push-off linking; derive any maximal-generation selection independently.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_113_line_038, page_113_line_039, page_114_line_031, page_114_line_032, page_115_line_003, page_115_line_004, page_115_line_009, page_115_line_010, page_115_line_011, page_115_line_012, page_115_line_013.

## torus_helicity_amplitude

**Source:** PDF p.113, extracted lines 40–45.

**Claim:** Every winding-n eigenfield has helicity 4pi squared n ell.

**Inputs:** Orbit type and fixed framing.

**Assessment:** missing_amplitude_normalization. Positive scaling preserves geometric trajectories and curl eigenvalue but multiplies helicity by the square of the amplitude.

**Repair cost:** Fix norm or flux and calculate the integral; do not infer its value from topology alone.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.quadratic_not_amplitude_invariant: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_113_line_040, page_113_line_041, page_113_line_042, page_113_line_043, page_113_line_044, page_113_line_045.

## torus_clifford_radius

**Source:** PDF p.114, extracted lines 3–6.

**Claim:** The equal-radius Clifford torus has radius 1/sqrt(2) in unit S3.

**Inputs:** Standard embedding in C2.

**Assessment:** terminology_requires_precision. Each circle factor has that radius; the flat two-torus does not have a unique scalar intrinsic radius without a convention.

**Repair cost:** Call it the circle-factor radius and specify which geometric scale the observable uses.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_003, page_114_line_004, page_114_line_005, page_114_line_006.

## torus_radius_normalization

**Source:** PDF p.114, extracted lines 7–13, PDF p.115, extracted lines 14–19.

**Claim:** Dividing helicity by the circle-factor radius uniquely yields gamma_eff=4pi squared sqrt(2).

**Inputs:** Chosen reciprocal-radius normalization.

**Assessment:** algebra_correct_choice_unproved. The reciprocal-radius arithmetic is correct; geometry alone does not select this normalization over area, length or another function.

**Repair cost:** Define the observable, dimensions and admissible normalization class and prove uniqueness in that class.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_007, page_114_line_008, page_114_line_009, page_114_line_010, page_114_line_011, page_114_line_012, page_114_line_013, page_115_line_014, page_115_line_015, page_115_line_016, page_115_line_017, page_115_line_018, page_115_line_019.

## torus_action_form_degree

**Source:** PDF p.114, extracted lines 14–16.

**Claim:** One-half integral over S3 of A wedge star dA is the stated curl quadratic.

**Inputs:** A is a one-form on S3.

**Assessment:** wrong_form_degree. dA has degree two and star dA has degree one, so the integrand has degree two rather than three.

**Repair cost:** Replace it with A wedge dA, equivalently A wedge star(BA), and rederive the Gaussian.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_014, page_114_line_015, page_114_line_016.

## torus_positive_curl_spectrum

**Source:** PDF p.114, extracted lines 19–21.

**Claim:** The Beltrami spectrum is lambda ell=ell+1 with multiplicity ell(ell+2).

**Inputs:** Unit round S3.

**Assessment:** positive_branch_only. These data describe one sign of curl, while the full real coexact operator has both signs.

**Repair cost:** Specify the positive restriction or include both signs and their determinant phase.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_019, page_114_line_020, page_114_line_021.

## torus_positive_zeta_series

**Source:** PDF p.114, extracted lines 22–26.

**Claim:** The positive-branch zeta function is the displayed sum ell(ell+2)/(ell+1)^s.

**Inputs:** Positive spectrum; Re(s)>3 for convergence.

**Assessment:** kernel_checked_series_identity. The actual complex series equals zeta_R(s-2)-zeta_R(s), with n=0 contributing zero in the formal expression.

**Repair cost:** Retain the convergence half-plane and distinguish the continuation from its defining series.

**Formal scope:** The stated convergent complex series identity is kernel-checked; identification with the geometric operator remains a written spectral import.

GaugeTorusSpectralChecks.positiveCurlZeta_series: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_114_line_022, page_114_line_023, page_114_line_024, page_114_line_025, page_114_line_026.

## torus_zeta_logdet_definition

**Source:** PDF p.114, extracted lines 27–28.

**Claim:** The zeta determinant logarithm is minus the derivative at zero.

**Inputs:** Chosen positive spectral branch.

**Assessment:** conditional_definition. This is the regularized definition once continuation is regular at zero and normalization conventions are fixed.

**Repair cost:** Keep the positive branch and scale explicit; do not transfer the formula to a signed determinant without its phase.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_027, page_114_line_028.

## torus_omitted_log_term

**Source:** PDF p.114, extracted lines 29–30.

**Claim:** Minus zeta_B prime at zero equals zeta(3)/(4pi squared).

**Inputs:** The printed positive curl series.

**Assessment:** missing_nonzero_logarithm. The exact derivative is minus zeta_R prime(-2) minus log(2pi)/2. The latter term is nonzero; the zeta prime(-2) special value remains a written import.

**Repair cost:** Include the logarithmic correction and propagate it through coupling and mass formulas.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.positiveCurl_logdet: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

GaugeTorusSpectralChecks.positiveCurl_logdet_not_truncated: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_114_line_029, page_114_line_030.

## torus_uniform_framing_factor

**Source:** PDF p.114, extracted lines 31–42, PDF p.115, extracted lines 5–6.

**Claim:** Uniform distribution over six framing units uniquely gives exp(zeta(3)/(24pi squared)).

**Inputs:** Framing six; alleged Zell symmetry.

**Assessment:** symmetry_and_allocation_not_defined. No group action or invariant allocation rule on the domain is constructed; the determinant value used also omits a logarithm.

**Repair cost:** Define the symmetry and factorization, prove uniqueness of allocation, and use the corrected determinant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_031, page_114_line_032, page_114_line_033, page_114_line_034, page_114_line_035, page_114_line_036, page_114_line_037, page_114_line_038, page_114_line_039, page_114_line_040, page_114_line_041, page_114_line_042, page_115_line_005, page_115_line_006.

## torus_hopf_helicity_identity

**Source:** PDF p.114, extracted lines 43–46.

**Claim:** The Hopf connection satisfies integral eta wedge d eta=4pi squared.

**Inputs:** Standard connection, orientation and fiber period.

**Assessment:** normalization_dependent_geometric_identity. The usual normalization with fiber integral 2pi and Chern number one gives this value; rescaling or reversing orientation changes it.

**Repair cost:** State the connection, orientation and normalization and formalize the fiber-integration calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_043, page_114_line_044, page_114_line_045, page_114_line_046.

## torus_coupling_assembly

**Source:** PDF p.114, extracted lines 47–49.

**Claim:** The effective coupling is exp(zeta(3)/(24pi squared))/(4pi squared).

**Inputs:** Helicity normalization and framed determinant allocation.

**Assessment:** assembled_from_unproved_inputs. The framing, allocation, logarithmic determinant term and physical coupling map are unresolved.

**Repair cost:** Recompute after fixing each normalization and derive the effective-action coefficient.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_114_line_047, page_114_line_048, page_114_line_049.

## torus_forced_normalizations

**Source:** PDF p.115, extracted lines 7–8.

**Claim:** None of the three normalizations entering a is a free parameter.

**Inputs:** Remark 36.

**Assessment:** uniqueness_not_established. The subsequent framing, radius and level arguments do not define an admissible class or exclude alternatives.

**Repair cost:** State the allowable choices and prove each uniqueness assertion separately.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_007, page_115_line_008.

## torus_cs_level_equals_framing

**Source:** PDF p.115, extracted lines 20–25.

**Claim:** Consistency forces Chern-Simons level k to equal framing number ell=6.

**Inputs:** Both quantities count asserted holonomy units.

**Assessment:** distinct_integers_not_identified. Level quantization and framing are distinct inputs; integrality alone does not equate them or prove a mismatch for other levels.

**Repair cost:** Define the action and framing dependence and derive any compatibility equation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_020, page_115_line_021, page_115_line_022, page_115_line_023, page_115_line_024, page_115_line_025.

## torus_determinant_terms_future

**Source:** PDF p.115, extracted lines 26–33.

**Claim:** A Hurwitz determinant produces the n-squared, beta n(n+1)/2 and knot-torsion terms, with remaining terms absorbed into scale and a.

**Inputs:** Future equation (89).

**Assessment:** printed_tail_does_not_give_claimed_terms. Equation (89) has now been read. Its exact finite-tail log determinant has recurrence -n(n+2)log(n+1), not the claimed quadratic dependence; its zeta shifts do not supply the stated zeta(5) correction.

**Repair cost:** Choose one justified spectral family and recompute the determinant and mass map.

**Formal scope:** Written assessment; full claim formalization pending.

**Continuation:** mass_formula_claims.json#mass_cutoff_quadratic_claim.

**Source identities:** page_115_line_026, page_115_line_027, page_115_line_028, page_115_line_029, page_115_line_030, page_115_line_031, page_115_line_032, page_115_line_033.

## torus_classical_piece

**Source:** PDF p.115, extracted lines 33–42.

**Claim:** The classical Chern-Simons action evaluated on the eigenfield supplies the separate linear a n term.

**Inputs:** Equation (78); a selected canonical eigenfield.

**Assessment:** background_and_stationarity_missing. A nonzero curl eigenmode is not an unconstrained stationary point of this homogeneous quadratic; the normalization and linear n dependence are not derived.

**Repair cost:** Specify the constrained stationary problem, background, normalization and fluctuation Hessian.

**Formal scope:** Written assessment; full claim formalization pending.

GaugeTorusSpectralChecks.quadratic_radial_derivative: Kernel-checked analytic or algebraic statement; full geometric and physical interpretation remains written or open.

**Source identities:** page_115_line_033, page_115_line_034, page_115_line_035, page_115_line_036, page_115_line_037, page_115_line_038, page_115_line_039, page_115_line_040, page_115_line_041, page_115_line_042.

## torus_two_piece_exponent

**Source:** PDF p.115, extracted lines 35–42.

**Claim:** The full log partition function is the sum of the displayed classical and determinant terms plus O(alpha).

**Inputs:** Stationary-phase factorization.

**Assessment:** incomplete_expansion_and_changed_story. This explicitly introduces a separate classical contribution after the earlier single-determinant claim; no stationary background or controlled O(alpha) estimate is given.

**Repair cost:** Rewrite the provenance consistently and prove the actual expansion and approximation regime.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_035, page_115_line_036, page_115_line_037, page_115_line_038, page_115_line_039, page_115_line_040, page_115_line_041, page_115_line_042.

## torus_one_loop_per_unit

**Source:** PDF p.115, extracted lines 43–44.

**Claim:** The one-loop contribution per framing unit is zeta(3)/(48pi squared).

**Inputs:** Inverse square root; six units; truncated determinant.

**Assessment:** conditional_arithmetic_with_wrong_input. The division by two and six uses an unproved allocation and a determinant missing its logarithmic term; the derivative sign is also inconsistent in the text.

**Repair cost:** Compute log Z=-log det/2 with fixed conventions before dividing among any proved factors.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_043, page_115_line_044.

## torus_classical_equals_loop

**Source:** PDF p.115, extracted lines 44–45.

**Claim:** The classical action at level six contributes exactly the same amount as the one-loop determinant.

**Inputs:** k=ell=6.

**Assessment:** equality_asserted_not_computed. No evaluated background action equates these quantities. Level/framing identification does not entail equality with a spectral determinant.

**Repair cost:** Calculate the normalized classical action and Hessian determinant independently.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_044, page_115_line_045.

## torus_abelian_factorization

**Source:** PDF p.115, extracted lines 46–48.

**Claim:** Classical action times one-loop determinant with trivial higher loops justifies the doubling and avoids double counting.

**Inputs:** Abelian U1 Chern-Simons theory.

**Assessment:** formal_factorization_not_numeric_equality. A genuinely quadratic gauge-fixed theory can terminate at Gaussian order under suitable conditions, but that neither proves equal classical and loop terms nor supplies the missing background.

**Repair cost:** Construct the gauge-fixed stationary expansion, zero-mode treatment and measure; keep the two values independently computed.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_115_line_046, page_115_line_047, page_115_line_048.

## torus_helicity_uniqueness_open

**Source:** PDF p.115, extracted lines 49–54.

**Claim:** Theorem 51 begins by requiring a n to arise from the eigenfield helicity as the classical exponent.

**Inputs:** Only the first hypothesis is on this page.

**Assessment:** continuation_read_uniqueness_unproved. The continuation on p.116 has been reviewed: it uses false full-group torus invariance, unfixed quadratic amplitude, a wrong Gaussian sign and a phase-to-real-factor gap.

**Repair cost:** Replace those steps with normalized geometric calculations and explicit admissible data.

**Formal scope:** Written assessment; full claim formalization pending.

**Continuation:** mass_formula_claims.json#mass_uniqueness_class.

**Source identities:** page_115_line_049, page_115_line_050, page_115_line_051, page_115_line_052, page_115_line_053, page_115_line_054.

