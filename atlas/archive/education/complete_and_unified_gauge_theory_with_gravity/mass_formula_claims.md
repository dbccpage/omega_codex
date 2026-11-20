# Provisional mass-formula claim ledger

This ledger maps the substantive extracted fragments on PDF pp. 116–125. Assignments and individual assessments are provisional; complete semantic atomic coverage and full formalization remain open. See mass_formula_pending_review.md for the connected argument, primary references, exact examples and repair costs. The raw source is unchanged.

## mass_uniqueness_class

**Source:** PDF p.116, extracted lines 3–14.

**Claim:** The intrinsic-invariant and consistency requirements uniquely fix a.

**Inputs:** Theorem 51 hypotheses.

**Assessment:** uniqueness_not_established. An admissible class of invariant functions, action normalization and measure is not specified.

**Repair cost:** Define the candidate class and prove uniqueness after fixing those data.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_003, page_116_line_004, page_116_line_005, page_116_line_006, page_116_line_007, page_116_line_008, page_116_line_009, page_116_line_010, page_116_line_011, page_116_line_012, page_116_line_013, page_116_line_014.

## mass_framing_selection

**Source:** PDF p.116, extracted lines 15–21.

**Claim:** The generation cutoff, trefoil self-linking and total holonomy force Chern–Simons level six.

**Inputs:** Theorem 45; trefoil framing convention.

**Assessment:** unproved_identifications. The cutoff is not established; contact framing, torus framing, level and holonomy are different data.

**Repair cost:** Specify each invariant and prove the asserted equalities.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_015, page_116_line_016, page_116_line_017, page_116_line_018, page_116_line_019, page_116_line_020, page_116_line_021.

## mass_clifford_orbits

**Source:** PDF p.116, extracted lines 22–23.

**Claim:** Every generational orbit is contained in the Clifford torus.

**Inputs:** minimal-level rigidity.

**Assessment:** depends_on_failed_construction. The cited rigidity construction has not supplied the claimed global eigenfields.

**Repair cost:** Construct the fields and verify their orbits.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_022, page_116_line_023.

## mass_helicity_factorization

**Source:** PDF p.116, extracted lines 24–33.

**Claim:** The three-dimensional helicity factors into an orbital integral times a unique transverse radius.

**Inputs:** orbit containment; Clifford radius.

**Assessment:** normalization_missing. Orbit containment neither gives an integral factorization nor fixes field amplitude.

**Repair cost:** Specify a normalized field and compute the integral.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.quadratic_not_amplitude_invariant: Generic nonzero real quadratic form scaling; helicity-integral specialization remains written.

**Source identities:** page_116_line_024, page_116_line_025, page_116_line_026, page_116_line_027, page_116_line_028, page_116_line_029, page_116_line_030, page_116_line_031, page_116_line_032, page_116_line_033.

## mass_full_group_torus

**Source:** PDF p.116, extracted lines 28–31.

**Claim:** The Clifford torus is invariant under the full SU(2) left and right action.

**Inputs:** S3 identified with SU(2).

**Assessment:** false_symmetry_claim. Left translations alone are transitive; a nonempty invariant subset is the entire group.

**Repair cost:** Replace full-group invariance by a justified subgroup statement; reprove uniqueness.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.left_invariant_nonempty_eq_univ: Generic group theorem; S3=SU(2) and proper torus specialization remain written imports.

**Source identities:** page_116_line_028, page_116_line_029, page_116_line_030, page_116_line_031.

## mass_zeta_log_omission

**Source:** PDF p.116, extracted lines 34–36.

**Claim:** The exact log determinant is ζ(3)/(4π²).

**Inputs:** positive curl zeta.

**Assessment:** false_for_printed_series. The printed positive-branch zeta has an additional nonzero logarithmic term, restored in equation (90).

**Repair cost:** Use one spectrum and normalization consistently.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.positiveCurl_logdet_not_truncated: Nonzero logarithmic term for the actual zeta difference; special value at -2 remains written.

**Source identities:** page_116_line_034, page_116_line_035, page_116_line_036.

## mass_gaussian_sign

**Source:** PDF p.116, extracted lines 36–39.

**Claim:** The Gaussian log partition function contains minus one half of ζ′(0).

**Inputs:** positive gauge-fixed Gaussian; log det=-ζ′.

**Assessment:** sign_error. For det=exp(-ζ′), det to power -1/2 contributes plus ζ′/2.

**Repair cost:** Correct the sign and recalculate the proposed coupling.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_036, page_116_line_037, page_116_line_038, page_116_line_039.

## mass_phase_to_dressing

**Source:** PDF p.116, extracted lines 40–45.

**Claim:** The framing phase distributes the real determinant dressing over six units.

**Inputs:** framing phase formula.

**Assessment:** phase_does_not_give_real_factor. A complex phase has modulus one, while the asserted positive real dressing exceeds one.

**Repair cost:** Supply a continuation or a distinct normalization mechanism.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.framing_phase_not_positive_dressing: Unit-modulus exponential versus positive real dressing; no CS construction is formalized.

**Source identities:** page_116_line_040, page_116_line_041, page_116_line_042, page_116_line_043, page_116_line_044, page_116_line_045.

## mass_level_equals_framing

**Source:** PDF p.116, extracted lines 41–45.

**Claim:** Consistent framing periodicity requires level equal framing number.

**Inputs:** framed Chern–Simons theory.

**Assessment:** unproved_level_constraint. No action of the asserted finite cyclic group or proof of this equality is supplied.

**Repair cost:** Define the normalization and demonstrate its transformation law.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_041, page_116_line_042, page_116_line_043, page_116_line_044, page_116_line_045.

## mass_hopf_normalization

**Source:** PDF p.116, extracted lines 45–47.

**Claim:** The helicity unit is base area times fiber holonomy range π.

**Inputs:** Hopf helicity identity.

**Assessment:** conventions_missing. The unit-base metric and half-period range do not match the usual unit-S3 Riemannian submersion conventions.

**Repair cost:** State metric, connection and period conventions and compute the integral.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_045, page_116_line_046, page_116_line_047.

## mass_coefficient_assembly

**Source:** PDF p.116, extracted lines 48–49.

**Claim:** Multiplication of the three displayed factors gives 6√2 exp(ζ(3)/(24π²)), uniquely.

**Inputs:** three supplied coefficients.

**Assessment:** algebra_valid_uniqueness_unproved. The cancellation is correct conditional algebra; uniqueness of its factors has failed.

**Repair cost:** Keep the conditional identity and remove the uniqueness conclusion.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_048, page_116_line_049.

## mass_classical_determinant_split

**Source:** PDF p.116, extracted lines 50–56.

**Claim:** The classical and determinant terms independently yield an and ζ(3)n².

**Inputs:** Remark 38; quadratic action.

**Assessment:** evaluations_not_established. Gaussian factorization does not establish these evaluations; equation (89) gives a different n-dependence.

**Repair cost:** Evaluate the specified saddle and actual sector determinant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_050, page_116_line_051, page_116_line_052, page_116_line_053, page_116_line_054, page_116_line_055, page_116_line_056.

## mass_subleading_quadratic

**Source:** PDF p.116, extracted lines 56–56, PDF p.117, extracted lines 3–4.

**Claim:** The β n(n+1)/2 correction is subleading relative to ζ(3)n².

**Inputs:** fixed nonzero β.

**Assessment:** asymptotic_order_misstated. Both have order n²; a small coefficient is not a lower asymptotic order.

**Repair cost:** Describe a small coefficient or provide a different controlled expansion.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_116_line_056, page_117_line_003, page_117_line_004.

## mass_gaussian_factorization

**Source:** PDF p.117, extracted lines 5–8.

**Claim:** A quadratic action expanded at a saddle factorizes into a classical exponential and inverse square-root determinant.

**Inputs:** quadratic saddle; Gaussian measure.

**Assessment:** conditional_gaussian_import. The finite positive Gaussian identity is conditional on its measure; the signed-curl domain and saddle remain unspecified.

**Repair cost:** Define gauge fixing, positivity/contour, zero-mode treatment and measure.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_005, page_117_line_006, page_117_line_007, page_117_line_008.

## mass_linear_assembly

**Source:** PDF p.117, extracted lines 9–28.

**Claim:** Equations (80)-(81) give the stated linear coefficient.

**Inputs:** equations (76)-(77); ℓ=6.

**Assessment:** conditional_algebra. The multiplication follows from the supplied κ, γ and six; their derivation is not supplied by the multiplication.

**Repair cost:** Retain as conditional algebra and track each input.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_009, page_117_line_010, page_117_line_011, page_117_line_012, page_117_line_013, page_117_line_014, page_117_line_015, page_117_line_016, page_117_line_017, page_117_line_018, page_117_line_019, page_117_line_020, page_117_line_021, page_117_line_022, page_117_line_023, page_117_line_024, page_117_line_025, page_117_line_026, page_117_line_027, page_117_line_028.

## mass_linear_decimal

**Source:** PDF p.117, extracted lines 29–38.

**Claim:** The displayed numerical coefficient is approximately 8.5284.

**Inputs:** displayed closed form.

**Assessment:** numerical_replay_pending. No independent numerical replay of these decimal approximations has been recorded.

**Repair cost:** Evaluate with a controlled precision/rounding receipt.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_029, page_117_line_030, page_117_line_031, page_117_line_032, page_117_line_033, page_117_line_034, page_117_line_035, page_117_line_036, page_117_line_037, page_117_line_038.

## mass_sector_universality

**Source:** PDF p.117, extracted lines 39–43.

**Claim:** The same coefficient is universal because framing is a global invariant.

**Inputs:** global framing selection.

**Assessment:** conditional_model_choice. A chosen global framing convention does not prove its selection or the asserted sector decomposition.

**Repair cost:** Prove framing independence or explicitly supply the global choice.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_039, page_117_line_040, page_117_line_041, page_117_line_042, page_117_line_043.

## mass_u1_origin

**Source:** PDF p.117, extracted lines 44–48.

**Claim:** The small mass factor arises from the winding-sector functional determinant.

**Inputs:** winding-sector Gaussian.

**Assessment:** derivation_missing. The operator restriction and determinant-to-mass map are not defined.

**Repair cost:** Specify the domain, determinant and physical observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_044, page_117_line_045, page_117_line_046, page_117_line_047, page_117_line_048.

## mass_action_typing

**Source:** PDF p.117, extracted lines 49–52.

**Claim:** The action A∧⋆BA with B=⋆d acts on coexact one-forms.

**Inputs:** oriented Riemannian three-manifold.

**Assessment:** local_typing_repaired. Its form degree is correct here, repairing an earlier displayed expression; it does not make curl positive.

**Repair cost:** Keep the typed expression and supply domain/sign conventions.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_049, page_117_line_050, page_117_line_051, page_117_line_052.

## mass_inverse_half

**Source:** PDF p.117, extracted lines 52–54.

**Claim:** The quadratic action yields Zn proportional to det(Bn)^(-1/2).

**Inputs:** gauge fixing; positive realization or contour.

**Assessment:** conditional_gaussian_import. This requires an appropriate Gaussian; the half-factor and measure normalization vary between displayed actions.

**Repair cost:** Fix the action normalization and justify the functional integral.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_117_line_052, page_117_line_053, page_117_line_054.

## mass_determinant_ratio

**Source:** PDF p.118, extracted lines 3–17.

**Claim:** The orbit restriction contributes φn=det(Bn|Σn)/det(Bn|S3).

**Inputs:** equation (84).

**Assessment:** domain_and_exponent_missing. Σn is not defined as an operator domain; a Gaussian ratio would use the inverse square root.

**Repair cost:** Define the restrictions and derive the observable exponent.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_003, page_118_line_004, page_118_line_005, page_118_line_006, page_118_line_010, page_118_line_011, page_118_line_015, page_118_line_016, page_118_line_017.

## mass_u1_coupling

**Source:** PDF p.118, extracted lines 18–22.

**Claim:** Orbit-transverse fluctuations are controlled by α from S9.

**Inputs:** Theorem 66.

**Assessment:** later_import_and_bridge_pending. The later theorem and the link from coupling to this fluctuation have not been established here.

**Repair cost:** Read the later derivation and compute this sector covariance.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_018, page_118_line_019, page_118_line_020, page_118_line_021, page_118_line_022.

## mass_transverse_amplitude

**Source:** PDF p.118, extracted lines 23–27.

**Claim:** The orbit-transverse but fiber-directed fluctuation amplitude equals α.

**Inputs:** orbit-restricted form domain; fine-structure coupling.

**Assessment:** amplitude_not_derived. Neither this decomposition nor the amplitude normalization follows from naming α a coupling.

**Repair cost:** Specify the geometric split and normalize the quadratic covariance.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_023, page_118_line_024, page_118_line_025, page_118_line_026, page_118_line_027.

## mass_factor_per_winding

**Source:** PDF p.118, extracted lines 28–32.

**Claim:** One factor α per winding becomes total correction nα/6.

**Inputs:** six framing units.

**Assessment:** multiplication_to_addition_gap. Products of α give α^n; adding a logarithmic correction is another prescription.

**Repair cost:** Derive the logarithm of the determinant with a remainder bound.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_028, page_118_line_029, page_118_line_030, page_118_line_031, page_118_line_032.

## mass_u1_exponential

**Source:** PDF p.118, extracted lines 33–39.

**Claim:** The determinant correction is exp(nα/6).

**Inputs:** uniform per-unit correction.

**Assessment:** unsupported_exponential. The required log determinant evaluation is absent.

**Repair cost:** Compute it or label the factor as supplied.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_033, page_118_line_034, page_118_line_035, page_118_line_036, page_118_line_037, page_118_line_038, page_118_line_039.

## mass_small_alpha

**Source:** PDF p.118, extracted lines 40–41.

**Claim:** The exponential is approximately 1+nα/6.

**Inputs:** small nα/6.

**Assessment:** conditional_taylor_approximation. Valid when nα/6 is small, not uniformly in every winding number.

**Repair cost:** State the parameter range and error bound.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_040, page_118_line_041.

## mass_framing_analogy

**Source:** PDF p.118, extracted lines 42–46.

**Claim:** Analogy with κ proves the same six-unit normalization for φ.

**Inputs:** κ normalization.

**Assessment:** analogy_not_derivation. A matching pattern is not a determinant calculation.

**Repair cost:** Supply the common normalization theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_042, page_118_line_043, page_118_line_044, page_118_line_045, page_118_line_046.

## mass_assembly_program

**Source:** PDF p.118, extracted lines 47–51.

**Claim:** The listed five contributions assemble the mass scalar.

**Inputs:** Gaussian; multiplicity; helicity; Casimir; knot deformation.

**Assessment:** unproved_assembly_program. The list is a program relying on unproved identifications.

**Repair cost:** Keep each obligation and its provenance explicit.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_118_line_047, page_118_line_048, page_118_line_049, page_118_line_050, page_118_line_051.

## mass_geometric_scalar

**Source:** PDF p.119, extracted lines 3–5.

**Claim:** Equation (87) defines the dimensionless scalar.

**Inputs:** listed coefficients.

**Assessment:** supplied_definition. It is a well-formed conditional definition, not a derived spectral mass.

**Repair cost:** Distinguish model definition from theorem.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_003, page_119_line_004, page_119_line_005.

## mass_multiplicity

**Source:** PDF p.119, extracted lines 6–6.

**Claim:** n+1 is the Beltrami multiplicity in a winding sector.

**Inputs:** SU(2) representation.

**Assessment:** multiplicity_not_identified. The full one-form multiplicities and sector weights have not been reconciled.

**Repair cost:** Decompose the actual one-form representation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_006.

## mass_linear_mass

**Source:** PDF p.119, extracted lines 7–8.

**Claim:** exp(an) follows from helicity accumulated per winding.

**Inputs:** equation (81).

**Assessment:** unsupported_mass_factor. The coefficient and determinant-to-mass map remain unproved.

**Repair cost:** Compute the normalized field action and its observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_007, page_119_line_008.

## mass_quadratic_mass

**Source:** PDF p.119, extracted lines 9–10.

**Claim:** exp(-ζ(3)n²) is the lens-space determinant suppression.

**Inputs:** Lemma 6; Nash–O'Connor citation.

**Assessment:** incompatible_spectral_families. The spectral identifications differ; the cutoff series has different exact ratios.

**Repair cost:** Use one justified spectrum and recompute.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_009, page_119_line_010.

## mass_heat_coefficient

**Source:** PDF p.119, extracted lines 11–13.

**Claim:** ζ(5)/(8π⁴) follows from a4 and is universal across shells.

**Inputs:** zeta special value; a4.

**Assessment:** coefficient_not_derived. No heat coefficient is computed; the printed zeta has no shift by minus four.

**Repair cost:** Compute the operator heat expansion and its relation to the global determinant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_011, page_119_line_012, page_119_line_013.

## mass_u1_mass

**Source:** PDF p.119, extracted lines 14–15.

**Claim:** The U(1) mass factor is exp(nα/6).

**Inputs:** equation (85).

**Assessment:** unsupported_mass_factor. Repeats the uncomputed logarithmic determinant and observable bridge.

**Repair cost:** Derive both mappings.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_014, page_119_line_015.

## mass_torsion_mass

**Source:** PDF p.119, extracted lines 16–19.

**Claim:** The listed knot torsions with exponent σ3 supply the mass factor.

**Inputs:** Lemma 7.

**Assessment:** torsion_not_specified. Representation, basis and regularization data are absent.

**Repair cost:** Construct the twisted complex and comparison formula.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_016, page_119_line_017, page_119_line_018, page_119_line_019.

## mass_complete_spectral_info

**Source:** PDF p.119, extracted lines 20–21.

**Claim:** One scalar contains all dimensionless spectral information.

**Inputs:** assembled mass scalar.

**Assessment:** information_loss. A determinant or scalar mass does not in general recover a spectrum.

**Repair cost:** Specify a restricted injective reconstruction or weaken the claim.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_020, page_119_line_021.

## mass_lepton_theorem

**Source:** PDF p.119, extracted lines 22–28.

**Claim:** The unique action yields the three masses in (88).

**Inputs:** Theorem 29; Theorem 51; Lemma 6; Lemma 7.

**Assessment:** theorem_not_established. The assembly depends on failed or unproved determinant, helicity and torsion steps.

**Repair cost:** Present a conditional model until each premise is established.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_022, page_119_line_023, page_119_line_024, page_119_line_025, page_119_line_026, page_119_line_027, page_119_line_028.

## mass_lepton_scale

**Source:** PDF p.119, extracted lines 29–33.

**Claim:** The overall scale is sqrt(2π) v κ^6.

**Inputs:** electroweak v; κ; framing six.

**Assessment:** normalization_not_derived. The sixfold normalization is supplied and later conflicts with electron anchoring.

**Repair cost:** Derive the dimensionful normalization and separate calibration.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_029, page_119_line_030, page_119_line_031, page_119_line_032, page_119_line_033.

## mass_lepton_higher_terms

**Source:** PDF p.119, extracted lines 34–37.

**Claim:** β3, α and σ3 have the stated universal spectral roles.

**Inputs:** a4; Theorem 66; torsion exponent.

**Assessment:** independent_imports_open. The heat coefficient, later α theorem and torsion exponent are separate imports.

**Repair cost:** Compute each factor for the stated operator.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_034, page_119_line_035, page_119_line_036, page_119_line_037.

## mass_lepton_torsion_values

**Source:** PDF p.119, extracted lines 38–40.

**Claim:** The unknot and Hopf torsions are one and trefoil torsion is the displayed fractional power.

**Inputs:** native CS holonomy.

**Assessment:** torsion_values_unproved. The invariant is not fixed by knot names; the trefoil regularization argument fails.

**Repair cost:** Specify representation and nonacyclic normalization.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_038, page_119_line_039, page_119_line_040.

## mass_trefoil_zero

**Source:** PDF p.119, extracted lines 41–43.

**Claim:** The trefoil Alexander polynomial vanishes at exp(iπ/3).

**Inputs:** trefoil Alexander polynomial; chosen holonomy.

**Assessment:** conditional_polynomial_fact. The displayed quadratic has that simple zero; identifying the physical holonomy is separate.

**Repair cost:** Retain the polynomial fact and label holonomy as an input.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_041, page_119_line_042, page_119_line_043.

## mass_dubois_regularization

**Source:** PDF p.119, extracted lines 43–46.

**Claim:** Dubois regularization changes the exponent from 1/2 to 1/n.

**Inputs:** Dubois [154].

**Assessment:** citation_bridge_missing. The cited nonabelian normalized torsion is not identified with this proposed abelian-zero prescription.

**Repair cost:** Provide an applicable theorem with matching twisted complex and bases.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_043, page_119_line_044, page_119_line_045, page_119_line_046.

## mass_root_count

**Source:** PDF p.119, extracted lines 44–46.

**Claim:** At n=3 the quadratic has n−1 other roots.

**Inputs:** Φ6=t²−t+1.

**Assessment:** false_root_count. It has exactly one other root at any chosen root, not two; the general cyclotomic identity is also false.

**Repair cost:** Remove the root count and recompute the regularization.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.trefoil_quadratic_unique_other_root: Actual complex quadratic at any chosen root; physical holonomy identification remains an import.

**Source identities:** page_119_line_044, page_119_line_045, page_119_line_046.

## mass_boundary_scale

**Source:** PDF p.119, extracted lines 46–52.

**Claim:** A complement boundary torus has Clifford radius and shifts the torsion denominator.

**Inputs:** tubular boundary; Clifford metric.

**Assessment:** metric_import_unjustified. Topological torus type does not specify an induced metric or analytic determinant correction.

**Repair cost:** Give the boundary metric/operator and calculate the shift.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_046, page_119_line_047, page_119_line_048, page_119_line_049, page_119_line_050, page_119_line_051, page_119_line_052.

## mass_trefoil_uniqueness

**Source:** PDF p.119, extracted lines 52–54.

**Claim:** The stated value is unique because only the trefoil has a zero at this holonomy.

**Inputs:** three selected orbit types.

**Assessment:** regularization_not_determined. A polynomial zero does not determine the proposed regularized value.

**Repair cost:** Separate zero detection from value derivation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_119_line_052, page_119_line_053, page_119_line_054.

## mass_lepton_proof_routes

**Source:** PDF p.120, extracted lines 3–12.

**Claim:** The action, multiplicity, lens determinant, helicity and torsion results prove the mass formula.

**Inputs:** Theorems 29,36,44; sector lemma; Nash–O'Connor.

**Assessment:** dependency_chain_unproved. This repeats earlier dependencies without repairing their mismatches; three distinct spectra are still conflated.

**Repair cost:** Reprove the chain for one specified operator and observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_120_line_003, page_120_line_004, page_120_line_005, page_120_line_006, page_120_line_007, page_120_line_008, page_120_line_009, page_120_line_010, page_120_line_011, page_120_line_012.

## mass_lepton_normalization_accuracy

**Source:** PDF p.120, extracted lines 13–21.

**Claim:** With only v empirical, the bare normalization reproduces the table digit for digit.

**Inputs:** equation (88); appendix code.

**Assessment:** reproducibility_claim_unverified. The table labels the electron an anchor and appendix strings report residuals and unfinished corrections; no independent replay yet.

**Repair cost:** Publish unrounded evaluated outputs and distinguish calibration.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_120_line_013, page_120_line_014, page_120_line_015, page_120_line_016, page_120_line_017, page_120_line_018, page_120_line_019, page_120_line_020, page_120_line_021.

## mass_quadratic_action_half

**Source:** PDF p.120, extracted lines 22–26.

**Claim:** The action with factor one half decomposes into exactly three Gaussian winding sectors.

**Inputs:** Theorem 45; Gaussian realization.

**Assessment:** sector_truncation_unproved. The form degree is correct but exclusion of all other weights and a positive Gaussian are unproved.

**Repair cost:** Define the decomposition and excluded modes.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_120_line_022, page_120_line_023, page_120_line_024, page_120_line_025, page_120_line_026.

## mass_cutoff_identification

**Source:** PDF p.120, extracted lines 27–30.

**Claim:** Zn equivariance simply removes levels j<n with all remaining multiplicities unchanged.

**Inputs:** lens quotient; positive curl eigenvalues.

**Assessment:** false_or_unproved_sector_identification. This is neither a fixed continuous weight nor cyclic invariance, and differs from the earlier arithmetic progression.

**Repair cost:** Compute representation multiplicities under the actual restriction.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_120_line_027, page_120_line_028, page_120_line_029, page_120_line_030.

## mass_cutoff_series

**Source:** PDF p.120, extracted lines 31–36.

**Claim:** Equation (89) is the Hurwitz-zeta difference for the printed tail.

**Inputs:** printed positive tail.

**Assessment:** conditional_series_identity. The Dirichlet-series identity is correct on Re(s)>3; kernel proof uses equivalent finite subtraction from Riemann zeta.

**Repair cost:** Keep the identity separate from geometric identification.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.cutoffCurlZeta_series: Actual printed tail on Re(s)>3, expressed using Mathlib zeta and finite subtraction; no geometric operator identification.

**Source identities:** page_120_line_031, page_120_line_032, page_120_line_033, page_120_line_034, page_120_line_035, page_120_line_036.

## mass_cutoff_full_branch

**Source:** PDF p.120, extracted lines 37–39.

**Claim:** n=1 includes the full coexact spectrum.

**Inputs:** curl spectrum.

**Assessment:** signed_branch_omitted. It includes the printed positive branch, not the full signed curl spectrum.

**Repair cost:** Specify a positive realization or include both signs and a spectral cut.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_120_line_037, page_120_line_038, page_120_line_039.

## mass_cutoff_constant

**Source:** PDF p.120, extracted lines 39–43.

**Claim:** The derivative has the additional half log(2π) term.

**Inputs:** zeta special values.

**Assessment:** log_term_restored. This restores the term omitted on pp.114 and116; the special ζ′(-2) value remains a written import.

**Repair cost:** Make earlier formulas consistent and record imported special values.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.positiveCurl_logdet_not_truncated: Nonzero logarithmic term for the actual zeta difference; special value at -2 remains written.

**Source identities:** page_120_line_039, page_120_line_040, page_120_line_041, page_120_line_042, page_120_line_043.

## mass_cutoff_derivative

**Source:** PDF p.120, extracted lines 44–49.

**Claim:** The cutoff derivative differs by the finite sum of weighted logarithms.

**Inputs:** equation (89).

**Assessment:** kernel_checked_series_identity. The identity and exact small-n determinant ratios are kernel checked; they do not imply the proposed quadratic suppression.

**Repair cost:** Propagate the actual finite-tail dependence.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.cutoffCurlZeta_derivative: Actual continued printed cutoff function, complex derivative at zero.

GaugeTorusSpectralChecks.cutoff_logdet_two: Exact small-n log differences or exponential ratios for the printed cutoff family; geometric/physical identification remains open.

GaugeTorusSpectralChecks.cutoff_logdet_three: Exact small-n log differences or exponential ratios for the printed cutoff family; geometric/physical identification remains open.

GaugeTorusSpectralChecks.cutoff_determinant_ratio_two: Exact small-n log differences or exponential ratios for the printed cutoff family; geometric/physical identification remains open.

GaugeTorusSpectralChecks.cutoff_determinant_ratio_three: Exact small-n log differences or exponential ratios for the printed cutoff family; geometric/physical identification remains open.

**Source identities:** page_120_line_044, page_120_line_045, page_120_line_046, page_120_line_047, page_120_line_048, page_120_line_049.

## mass_cutoff_quadratic_claim

**Source:** PDF p.121, extracted lines 3–8.

**Claim:** Three routes force ζ(3)n² as the quadratic determinant suppression.

**Inputs:** Hurwitz functional relation; Nash–O'Connor; Cheeger–Müller.

**Assessment:** contradicted_by_printed_series. The actual cutoff log determinant has first difference -n(n+2)log(n+1), incompatible with a quadratic plus bounded remainder.

**Repair cost:** Replace the spectral family or the claimed dependence, with remainder bounds.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.cutoff_logdet_successor: Exact first difference; comparison to a polynomial/asymptotic remainder remains written.

**Source identities:** page_121_line_003, page_121_line_004, page_121_line_005, page_121_line_006, page_121_line_007, page_121_line_008.

## mass_mass_from_pole

**Source:** PDF p.121, extracted lines 9–13.

**Claim:** The Gaussian determinant produces the mass eigenvalue from a propagator pole.

**Inputs:** Theorem 41.

**Assessment:** determinant_to_mass_gap. A determinant value does not determine the pole data or introduce a physical mass parameter.

**Repair cost:** Specify the propagator and prove the observable map.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_121_line_009, page_121_line_010, page_121_line_011, page_121_line_012, page_121_line_013.

## mass_repeated_factors

**Source:** PDF p.121, extracted lines 14–27.

**Claim:** Each mass factor follows from a distinct structural part of the determinant.

**Inputs:** equation (92); prior factor claims.

**Assessment:** unproved_factorization. The six component assertions repeat unproved multiplicity, helicity, cutoff, heat, U(1) and torsion identifications.

**Repair cost:** Supply separate derivations for the specified operator.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_121_line_014, page_121_line_015, page_121_line_016, page_121_line_017, page_121_line_018, page_121_line_019, page_121_line_020, page_121_line_021, page_121_line_022, page_121_line_023, page_121_line_024, page_121_line_025, page_121_line_026, page_121_line_027.

## mass_knot_sector_domain

**Source:** PDF p.121, extracted lines 28–33.

**Claim:** The orbit-compatible form domain inserts knot-complement torsion.

**Inputs:** Theorem 44; orbit compatibility.

**Assessment:** domain_not_defined. Compatibility with a flow is not a defined linear elliptic boundary domain.

**Repair cost:** Define the domain and prove the determinant gluing/comparison law.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_121_line_028, page_121_line_029, page_121_line_030, page_121_line_031, page_121_line_032, page_121_line_033.

## mass_torsion_det_exponent

**Source:** PDF p.121, extracted lines 34–37.

**Claim:** The effective determinant is det(Bn) times τ3^σ3.

**Inputs:** native holonomy; σ3 definition.

**Assessment:** torsion_exponent_unproved. The exponent is supplied; passing from determinant to Gaussian would further multiply it by -1/2.

**Repair cost:** Derive a determinant comparison and the physical observable exponent.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_121_line_034, page_121_line_035, page_121_line_036, page_121_line_037.

## mass_poincare_factor_four

**Source:** PDF p.121, extracted lines 38–40.

**Claim:** Matching form and cycle degree makes σ3 four times σ5 by duality.

**Inputs:** Poincaré duality.

**Assessment:** duality_factor_unproved. Poincaré duality does not alone fix a numerical determinant coupling.

**Repair cost:** Write the pairing, coefficient system and contraction calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_121_line_038, page_121_line_039, page_121_line_040.

## mass_torsion_table

**Source:** PDF p.122, extracted lines 3–7.

**Claim:** Equation (95) gives the three regularized torsion values.

**Inputs:** native holonomy; equation (95).

**Assessment:** torsion_values_unproved. This repeats values whose coefficient systems and regularization have not been justified.

**Repair cost:** Compute the specified twisted invariants.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_003, page_122_line_004, page_122_line_005, page_122_line_006, page_122_line_007.

## mass_table_evaluation

**Source:** PDF p.122, extracted lines 8–10.

**Claim:** The displayed lepton table is an evaluation of (88).

**Inputs:** equation (88).

**Assessment:** numerical_replay_pending. No independent numerical replay yet; the appendix reports unfinished and inconsistent residual summaries.

**Repair cost:** Evaluate the formula with source-bound unrounded output.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_008, page_122_line_009, page_122_line_010.

## mass_electron_anchor

**Source:** PDF p.122, extracted lines 11–11.

**Claim:** The electron matches exactly as an anchor.

**Inputs:** electron measurement.

**Assessment:** calibration_not_prediction. An empirical anchor is calibration and conflicts with the single-input claim unless explicitly accounted for.

**Repair cost:** Separate anchored and unanchored predictions and count inputs.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_011.

## mass_muon_pdg

**Source:** PDF p.122, extracted lines 12–12.

**Claim:** The printed muon mass agrees at the stated small deviation.

**Inputs:** printed 105.661; PDG 2024 105.6583755 ±0.0000023.

**Assessment:** experimental_error_agreement_false. Its rounding interval exceeds the 2024 reported mean by more than 900 experimental error units; this contradicts the earlier error-bar claim.

**Repair cost:** Use the cited mean/error and report discrepancy with any theory uncertainty separately.

**Formal scope:** Includes a successful kernel-checked witness; see its stated scope and the current receipt.

GaugeTorusSpectralChecks.printed_muon_outside_reported_error: Exact real inequality over the whole displayed rounding interval; experimental inputs supplied and no theory-error model assumed.

**Source identities:** page_122_line_012.

## mass_tau_pdg

**Source:** PDF p.122, extracted lines 13–13.

**Claim:** The tau comparison uses the PDG central value 1776.86.

**Inputs:** PDG [197].

**Assessment:** comparison_edition_mismatch. The cited 2024 listing gives 1776.93 ±0.09; the displayed prediction remains compatible but the central-value agreement is overstated.

**Repair cost:** Use the correct edition and unrounded values.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_013.

## mass_boson_theorem

**Source:** PDF p.122, extracted lines 15–28.

**Claim:** Equation (96) follows from torsion modes and a Coxeter plus spectral-density scale.

**Inputs:** v; SU(2)k; α; mode count.

**Assessment:** theorem_not_established. The physical mass map and boundary determinant are not constructed; numerical factors are supplied.

**Repair cost:** Define the boundary theory and derive the observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_015, page_122_line_016, page_122_line_017, page_122_line_018, page_122_line_019, page_122_line_020, page_122_line_021, page_122_line_022, page_122_line_023, page_122_line_024, page_122_line_025, page_122_line_026, page_122_line_027, page_122_line_028.

## mass_closed_to_complement

**Source:** PDF p.122, extracted lines 29–32.

**Claim:** The closed-S3 Chern–Simons partition function gives the knot-complement scale.

**Inputs:** Theorem 44; closed-S3 partition function.

**Assessment:** boundary_theory_missing. A torus boundary requires a state or specified boundary data; the closed scalar cannot be transferred silently.

**Repair cost:** Specify gluing, states and normalization.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_029, page_122_line_030, page_122_line_031, page_122_line_032.

## mass_coxeter_suppression

**Source:** PDF p.122, extracted lines 32–35.

**Claim:** The dual Coxeter number and base area yield the electromagnetic exponential.

**Inputs:** h∨=2; base area.

**Assessment:** spectral_coefficients_unproved. Neither a determinant coefficient per generator nor the boundary density is computed.

**Repair cost:** Compute the actual heat kernel and multiplicities.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_032, page_122_line_033, page_122_line_034, page_122_line_035.

## mass_boson_degeneracy_twist

**Source:** PDF p.122, extracted lines 35–36.

**Claim:** The n+1 multiplicity and exp(nα/6) are inherited unchanged.

**Inputs:** lepton sector.

**Assessment:** imported_unproved_factors. The earlier degeneracy and transverse determinant derivations remain missing.

**Repair cost:** Derive both for the boundary operator.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_035, page_122_line_036.

## mass_wilson_torsion_factors

**Source:** PDF p.122, extracted lines 37–42.

**Claim:** The three TB factors are Wilson-loop invariants, with trefoil torsion 2/3.

**Inputs:** CS Wilson loops; trefoil torsion.

**Assessment:** invariants_conflated. Classical characters, modular matrix entries and torsion require distinct definitions and a comparison.

**Repair cost:** Choose representations, framing and a common normalization.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_037, page_122_line_038, page_122_line_039, page_122_line_040, page_122_line_041, page_122_line_042.

## mass_boson_dressing

**Source:** PDF p.122, extracted lines 42–43.

**Claim:** The boundary spectral determinant gives aB and ζB.

**Inputs:** knot-complement determinant.

**Assessment:** dressing_not_derived. No spectrum or determinant expansion produces those coefficients.

**Repair cost:** Compute them or state them as model parameters.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_042, page_122_line_043.

## mass_w_factor

**Source:** PDF p.122, extracted lines 44–58.

**Claim:** Equation (97) defines the W correction.

**Inputs:** r=8; aB; ζB.

**Assessment:** supplied_formula. Conditional evaluation of supplied coefficients; no independent numerical replay.

**Repair cost:** Verify the formula and distinguish its definition from derivation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_044, page_122_line_045, page_122_line_046, page_122_line_047, page_122_line_048, page_122_line_050, page_122_line_051, page_122_line_052, page_122_line_053, page_122_line_054, page_122_line_055, page_122_line_056, page_122_line_057, page_122_line_058.

## mass_z_shift

**Source:** PDF p.122, extracted lines 59–62.

**Claim:** Replacing r by r+√3α/(2π) gives the Z modular factor.

**Inputs:** modular S matrix.

**Assessment:** level_interpretation_missing. The shifted value is noninteger and is not an ordinary integer-level SU(2) CS theory.

**Repair cost:** Define an effective continuation and justify its use.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_059, page_122_line_060, page_122_line_061, page_122_line_062.

## mass_h_factor

**Source:** PDF p.122, extracted lines 63–73.

**Claim:** Equation (99) defines the Higgs correction.

**Inputs:** trefoil factor; aB; ζB.

**Assessment:** supplied_formula. The arithmetic combines the supplied 2/3 and exponential coefficients; their spectral identification is missing.

**Repair cost:** Derive the operator correction and invariant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_122_line_063, page_122_line_065, page_122_line_066, page_122_line_067, page_122_line_068, page_122_line_069, page_122_line_070, page_122_line_071, page_122_line_072, page_122_line_073.

## mass_boson_comparison

**Source:** PDF p.123, extracted lines 3–9.

**Claim:** All boson predictions are within error and combined χ² is 0.066.

**Inputs:** Table 6; PDG [197].

**Assessment:** unrounded_evidence_required. Rounded inputs do not exactly reproduce every pull; unrounded values could explain the small discrepancy. Formula replay is still pending.

**Repair cost:** Save unrounded formula outputs, references and pull calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_003, page_123_line_004, page_123_line_005, page_123_line_006, page_123_line_007, page_123_line_008, page_123_line_009.

## mass_weak_angle_definition

**Source:** PDF p.123, extracted lines 10–13.

**Claim:** The weak mixing angle is g′²/(g²+g′²) for the electroweak bundle.

**Inputs:** electroweak normalization.

**Assessment:** conditional_gauge_definition. The relation is conditional on generator, kinetic and unit conventions; the bundle alone does not fix them.

**Repair cost:** State the convention and independent inputs.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_010, page_123_line_011, page_123_line_012, page_123_line_013.

## mass_gauss_bonnet

**Source:** PDF p.123, extracted lines 14–16.

**Claim:** The total Gaussian curvature of CP1 is 4π.

**Inputs:** CP1 sphere; Gauss–Bonnet.

**Assessment:** standard_mathematical_import. The standard Gauss–Bonnet import is valid for the sphere; it does not determine gauge kinetic coefficients.

**Repair cost:** Keep the theorem separate from the coupling identification.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_014, page_123_line_015, page_123_line_016.

## mass_angle_from_generators

**Source:** PDF p.123, extracted lines 17–26.

**Claim:** The coupling ratio is the generator count divided by total base curvature.

**Inputs:** dim SU(2)=3; curvature integral.

**Assessment:** coupling_ratio_not_derived. No map from the gauge-algebra metric and kinetic coefficients to this ratio is given.

**Repair cost:** Derive the action normalization instead of identifying unrelated normalizations.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_017, page_123_line_018, page_123_line_019, page_123_line_020, page_123_line_021, page_123_line_022, page_123_line_023, page_123_line_024, page_123_line_025, page_123_line_026.

## mass_low_energy_angle

**Source:** PDF p.123, extracted lines 27–30.

**Claim:** The geometric angle agrees with PDG low-energy value within 0.4 errors.

**Inputs:** PDG low-energy angle.

**Assessment:** comparison_conventions_missing. The cited 2024 review gives different scheme-specific values/errors; the derivation remains absent.

**Repair cost:** State edition and scheme and use the corresponding uncertainty.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_027, page_123_line_028, page_123_line_029, page_123_line_030.

## mass_discrete_uv

**Source:** PDF p.123, extracted lines 31–35.

**Claim:** The spectral correction is finite because shell spectra are discrete.

**Inputs:** compact-shell spectrum.

**Assessment:** discreteness_not_uv_finiteness. An infinite discrete spectrum may still yield divergent sums.

**Repair cost:** Provide the spectral sum and convergence/regularization proof.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_031, page_123_line_032, page_123_line_033, page_123_line_034, page_123_line_035.

## mass_angle_residual

**Source:** PDF p.123, extracted lines 35–38.

**Claim:** The observed Z-scale shift is a calculated spectral correction.

**Inputs:** PDG Z-scale angle.

**Assessment:** residual_not_calculation. Subtracting the proposed bare number from the observed value gives a residual, not a prediction.

**Repair cost:** Compute Δspec independently with a stated scheme.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_035, page_123_line_036, page_123_line_037, page_123_line_038.

## mass_onshell_angle

**Source:** PDF p.123, extracted lines 39–40.

**Claim:** The predicted boson ratio matches the cited on-shell angle to 6e-6.

**Inputs:** predicted W and Z.

**Assessment:** comparison_verification_pending. The quoted value differs from the 2024 review and the boson formula has not been independently replayed.

**Repair cost:** Specify data edition, scheme and unrounded mass inputs.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_039, page_123_line_040.

## mass_couplings_unique

**Source:** PDF p.123, extracted lines 41–44.

**Claim:** Bundle nontriviality, α and the geometric angle fix all three couplings.

**Inputs:** Theorem 66; equation (100).

**Assessment:** uniqueness_not_established. The geometric angle is not derived and the strong-sector kinetic normalization is independent of Chern periods.

**Repair cost:** Specify and derive kinetic coefficients and extension maps.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_041, page_123_line_042, page_123_line_043, page_123_line_044.

## mass_trivial_flat

**Source:** PDF p.123, extracted lines 45–46.

**Claim:** A trivial bundle has F=0 and zero coupling.

**Inputs:** trivial U(1) bundle.

**Assessment:** false_trivial_implies_flat. A=i sin(x)dy on the trivial U(1) bundle on T2 has nonzero F=i cos(x)dx∧dy and zero Chern period.

**Repair cost:** Remove the implication; distinguish bundle class, connection and action coefficient.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_045, page_123_line_046.

## mass_period_fixes_coupling

**Source:** PDF p.123, extracted lines 46–50.

**Claim:** Quantizing a curvature period fixes every gauge coupling.

**Inputs:** c1=1.

**Assessment:** period_not_kinetic_normalization. The coefficient of a positive kinetic term can vary without changing the period or bundle.

**Repair cost:** Supply an independent normalization principle.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_123_line_046, page_123_line_047, page_123_line_048, page_123_line_049, page_123_line_050.

## mass_em_units

**Source:** PDF p.124, extracted lines 3–4.

**Claim:** The SI electromagnetic coupling follows from α derived on S9.

**Inputs:** Corollary 20; Theorem 66.

**Assessment:** conditional_units_and_later_import. The later α theorem is unreviewed here; subsequent dimensionless formulas require natural-unit conventions.

**Repair cost:** Track the later import and specify unit conversion.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_003, page_124_line_004.

## mass_weak_coupling

**Source:** PDF p.124, extracted lines 5–13.

**Claim:** The chosen angle gives g=4π sqrt(α/3).

**Inputs:** e²=4πα; sin²θ=3/(4π).

**Assessment:** conditional_algebra. The algebra follows under natural units, but the angle is supplied rather than proved.

**Repair cost:** Keep conditional algebra and identify its normalization premise.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_005, page_124_line_006, page_124_line_007, page_124_line_008, page_124_line_009, page_124_line_010, page_124_line_011, page_124_line_012, page_124_line_013.

## mass_weak_offset

**Source:** PDF p.124, extracted lines 14–16.

**Claim:** The difference from PDG g is a 5% finite spectral correction.

**Inputs:** PDG coupling; bare model.

**Assessment:** residual_not_calculation. A numerical offset is not a calculated mode correction.

**Repair cost:** Specify scale/scheme and compute the correction independently.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_014, page_124_line_015, page_124_line_016.

## mass_hypercharge_coupling

**Source:** PDF p.124, extracted lines 17–22.

**Claim:** Equation (102) fixes the hypercharge coupling.

**Inputs:** g′=e/cosθ.

**Assessment:** conditional_algebra. Conditional algebra from a supplied mixing angle; decimal replay is pending.

**Repair cost:** State the convention and verify the evaluated number.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_017, page_124_line_018, page_124_line_019, page_124_line_020, page_124_line_021, page_124_line_022.

## mass_hypercharge_offset

**Source:** PDF p.124, extracted lines 23–23.

**Claim:** The 3% difference is a finite spectral correction.

**Inputs:** PDG g′.

**Assessment:** residual_not_calculation. No spectral sum is given.

**Repair cost:** Calculate the correction independently of the measured target.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_023.

## mass_strong_kinetic

**Source:** PDF p.124, extracted lines 24–30.

**Claim:** The S5 gauge kinetic coefficient is fixed by contact normalization.

**Inputs:** S5 action.

**Assessment:** kinetic_parameter_unfixed. Writing an action with coefficient 1/gs² does not determine that coefficient.

**Repair cost:** Derive the coefficient from specified fields and inner products.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_024, page_124_line_025, page_124_line_026, page_124_line_027, page_124_line_028, page_124_line_029, page_124_line_030.

## mass_second_chern

**Source:** PDF p.124, extracted lines 31–35.

**Claim:** U(1) completeness forces SU(3) second Chern number one.

**Inputs:** shell inclusion.

**Assessment:** characteristic_class_bridge_missing. No extension map or characteristic-class calculation is supplied.

**Repair cost:** Construct the SU(3) bundle and compute c2.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_031, page_124_line_032, page_124_line_033, page_124_line_034, page_124_line_035.

## mass_strong_formula

**Source:** PDF p.124, extracted lines 36–39.

**Claim:** Generator and contact-volume ratios give αsgeom.

**Inputs:** contact normalizations; generator ratio.

**Assessment:** supplied_coupling_formula. With the stated N3,N5 the prefactor is 4/(3π); αeff is undefined quantitatively and the formula is not derived.

**Repair cost:** Define αeff and prove the kinetic normalization formula.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_036, page_124_line_037, page_124_line_038, page_124_line_039.

## mass_strong_scale_dependence

**Source:** PDF p.124, extracted lines 39–41.

**Claim:** The discrete S5 spectrum produces asymptotic-freedom-like behavior.

**Inputs:** S5 spectrum.

**Assessment:** scale_behavior_unproved. No mode sum, monotonicity proof or renormalization scheme is supplied.

**Repair cost:** Compute the scale-dependent observable.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_039, page_124_line_040, page_124_line_041.

## mass_no_rg

**Source:** PDF p.124, extracted lines 42–46.

**Claim:** UV finiteness implies couplings do not run in the usual RG sense.

**Inputs:** Theorem 74.

**Assessment:** implication_unproved. Finiteness alone does not exclude scale dependence or RG descriptions; the later UV theorem is unread here.

**Repair cost:** State the effective coupling definition and prove its scale law.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_042, page_124_line_043, page_124_line_044, page_124_line_045, page_124_line_046.

## mass_strong_near_one

**Source:** PDF p.124, extracted lines 47–49.

**Claim:** The same mechanism reduces αs from about one to 0.118.

**Inputs:** equation (103); spectral polarization.

**Assessment:** numerical_mechanism_unproved. Equation (103) requires αeff near 3π/4 for a value near one; neither it nor the large correction is computed.

**Repair cost:** Provide both endpoint calculations without fitting their difference.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_047, page_124_line_048, page_124_line_049.

## mass_scale_repetition

**Source:** PDF p.124, extracted lines 50–57.

**Claim:** Boson and lepton scales both follow from v and their spectral constructions.

**Inputs:** v; closed-S3 partition; κ^6.

**Assessment:** physical_normalization_unproved. These are repeated unproved determinant-to-mass normalizations.

**Repair cost:** Derive each normalization with common unit conventions.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_124_line_050, page_124_line_051, page_124_line_052, page_124_line_053, page_124_line_054, page_124_line_055, page_124_line_056, page_124_line_057.

## mass_closed_cs_scale

**Source:** PDF p.125, extracted lines 3–9.

**Claim:** The closed-S3 partition function sets the complement mass scale and gives 47112 MeV.

**Inputs:** SU(2)k closed partition; v.

**Assessment:** physical_bridge_missing. The closed invariant is a separate imported formula; the complement-to-mass bridge and numerical replay are missing.

**Repair cost:** Specify boundary theory and observable, then evaluate.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_003, page_125_line_004, page_125_line_005, page_125_line_006, page_125_line_007, page_125_line_008, page_125_line_009.

## mass_charged_generators

**Source:** PDF p.125, extracted lines 9–11.

**Claim:** Each charged SU(2) generator contributes -α to the determinant.

**Inputs:** h∨=2.

**Assessment:** coefficient_not_derived. The Coxeter number is two, but this does not derive a spectral contribution per generator.

**Repair cost:** Compute the actual operator determinant.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_009, page_125_line_010, page_125_line_011.

## mass_density_factor

**Source:** PDF p.125, extracted lines 12–15.

**Claim:** The correction 1/(4π) occurs per Coxeter generator.

**Inputs:** two generators; base area.

**Assessment:** factor_count_inconsistent. With two generators this wording gives twice the displayed correction; no boundary heat kernel is supplied.

**Repair cost:** Resolve the multiplicity and calculate the boundary contribution.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_012, page_125_line_013, page_125_line_014, page_125_line_015.

## mass_boson_scale_accuracy

**Source:** PDF p.125, extracted lines 16–17.

**Claim:** ΛB=46403 regenerates all three boson masses within experimental error.

**Inputs:** equation (96).

**Assessment:** numerical_replay_pending. The asserted formula-to-table replay has not been independently established.

**Repair cost:** Supply evaluated unrounded predictions and comparison receipt.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_016, page_125_line_017.

## mass_branched_degeneracy

**Source:** PDF p.125, extracted lines 18–20.

**Claim:** n+1 is the branched-cover mode degeneracy and the twist is unchanged.

**Inputs:** branched cover; lepton twist.

**Assessment:** domain_and_multiplicity_unproved. This adds another domain description without deriving its multiplicities or transverse determinant.

**Repair cost:** Define the cover and compute the operator representation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_018, page_125_line_019, page_125_line_020.

## mass_unified_character

**Source:** PDF p.125, extracted lines 21–23.

**Claim:** All TB are instances of a common normalized sine character.

**Inputs:** normalized character form.

**Assessment:** common_formula_not_common_invariant. A formal common expression does not establish common topological definitions.

**Repair cost:** Define qn, θn and the invariant uniformly.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_021, page_125_line_022, page_125_line_023.

## mass_w_character

**Source:** PDF p.125, extracted lines 24–26.

**Claim:** The unshifted k holonomy gives W factor sqrt(3)/2.

**Inputs:** chosen θ=π/k; fundamental representation.

**Assessment:** conditional_trigonometry. The trig identity holds at k=6; the quantum Wilson-loop normalization and holonomy require derivation.

**Repair cost:** Distinguish classical character and quantum invariant conventions.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_024, page_125_line_025, page_125_line_026.

## mass_z_s_matrix

**Source:** PDF p.125, extracted lines 27–31.

**Claim:** The Hopf-link factor is the normalized modular-matrix ratio at k+2.

**Inputs:** SU(2)k S matrix; spin-half labels.

**Assessment:** conditional_quantum_import. The standard matrix ratio is conditional on labels and normalization; using another level convention for other rows needs justification.

**Repair cost:** Give a consistent boundary-state and representation calculation.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_027, page_125_line_028, page_125_line_029, page_125_line_030, page_125_line_031.

## mass_h_character_torsion

**Source:** PDF p.125, extracted lines 32–34.

**Claim:** The trefoil Reidemeister torsion equals the normalized character 2/3.

**Inputs:** trefoil; chosen θ=π/k.

**Assessment:** torsion_character_identification_missing. No theorem identifies these invariants; it differs from the separately proposed lepton torsion.

**Repair cost:** Supply an invariant comparison with coefficient and basis data.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_032, page_125_line_033, page_125_line_034.

## mass_statistics_sign

**Source:** PDF p.125, extracted lines 35–38.

**Claim:** Bosonic labels reverse the determinant sign relative to the lepton case.

**Inputs:** boson/fermion distinction.

**Assessment:** statistics_not_encoded. The preceding lepton calculation also used an ordinary one-form Gaussian; Grassmann statistics were not introduced.

**Repair cost:** Define integration variables and derive their determinants.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_035, page_125_line_036, page_125_line_037, page_125_line_038.

## mass_boson_coefficients

**Source:** PDF p.125, extracted lines 39–39.

**Claim:** The displayed aB and ζB are the boundary determinant corrections.

**Inputs:** complement determinant.

**Assessment:** coefficients_unproved. No eigenvalue or heat-coefficient computation supplies these constants.

**Repair cost:** Calculate the correction and its remainder or label it as supplied.

**Formal scope:** Written assessment; full claim formalization pending.

**Source identities:** page_125_line_039.

