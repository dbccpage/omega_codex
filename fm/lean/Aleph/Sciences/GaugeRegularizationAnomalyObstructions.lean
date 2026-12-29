import Mathlib
import AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeDarkSectorObstructions

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeRegularizationAnomalyObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: 891b3646072cb0ff94717c7415e24a50c423f4bc0daf6261293957411a94c7a1
-/

/-!
Conditional checks and counterexamples for manuscript pp.196-205.
The Cartesian div-curl implementation is reused. Radial operators below are the
standard one-variable cylindrical/spherical reductions, not a formal spacetime
construction. Sphere integrals use actual real integrals; identifying the global
one-form (t/2)(x dy-y dx) and its curvature with these coordinate integrands is a
written differential-geometric bridge. Spectral sequences are the printed or
cited assignments, not a newly constructed geometric operator. Matrix, anomaly
coefficient, measure and normalization examples refute the stated general
inferences; they do not certify the manuscript's physical field content.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology Interval Matrix
namespace GaugeRegularizationAnomalyObstructions

theorem constant_coefficient_curl_source_zero
    (Ω : GaugeDarkSectorObstructions.V → GaugeDarkSectorObstructions.V)
    (x : GaugeDarkSectorObstructions.V) (hΩ : ContDiffAt ℝ 2 Ω x) (κ : ℝ) :
    κ ^ 2 * GaugeDarkSectorObstructions.divCurlExpansion Ω x = 0 := by
  rw [GaugeDarkSectorObstructions.divCurl_coordinate_expansion_zero Ω x hΩ, mul_zero]

theorem static_source_cannot_equal_positive_density
    (Ω : GaugeDarkSectorObstructions.V → GaugeDarkSectorObstructions.V)
    (x : GaugeDarkSectorObstructions.V) (hΩ : ContDiffAt ℝ 2 Ω x)
    (κ v G r : ℝ) (hv : v ≠ 0) (hG : 0 < G) (hr : r ≠ 0) :
    κ ^ 2 * GaugeDarkSectorObstructions.divCurlExpansion Ω x ≠
      v ^ 2 / (4 * Real.pi * G * r ^ 2) := by
  rw [constant_coefficient_curl_source_zero Ω x hΩ κ]
  exact ne_of_lt (div_pos (sq_pos_of_ne_zero hv) (by positivity))

def radialPotential (a r₀ r : ℝ) : ℝ := a * (Real.log r - Real.log r₀)

theorem radialPotential_eq_quotient (a r₀ r : ℝ) (hr₀ : r₀ ≠ 0) (hr : r ≠ 0) :
    radialPotential a r₀ r = a * Real.log (r / r₀) := by
  rw [Real.log_div hr hr₀]
  rfl

theorem radialPotential_derivative (a r₀ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (radialPotential a r₀) (a / r) r := by
  unfold radialPotential
  convert ((Real.hasDerivAt_log hr).sub_const (Real.log r₀)).const_mul a using 1
  simp [div_eq_mul_inv]

theorem radialPotential_second_derivative (a r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => a / s) (-a / r ^ 2) r := by
  convert (hasDerivAt_const r a).div (hasDerivAt_id r) hr using 1 <;>
    first | rfl | simp

def radialLaplacian (d : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + ((d : ℝ) - 1) / r * deriv f r

theorem radialPotential_deriv_function (a r₀ : ℝ) :
    deriv (radialPotential a r₀) = fun r => a / r := by
  funext r
  unfold radialPotential
  rw [deriv_const_mul_field, deriv_sub_const, Real.deriv_log]
  rfl

theorem cylindrical_log_laplacian (a r₀ r : ℝ) (hr : r ≠ 0) :
    radialLaplacian 2 (radialPotential a r₀) r = 0 := by
  unfold radialLaplacian
  rw [radialPotential_deriv_function a r₀, (radialPotential_second_derivative a r hr).deriv]
  norm_num
  field_simp
  ring

theorem spherical_log_laplacian (a r₀ r : ℝ) (hr : r ≠ 0) :
    radialLaplacian 3 (radialPotential a r₀) r = a / r ^ 2 := by
  unfold radialLaplacian
  rw [radialPotential_deriv_function a r₀, (radialPotential_second_derivative a r hr).deriv]
  norm_num
  field_simp
  ring

theorem logarithmic_circular_speed (v r₀ r : ℝ) (hr : r ≠ 0) :
    Real.sqrt (r * deriv (radialPotential (v ^ 2) r₀) r) = |v| := by
  rw [(radialPotential_derivative (v ^ 2) r₀ r hr).deriv]
  have h : r * (v ^ 2 / r) = v ^ 2 := by field_simp
  rw [h, Real.sqrt_sq_eq_abs]

theorem source_density_normalization_condition (a G r : ℝ)
    (ha : a ≠ 0) (hG : G ≠ 0) (hr : r ≠ 0)
    (h : a / r ^ 2 = a / (4 * Real.pi * G * r ^ 2)) :
    4 * Real.pi * G = 1 := by
  field_simp at h
  exact h

theorem negative_flux_not_positive_speed (G κ : ℝ) (hG : 0 < G) (hκ : κ ≠ 0) :
    4 * Real.pi * G * κ ^ 2 * (-1) < 0 := by
  have : 0 < 4 * Real.pi * G * κ ^ 2 := by positivity
  linarith

theorem mass_matching_with_linear_core (A C G n : ℝ) (hA : A ≠ 0) (hG : G ≠ 0) :
    (A * n) * (C * n) / G = C / (A * G) * (A * n) ^ 2 := by
  field_simp

theorem quadratic_core_gives_sixth_power (n : ℝ) :
    n * n ^ 2 = n ^ 3 := by ring

theorem core_correlation_counterexample :
    (4 : ℚ) * 4 ^ 2 / (1 * 1 ^ 2) = 64 ∧
      (2 : ℚ) ^ 4 = 16 ∧ (2 : ℚ) ^ 6 = 64 := by norm_num

def sphereGreenTerm (n : ℕ) : ℝ :=
  (2 * (n + 1) + 1) / ((n + 1) * (n + 2))

theorem sphereGreenTerm_partial_fractions (n : ℕ) :
    sphereGreenTerm n = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2) := by
  unfold sphereGreenTerm
  field_simp
  ring

theorem sphere_green_trace_not_summable : ¬ Summable sphereGreenTerm := by
  intro hs
  have hlo : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
    intro n
    rw [sphereGreenTerm_partial_fractions]
    exact le_add_of_nonneg_right (by positivity)
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).mp (by simpa using hlo)

theorem abstract_sector_tower_sum :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  rw [hasSum_zeta_two.tsum_eq] at h
  simpa using h

theorem zeta_coefficient_cancellation (z : ℝ) :
    z / (4 * Real.pi ^ 2) * (Real.pi ^ 2 / 6) = z / 24 := by
  field_simp
  ring

theorem shifted_CS_sine_factor_not_one (k : ℕ) :
    Real.sin (Real.pi / (k + 2)) / (Real.pi / (k + 2)) < 1 := by
  have hp : 0 < Real.pi / ((k : ℝ) + 2) := by positivity
  exact (div_lt_one hp).mpr (Real.sin_lt hp)

theorem quoted_Hubble_standardized_offsets :
    ((68.5 : ℚ) - 67.4) / 0.5 = 2.2 ∧ ((73 : ℚ) - 68.5) / 1 = 4.5 := by
  norm_num

theorem quoted_Lambda_standardized_offset :
    ((2.94 : ℚ) - 2.85) / (0.019 * 2.85) = 600 / 361 := by norm_num

theorem sphere_area_integral :
    2 * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 4 * Real.pi := by
  rw [integral_sin]
  simp
  ring

theorem printed_area_normalization_false :
    2 * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) ≠ 2 * Real.pi := by
  rw [sphere_area_integral]
  nlinarith [Real.pi_pos]

def sphereFlux (t : ℝ) : ℝ :=
  2 * Real.pi * t * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ)

def sphereEnergy (t : ℝ) : ℝ :=
  2 * Real.pi * t ^ 2 * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ ^ 2)

theorem sphere_exact_curvature_flux (t : ℝ) : sphereFlux t = 0 := by
  simp [sphereFlux, integral_sin_mul_cos₁]

theorem sphere_curvature_energy (t : ℝ) : sphereEnergy t = 4 * Real.pi * t ^ 2 / 3 := by
  simp [sphereEnergy]
  ring

theorem fixed_zero_flux_different_energy :
    sphereFlux 1 = sphereFlux 2 ∧ sphereEnergy 1 ≠ sphereEnergy 2 := by
  constructor
  · simp [sphere_exact_curvature_flux]
  · rw [sphere_curvature_energy, sphere_curvature_energy]
    nlinarith [Real.pi_pos]

def polynomialBlowup (t : ℝ) : ℝ := 1 / (1 - t)

theorem polynomial_blowup_derivative (t : ℝ) (ht : t ≠ 1) :
    HasDerivAt polynomialBlowup (polynomialBlowup t ^ 2) t := by
  unfold polynomialBlowup
  convert ((hasDerivAt_id t).const_sub 1).inv
    (by simpa [sub_eq_zero] using ht.symm) using 1 <;> simp [one_div]
  rfl


theorem polynomial_blowup_sequence (n : ℕ) :
    polynomialBlowup (1 - 1 / ((n : ℝ) + 1)) = (n : ℝ) + 1 := by
  unfold polynomialBlowup
  field_simp
  ring

theorem polynomial_blowup_times_before_one (n : ℕ) :
    1 - 1 / ((n : ℝ) + 1) < 1 := by
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem hermitian_identity_without_negative_partner :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1] = ![1]) ∧
    ∀ v : Fin 1 → ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = (-1 : ℝ) • v → v = 0 := by
  refine ⟨Matrix.isHermitian_one, by simp, ?_⟩
  intro v hv
  simp only [Matrix.one_mulVec, neg_smul, one_smul] at hv
  ext i
  have h := congrFun hv i
  simp only [Pi.neg_apply] at h
  simpa using (show v i = 0 by linarith)

theorem quadratic_trace_cancels_but_cubic_doubles (q : ℝ) :
    q ^ 2 - (-q) ^ 2 = 0 ∧ q ^ 3 - (-q) ^ 3 = 2 * q ^ 3 := by
  constructor <;> ring

theorem charged_conjugate_chirality_pair_anomalous :
    (1 : ℚ) ^ 2 - (-1) ^ 2 = 0 ∧ (1 : ℚ) ^ 3 - (-1) ^ 3 = 2 := by norm_num

theorem supplied_generation_doublets_even (g : ℕ) : Even ((3 + 1) * g) := by
  exact ⟨2 * g, by omega⟩

theorem polynomial_Chern_cube_nonzero : (Polynomial.X : Polynomial ℤ) ^ 3 ≠ 0 :=
  pow_ne_zero _ Polynomial.X_ne_zero

theorem imaginary_action_exponential (η : ℝ) :
    Complex.exp (Complex.I * (Complex.I * Real.pi * η)) =
      (Real.exp (-Real.pi * η) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    Complex.I * (Complex.I * (Real.pi : ℂ) * (η : ℂ)) =
      (Complex.I * Complex.I) * (Real.pi : ℂ) * (η : ℂ) := by ring
    _ = -(Real.pi : ℂ) * (η : ℂ) := by rw [Complex.I_mul_I]; ring

theorem imaginary_action_not_unit_phase :
    Complex.exp (Complex.I * (Complex.I * Real.pi * (2 * Real.pi))) ≠ 1 := by
  have hscale := imaginary_action_exponential (2 * Real.pi)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hscale
  rw [hscale]
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hr
  have he : Real.exp (-Real.pi * (2 * Real.pi)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  linarith

theorem real_integral_action_has_unit_phase (m : ℤ) :
    Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I m

theorem incompatible_finite_marginals :
    Measure.map (fun p : ℝ × ℝ => p.1) (Measure.dirac (1, 1)) ≠
      (Measure.dirac (0 : ℝ)) := by
  rw [Measure.map_dirac' measurable_fst]
  intro h
  have hm := congrArg (fun μ : Measure ℝ => μ {0}) h
  norm_num at hm

theorem unnormalized_constant_observable :
    (∑ _i : Fin 2, (1 : ℝ)) = 2 ∧ (∑ _i : Fin 2, (1 : ℝ)) ≠ 1 := by
  norm_num

theorem normalized_constant_observable (w : Fin 2 → ℝ) (hw : ∑ i, w i ≠ 0) :
    (∑ i, (1 : ℝ) * w i) / (∑ i, w i) = 1 := by
  simp only [one_mul]
  exact div_self hw

theorem no_uniform_denominator_for_all_reciprocals :
    ¬ ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, n + 1 ∣ D := by
  rintro ⟨D, hD, hall⟩
  have := Nat.le_of_dvd hD (hall D)
  omega

end GaugeRegularizationAnomalyObstructions

#print axioms GaugeRegularizationAnomalyObstructions.constant_coefficient_curl_source_zero
#print axioms GaugeRegularizationAnomalyObstructions.static_source_cannot_equal_positive_density
#print axioms GaugeRegularizationAnomalyObstructions.radialPotential_eq_quotient
#print axioms GaugeRegularizationAnomalyObstructions.radialPotential_derivative
#print axioms GaugeRegularizationAnomalyObstructions.radialPotential_second_derivative
#print axioms GaugeRegularizationAnomalyObstructions.radialPotential_deriv_function
#print axioms GaugeRegularizationAnomalyObstructions.cylindrical_log_laplacian
#print axioms GaugeRegularizationAnomalyObstructions.spherical_log_laplacian
#print axioms GaugeRegularizationAnomalyObstructions.logarithmic_circular_speed
#print axioms GaugeRegularizationAnomalyObstructions.source_density_normalization_condition
#print axioms GaugeRegularizationAnomalyObstructions.negative_flux_not_positive_speed
#print axioms GaugeRegularizationAnomalyObstructions.mass_matching_with_linear_core
#print axioms GaugeRegularizationAnomalyObstructions.quadratic_core_gives_sixth_power
#print axioms GaugeRegularizationAnomalyObstructions.core_correlation_counterexample
#print axioms GaugeRegularizationAnomalyObstructions.sphereGreenTerm_partial_fractions
#print axioms GaugeRegularizationAnomalyObstructions.sphere_green_trace_not_summable
#print axioms GaugeRegularizationAnomalyObstructions.abstract_sector_tower_sum
#print axioms GaugeRegularizationAnomalyObstructions.zeta_coefficient_cancellation
#print axioms GaugeRegularizationAnomalyObstructions.shifted_CS_sine_factor_not_one
#print axioms GaugeRegularizationAnomalyObstructions.quoted_Hubble_standardized_offsets
#print axioms GaugeRegularizationAnomalyObstructions.quoted_Lambda_standardized_offset
#print axioms GaugeRegularizationAnomalyObstructions.sphere_area_integral
#print axioms GaugeRegularizationAnomalyObstructions.printed_area_normalization_false
#print axioms GaugeRegularizationAnomalyObstructions.sphere_exact_curvature_flux
#print axioms GaugeRegularizationAnomalyObstructions.sphere_curvature_energy
#print axioms GaugeRegularizationAnomalyObstructions.fixed_zero_flux_different_energy
#print axioms GaugeRegularizationAnomalyObstructions.polynomial_blowup_derivative
#print axioms GaugeRegularizationAnomalyObstructions.polynomial_blowup_sequence
#print axioms GaugeRegularizationAnomalyObstructions.polynomial_blowup_times_before_one
#print axioms GaugeRegularizationAnomalyObstructions.hermitian_identity_without_negative_partner
#print axioms GaugeRegularizationAnomalyObstructions.quadratic_trace_cancels_but_cubic_doubles
#print axioms GaugeRegularizationAnomalyObstructions.charged_conjugate_chirality_pair_anomalous
#print axioms GaugeRegularizationAnomalyObstructions.supplied_generation_doublets_even
#print axioms GaugeRegularizationAnomalyObstructions.polynomial_Chern_cube_nonzero
#print axioms GaugeRegularizationAnomalyObstructions.imaginary_action_exponential
#print axioms GaugeRegularizationAnomalyObstructions.imaginary_action_not_unit_phase
#print axioms GaugeRegularizationAnomalyObstructions.real_integral_action_has_unit_phase
#print axioms GaugeRegularizationAnomalyObstructions.incompatible_finite_marginals
#print axioms GaugeRegularizationAnomalyObstructions.unnormalized_constant_observable
#print axioms GaugeRegularizationAnomalyObstructions.normalized_constant_observable
#print axioms GaugeRegularizationAnomalyObstructions.no_uniform_denominator_for_all_reciprocals

