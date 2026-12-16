import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeDarkSectorObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 9ee0db69ef3431906bd43f2b7ae5055bf421c1f04051c00b0eed012918e10c4f
-/

/-!
Checks for PDF pp.176-185. These use actual real derivatives, interval integrals,
limits, and second Frechet derivatives. The cosmological equations and observational
inference convention are supplied hypotheses, not derived gravitational dynamics.
The divergence-of-curl result checks the Cartesian second-derivative expansion
for a C2 vector field. No general torsionful-manifold identity is claimed.
Dimension vectors below explicitly encode supplied SI exponents (mass,length,time).
The trefoil numbers are checked inputs; no knot-to-Hausdorff-dimension theorem is
established. A continuous discrete invariant cannot change on a connected parameter
domain; continuity of the paper's unspecified braid invariant remains an obligation.
-/
noncomputable section
open Filter
open scoped Topology Interval Matrix
namespace GaugeDarkSectorObstructions

theorem continuous_discrete_invariant_constant {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (f : ℝ → D) (hf : Continuous f) (s t : ℝ) :
    f s = f t :=
  ((IsLocallyConstant.iff_continuous f).mpr hf).apply_eq_of_preconnectedSpace s t

theorem raychaudhuri_reduction_needs_constraint (H dH G ρ p T : ℝ)
    (h186 : 3 * dH + 3 * H ^ 2 + 4 * Real.pi * G * (ρ + 3 * p) - T = 0)
    (h187 : dH = -4 * Real.pi * G * (ρ + p) + T / 3) :
    H ^ 2 = 8 * Real.pi * G * ρ / 3 := by
  nlinarith

theorem raychaudhuri_with_flat_constraint (H dH G ρ p T : ℝ)
    (h186 : 3 * dH + 3 * H ^ 2 + 4 * Real.pi * G * (ρ + 3 * p) - T = 0)
    (hflat : H ^ 2 = 8 * Real.pi * G * ρ / 3) :
    dH = -4 * Real.pi * G * (ρ + p) + T / 3 := by
  nlinarith

theorem constant_H_balance (G ρ p T : ℝ)
    (h : 0 = -4 * Real.pi * G * (ρ + p) + T / 3) :
    T = 12 * Real.pi * G * (ρ + p) := by
  linarith

def exponentialScale (a H t : ℝ) : ℝ := a * Real.exp (H * t)

theorem exponentialScale_deriv (a H t : ℝ) :
    HasDerivAt (exponentialScale a H) (H * exponentialScale a H t) t := by
  unfold exponentialScale
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (((hasDerivAt_id t).const_mul H).exp.const_mul a)

theorem exponentialScale_second_deriv (a H t : ℝ) :
    HasDerivAt (fun s => H * exponentialScale a H s)
      (H ^ 2 * exponentialScale a H t) t := by
  convert (exponentialScale_deriv a H t).const_mul H using 1; ring

theorem positive_constant_H_accelerates (a H t : ℝ) (ha : 0 < a) (hH : H ≠ 0) :
    0 < H ^ 2 * exponentialScale a H t := by
  unfold exponentialScale
  positivity

def timeDeceleration (H dH : ℝ) : ℝ := -1 - dH / H ^ 2

theorem constant_H_deceleration (H : ℝ) : timeDeceleration H 0 = -1 := by
  simp [timeDeceleration]

theorem coasting_rate_deriv (v b t : ℝ) (ht : v * t + b ≠ 0) :
    HasDerivAt (fun s => v / (v * s + b)) (-(v / (v * t + b)) ^ 2) t := by
  convert (hasDerivAt_const t v).div
    (((hasDerivAt_id t).const_mul v).add_const b) ht using 1
  · ext s
    rfl
  · simp only [id_eq, mul_one, zero_mul, zero_sub]
    field_simp

theorem reciprocal_bias_exact (ε : ℝ) (h : 1 + ε ≠ 0) :
    1 / (1 + ε) = 1 - ε + ε ^ 2 / (1 + ε) := by
  field_simp
  ring

theorem integrated_linear_bias (k z : ℝ) :
    (∫ u in (0 : ℝ)..z, k * u) = k * z ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem average_linear_bias (k z : ℝ) (hz : z ≠ 0) :
    (∫ u in (0 : ℝ)..z, k * u) / z = k * z / 2 := by
  rw [integrated_linear_bias]
  field_simp

theorem average_bias_not_endpoint (k z : ℝ) (hk : k ≠ 0) (hz : z ≠ 0) :
    (∫ u in (0 : ℝ)..z, k * u) / z ≠ k * z := by
  rw [average_linear_bias k z hz]
  intro h
  have : k * z = 0 := by linarith
  exact (mul_ne_zero hk hz) this

def inferredH (H k z : ℝ) : ℝ := H * (1 + k * z)

def redshiftDeceleration (H Hprime z : ℝ) : ℝ := -1 + (1 + z) * Hprime / H

theorem affine_distance_derivative (H k z : ℝ)
    (hI : IntervalIntegrable (fun u : ℝ => 1 / (H * (1 + k * u)))
      MeasureTheory.volume 0 z) (hz : H * (1 + k * z) ≠ 0) :
    HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, 1 / (H * (1 + k * u)))
      (1 / (H * (1 + k * z))) z := by
  apply intervalIntegral.integral_hasDerivAt_right hI
  · exact (by fun_prop : Measurable (fun u : ℝ => 1 / (H * (1 + k * u)))).aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) hz

theorem inverse_distance_derivative_is_inferredH (H k z : ℝ)
    (hI : IntervalIntegrable (fun u : ℝ => 1 / (H * (1 + k * u)))
      MeasureTheory.volume 0 z) (hz : H * (1 + k * z) ≠ 0) :
    1 / deriv (fun s => ∫ u in (0 : ℝ)..s, 1 / (H * (1 + k * u))) z =
      inferredH H k z := by
  rw [(affine_distance_derivative H k z hI hz).deriv]
  simp [inferredH]

theorem inferredH_deriv (H k z : ℝ) :
    HasDerivAt (inferredH H k) (H * k) z := by
  unfold inferredH
  simpa using
    (((hasDerivAt_id z).const_mul k).const_add 1).const_mul H

theorem inferred_deceleration_plus_sign (H k z : ℝ) (hH : H ≠ 0) :
    redshiftDeceleration (inferredH H k z) (H * k) z =
      -1 + (1 + z) * k / (1 + k * z) := by
  unfold redshiftDeceleration inferredH
  field_simp

theorem small_bias_positive_slope_not_negative_q :
    (2 : ℝ) * (1 / 100) = 1 / 50 ∧
    redshiftDeceleration (inferredH 1 2 (1 / 100)) 2 (1 / 100) = 50 / 51 := by
  norm_num [redshiftDeceleration, inferredH]

def fixedRadiusVelocity (K r : ℝ) : ℝ := Real.sqrt (K / r)

theorem fixedRadiusVelocity_limit (K : ℝ) :
    Tendsto (fixedRadiusVelocity K) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => K / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun r : ℝ => Real.sqrt (K / r)) atTop (𝓝 0)
  simpa only [Real.sqrt_zero] using h.sqrt

theorem fixedRadiusVelocity_square (K r : ℝ) (hK : 0 ≤ K) (hr : 0 < r) :
    fixedRadiusVelocity K r ^ 2 = K / r :=
  Real.sq_sqrt (div_nonneg hK hr.le)

theorem fixedRadiusVelocity_halves (K r : ℝ) :
    fixedRadiusVelocity K (4 * r) = fixedRadiusVelocity K r / 2 := by
  unfold fixedRadiusVelocity
  have h : K / (4 * r) = (K / r) / 4 := by ring
  rw [h, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 4)]
  norm_num

abbrev V := Fin 3 → ℝ
def coordinateVector (i : Fin 3) : V := Pi.single i 1

def secondComponent (Ω : V → V) (x : V) (i j k : Fin 3) : ℝ :=
  (fderiv ℝ (fderiv ℝ Ω) x (coordinateVector i) (coordinateVector j)) k

def divCurlExpansion (Ω : V → V) (x : V) : ℝ :=
  secondComponent Ω x 0 1 2 - secondComponent Ω x 0 2 1 +
  secondComponent Ω x 1 2 0 - secondComponent Ω x 1 0 2 +
  secondComponent Ω x 2 0 1 - secondComponent Ω x 2 1 0

theorem divCurl_coordinate_expansion_zero (Ω : V → V) (x : V)
    (hΩ : ContDiffAt ℝ 2 Ω x) : divCurlExpansion Ω x = 0 := by
  have hsymm := hΩ.isSymmSndFDerivAt (by simp)
  have h (i j k : Fin 3) : secondComponent Ω x i j k = secondComponent Ω x j i k :=
    congrArg (fun v : V => v k) (hsymm.eq (coordinateVector i) (coordinateVector j))
  unfold divCurlExpansion
  rw [h 0 1 2, h 0 2 1, h 1 2 0]
  ring

theorem hbar_c_over_G_radius_dimensions :
    (![1, 2, -1] + ![0, 1, -1] - ![-1, 3, -2] - ![0, 2, 0] : Fin 3 → ℤ) =
      ![2, -2, 0] := by decide

theorem printed_density_dimension_not_mass_density :
    (![2, -2, 0] : Fin 3 → ℤ) ≠ ![1, -3, 0] := by decide

theorem printed_velocity_square_dimensions :
    (![1, 2, -1] + ![0, 1, -1] - ![0, 2, 0] : Fin 3 → ℤ) =
      ![1, 1, -2] := by decide

theorem printed_velocity_square_not_velocity_dimension :
    (![1, 1, -2] : Fin 3 → ℤ) ≠ ![0, 2, -2] := by decide

def observedVelocity : Fin 5 → ℚ := ![135, 150, 287, 197, 210]
def proposedVelocity : Fin 5 → ℚ := ![139, 147, 280, 190, 206]
def printedError : Fin 5 → ℚ := ![296/100, 2, 244/100, 355/100, 190/100]
def percentError (i : Fin 5) : ℚ :=
  100 * |proposedVelocity i - observedVelocity i| / observedVelocity i

theorem velocity_table_errors_round_correctly (i : Fin 5) :
    |percentError i - printedError i| < 1 / 200 ∧ percentError i < 4 := by
  fin_cases i <;> norm_num [percentError, observedVelocity, proposedVelocity, printedError]

def trefoilRatio : ℝ := (|1/6| + |-2|) / (1 + |1|)
def claimedDimension : ℝ := 1 + Real.log (1 + trefoilRatio) / Real.log 2

theorem trefoil_ratio_exact : trefoilRatio = 13 / 12 := by
  norm_num [trefoilRatio]

theorem claimed_dimension_rewrite :
    claimedDimension = 2 + Real.log (25 / 24) / Real.log 2 := by
  have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by norm_num : (25 / 24 : ℝ) ≠ 0)
  have hlog : Real.log (25 / 12) = Real.log 2 + Real.log (25 / 24) := by
    convert h using 1; norm_num
  unfold claimedDimension
  rw [trefoil_ratio_exact]
  norm_num only [show (1 + 13 / 12 : ℝ) = 25 / 12 by norm_num]
  rw [hlog, add_div, div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  ring

theorem claimed_dimension_rounds_to_two_point_zero_six :
    2.055 < claimedDimension ∧ claimedDimension < 2.065 := by
  rw [claimed_dimension_rewrite]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 25 / 24)
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 24)
  norm_num at hlo hhi
  constructor
  · have h : 0.055 < Real.log (25 / 24) / Real.log 2 := by
      apply (lt_div_iff₀ hp).mpr
      nlinarith [Real.log_two_lt_d9]
    linarith
  · have h : Real.log (25 / 24) / Real.log 2 < 0.065 := by
      apply (div_lt_iff₀ hp).mpr
      nlinarith [Real.log_two_gt_d9]
    linarith

end GaugeDarkSectorObstructions

#print axioms GaugeDarkSectorObstructions.continuous_discrete_invariant_constant
#print axioms GaugeDarkSectorObstructions.raychaudhuri_reduction_needs_constraint
#print axioms GaugeDarkSectorObstructions.raychaudhuri_with_flat_constraint
#print axioms GaugeDarkSectorObstructions.constant_H_balance
#print axioms GaugeDarkSectorObstructions.exponentialScale_deriv
#print axioms GaugeDarkSectorObstructions.exponentialScale_second_deriv
#print axioms GaugeDarkSectorObstructions.positive_constant_H_accelerates
#print axioms GaugeDarkSectorObstructions.constant_H_deceleration
#print axioms GaugeDarkSectorObstructions.coasting_rate_deriv
#print axioms GaugeDarkSectorObstructions.reciprocal_bias_exact
#print axioms GaugeDarkSectorObstructions.integrated_linear_bias
#print axioms GaugeDarkSectorObstructions.average_linear_bias
#print axioms GaugeDarkSectorObstructions.average_bias_not_endpoint
#print axioms GaugeDarkSectorObstructions.inferredH_deriv
#print axioms GaugeDarkSectorObstructions.inferred_deceleration_plus_sign
#print axioms GaugeDarkSectorObstructions.small_bias_positive_slope_not_negative_q
#print axioms GaugeDarkSectorObstructions.fixedRadiusVelocity_limit
#print axioms GaugeDarkSectorObstructions.fixedRadiusVelocity_square
#print axioms GaugeDarkSectorObstructions.fixedRadiusVelocity_halves
#print axioms GaugeDarkSectorObstructions.divCurl_coordinate_expansion_zero
#print axioms GaugeDarkSectorObstructions.hbar_c_over_G_radius_dimensions
#print axioms GaugeDarkSectorObstructions.printed_density_dimension_not_mass_density
#print axioms GaugeDarkSectorObstructions.printed_velocity_square_dimensions
#print axioms GaugeDarkSectorObstructions.printed_velocity_square_not_velocity_dimension
#print axioms GaugeDarkSectorObstructions.velocity_table_errors_round_correctly
#print axioms GaugeDarkSectorObstructions.trefoil_ratio_exact
#print axioms GaugeDarkSectorObstructions.claimed_dimension_rewrite
#print axioms GaugeDarkSectorObstructions.claimed_dimension_rounds_to_two_point_zero_six
#print axioms GaugeDarkSectorObstructions.affine_distance_derivative
#print axioms GaugeDarkSectorObstructions.inverse_distance_derivative_is_inferredH

