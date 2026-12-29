import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeCalibrationAppendixChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: c8aa15be5366d1407fcad83ce899316cd14d56f73faaaf0038e0d40dd9555c03
-/

/-! Appendix A's printed volume expression, not a theorem identifying it with
the measured fine-structure constant. The fourth-root expression and a
strict decimal enclosure are checked using Mathlib's proven pi bounds.
Experimental comparisons are conditional on the supplied decimal inputs. -/
noncomputable section
namespace GaugeCalibrationAppendixChecks

def printedAlpha : ℝ :=
  (9 / (8 * Real.pi ^ 4)) * Real.sqrt (Real.sqrt (Real.pi ^ 5 / 1920))

def printedInverseAlpha : ℝ := 1 / printedAlpha

theorem printedAlpha_pos : 0 < printedAlpha := by
  unfold printedAlpha
  positivity

theorem fourth_root_fourth_power (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  calc
    _ = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    _ = x := Real.sq_sqrt hx

theorem printed_inverse_fourth_power :
    printedInverseAlpha ^ 4 = (8 / 9 : ℝ) ^ 4 * 1920 * Real.pi ^ 11 := by
  have hp := Real.pi_pos
  have hr := fourth_root_fourth_power (Real.pi ^ 5 / 1920) (by positivity)
  have hd : Real.sqrt (Real.sqrt (Real.pi ^ 5 / 1920)) ≠ 0 := by positivity
  unfold printedInverseAlpha printedAlpha
  field_simp
  nlinarith [hr]

theorem printed_inverse_decimal_bounds :
    137.036082448 < printedInverseAlpha ∧ printedInverseAlpha < 137.036082449 := by
  have hp0 := Real.pi_pos
  have hpL := Real.pi_gt_d20
  have hpU := Real.pi_lt_d20
  have hL := pow_lt_pow_left₀ hpL (by norm_num : (0 : ℝ) ≤ 3.14159265358979323846) (by decide : 11 ≠ 0)
  have hU := pow_lt_pow_left₀ hpU hp0.le (by decide : 11 ≠ 0)
  have hx : 0 < printedInverseAlpha := one_div_pos.mpr printedAlpha_pos
  have he := printed_inverse_fourth_power
  constructor
  · by_contra hn
    have hn' : printedInverseAlpha ≤ 137.036082448 := le_of_not_gt hn
    have hpow := pow_le_pow_left₀ hx.le hn' 4
    norm_num at hL hpow
    nlinarith [he]
  · by_contra hn
    have hn' : 137.036082449 ≤ printedInverseAlpha := le_of_not_gt hn
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 137.036082449) hn' 4
    norm_num at hU hpow
    nlinarith [he]

theorem printed_reference_alpha_pull :
    3965 < (printedInverseAlpha - 137.035999178) / (21 / 10^9 : ℝ) := by
  have h := printed_inverse_decimal_bounds.1
  norm_num
  linarith

theorem codata_2022_alpha_pull :
    3965 < (printedInverseAlpha - 137.035999177) / (21 / 10^9 : ℝ) := by
  have h := printed_inverse_decimal_bounds.1
  norm_num
  linarith

theorem one_tenth_percent_electron_error_exceeds_three_million_sigmas :
    (0.51099895069 * (1 / 1000 : ℝ)) / (16 / 10^11 : ℝ) > 3000000 := by norm_num

theorem electromagnetic_scale_calibration_changes_masses (v k t : ℝ) :
    (t * v) * k = t * (v * k) := by ring

theorem anchor_removes_one_scale (v a b measured : ℝ) (hv : v ≠ 0) (ha : a ≠ 0) :
    measured / (v * a) * (v * b) = measured * (b / a) := by field_simp

theorem gravitational_scale_calibration (k v t : ℝ) (hv : v ≠ 0) (ht : t ≠ 0) :
    k / (t * v) ^ 2 = (k / v ^ 2) / t ^ 2 := by field_simp

#print axioms printedAlpha_pos
#print axioms fourth_root_fourth_power
#print axioms printed_inverse_fourth_power
#print axioms printed_inverse_decimal_bounds
#print axioms printed_reference_alpha_pull
#print axioms codata_2022_alpha_pull
#print axioms one_tenth_percent_electron_error_exceeds_three_million_sigmas
#print axioms electromagnetic_scale_calibration_changes_masses
#print axioms anchor_removes_one_scale
#print axioms gravitational_scale_calibration

end GaugeCalibrationAppendixChecks

