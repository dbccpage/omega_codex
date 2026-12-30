import Gln.ForMathlib.Height.House
import Gln.ForMathlib.NumberField.Approximation.IntegralScaling
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Function Real NumberField IsDedekindDomain

noncomputable section

namespace Abc

variable {F : Type*} [Field F] [NumberField F] (x : F)

def nearerCentre (v : Place F) : Fin 2 := if v.abs x ≤ v.abs (x - 1) then 0 else 1

def orderAtCentre (v : Place F) : ℝ := -log (v.abs (x - (nearerCentre x v : ℕ)))

def radicalPlaces : Set (Place F) := {v | v.abs x ≠ 1 ∨ v.abs (x - 1) ≠ 1}

@[fun_prop]
theorem hasFiniteSupport_orderAtCentre : HasFiniteSupport (orderAtCentre x) :=
  (hasFiniteSupport_log_abs_apply (fun c : Fin 2 ↦ x - (c : ℕ)) (nearerCentre x)).neg

theorem placeAverage_orderAtCentre : placeAverage (orderAtCentre x) = absLogHeight₁ (1 - x⁻¹) := by
  have local_eq (v : Place F) :
      orderAtCentre x v = log⁺ (v.abs (1 - x⁻¹)) - log (v.abs (x - 1)) := by
    obtain rfl | ne := eq_or_ne x 0
    · simp [orderAtCentre, nearerCentre]
    have pos := v.abs.pos ne
    rw [orderAtCentre, nearerCentre, inv_eq_one_div, one_sub_div ne, map_div₀]
    split_ifs with le
    · rw [posLog_eq_log (by simpa [abs_div, abs_of_nonneg, one_le_div pos]), log_div (pos.trans_le le).ne' pos.ne']
      simp
    · rw [(posLog_eq_zero_iff _).2 (by simpa [abs_div, abs_of_nonneg, div_le_one pos] using le_of_not_ge le)]
      simp
  rw [funext local_eq, placeAverage_sub, placeAverage_log_abs, sub_zero,
    absLogHeight₁_eq_placeAverage]

theorem le_placeAverage_orderAtCentre : absLogHeight₁ x - 1 ≤ placeAverage (orderAtCentre x) := by
  have le : absLogHeight₁ x ≤ absLogHeight₁ (1 - x⁻¹) + log 2 := by
    simpa using absLogHeight₁_sub_le 1 (1 - x⁻¹)
  linarith [placeAverage_orderAtCentre x, log_two_lt_d9]

theorem neg_orderAtCentre_le (v : Place F) : -orderAtCentre x v ≤ log⁺ (v.abs x) := by
  have le : v.abs (x - (nearerCentre x v : ℕ)) ≤ v.abs x := by
    unfold nearerCentre
    split_ifs with le <;> simp [le_of_not_ge, le]
  rw [orderAtCentre, neg_neg]
  exact (le_max_right ..).trans (posLog_le_posLog (neg_one_lt_zero.le.trans (v.abs.nonneg _)) le)

theorem placeAverage_abs_orderAtCentre_le :
    placeAverage (|orderAtCentre x ·|) ≤ 3 * absLogHeight₁ x + 1 := by
  have le (v : Place F) : |orderAtCentre x v| ≤ orderAtCentre x v + 2 * log⁺ (v.abs x) :=
    abs_le.2 ⟨by linarith [neg_orderAtCentre_le x v], by linarith [@posLog_nonneg (v.abs x)]⟩
  grw [placeAverage_mono le, placeAverage_add, placeAverage_const_mul, placeAverage_orderAtCentre,
    ← absLogHeight₁_eq_placeAverage, absLogHeight₁_sub_le, absLogHeight₁_one, absLogHeight₁_inv]
  linarith [log_two_lt_d9]

theorem setOf_mem_radicalPlaces : {v | .finite v ∈ radicalPlaces x} =
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1} := by
  simp [radicalPlaces, Place.abs_finite_eq_one_iff]

theorem placeAverage_indicator_radicalPlaces :
    placeAverage ((radicalPlaces x).indicator Place.valueGroupStep) = logRadical x := by
  rw [placeAverage_indicator_valueGroupStep, setOf_mem_radicalPlaces, logRadical]

variable {x}

theorem abs_sub_eq_one_of_notMem_radicalPlaces {v : Place F} (hv : v ∉ radicalPlaces x)
    (c : Fin 2) :
    v.abs (x - (c : ℕ)) = 1 := by
  fin_cases c <;> simp_all [radicalPlaces]

theorem orderAtCentre_eq_zero {v : Place F} (hv : v ∉ radicalPlaces x) : orderAtCentre x v = 0 := by
  simp [orderAtCentre, abs_sub_eq_one_of_notMem_radicalPlaces hv]

theorem abs_sub_nearerCentre_le (v : Place F) :
    v.abs (x - (nearerCentre x v : ℕ)) ≤ exp (-orderAtCentre x v) := by
  simp [orderAtCentre, le_exp_log]

theorem finite_radicalPlaces (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    {v | .finite v ∈ radicalPlaces x}.Finite :=
  setOf_mem_radicalPlaces x ▸ finite_setOf_logRadical hx₀ hx₁

end Abc
