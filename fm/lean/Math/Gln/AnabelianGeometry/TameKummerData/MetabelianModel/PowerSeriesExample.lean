import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.Composition

namespace TameKummerData
open MvPowerSeries

section
variable (p : ℕ) [Fact p.Prime]

local notation "PS" => MvPowerSeries (Fin 2) ℤ_[p]

theorem isDomain_bivariate_powerSeries : IsDomain PS := NoZeroDivisors.to_isDomain _

theorem bivariate_X_ne_zero (i : Fin 2) : (X i : PS) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single i 1)) h
  simp [coeff_X] at this

theorem bivariate_X_dvd_of_dvd_X_mul {s t : Fin 2} (hst : s ≠ t) {r : PS} (h : (X s : PS) ∣ X t * r) :
    (X s : PS) ∣ r := by
  rw [X_dvd_iff] at h ⊢
  intro m hm
  have := h (Finsupp.single t 1 + m) (by simp [hst.symm, hm])
  rwa [X, coeff_add_monomial_mul, one_mul] at this

theorem bivariate_not_X_dvd_X {s t : Fin 2} (hst : s ≠ t) : ¬ (X s : PS) ∣ X t := by
  rw [X_dvd_iff]; intro h
  have := h (Finsupp.single t 1) (by simp [hst.symm])
  simp [coeff_X] at this

theorem bivariate_isUnit_one_add_X (i : Fin 2) : IsUnit (1 + X i : PS) := by
  rw [isUnit_iff_constantCoeff]; simp

noncomputable def powerSeriesCoeffData : G5Data PS where
  T0 := (bivariate_isUnit_one_add_X p 0).unit
  T1 := (bivariate_isUnit_one_add_X p 1).unit
  Aim := ⊤
  T0_mem := Subgroup.mem_top _
  T1_mem := Subgroup.mem_top _

theorem powerSeriesCoeffData_T0 : ((powerSeriesCoeffData p).T0 : PS) = 1 + X 0 := IsUnit.unit_spec _
theorem powerSeriesCoeffData_T1 : ((powerSeriesCoeffData p).T1 : PS) = 1 + X 1 := IsUnit.unit_spec _

theorem powerSeriesCoeffData_e0 : (powerSeriesCoeffData p).e0 = X 0 := by rw [G5Data.e0, powerSeriesCoeffData_T0, add_sub_cancel_left]
theorem powerSeriesCoeffData_e1 : (powerSeriesCoeffData p).e1 = X 1 := by rw [G5Data.e1, powerSeriesCoeffData_T1, add_sub_cancel_left]

theorem powerSeriesCoeffData_inv_T0_mul_T1_mul : ((((powerSeriesCoeffData p).T0 * (powerSeriesCoeffData p).T1)⁻¹ : PSˣ) : PS) * ((1 + X 0) * (1 + X 1)) = 1 := by
  rw [← powerSeriesCoeffData_T0, ← powerSeriesCoeffData_T1, ← Units.val_mul, Units.inv_mul]

theorem powerSeriesCoeffData_e2 : (powerSeriesCoeffData p).e2 =
    -(((((powerSeriesCoeffData p).T0 * (powerSeriesCoeffData p).T1)⁻¹ : PSˣ) : PS) * (X 0 + X 1 + X 0 * X 1)) := by
  rw [G5Data.e2]; linear_combination powerSeriesCoeffData_inv_T0_mul_T1_mul p

theorem X_add_X_add_X_mul_X_ne_zero : (X 0 + X 1 + X 0 * X 1 : PS) ≠ 0 := by
  intro h
  exact bivariate_not_X_dvd_X p (s := 1) (t := 0) (by decide) ⟨-(1 + X 0), by linear_combination h⟩

theorem powerSeriesCoeffData_coprime : (powerSeriesCoeffData p).Coprime := by
  have := isDomain_bivariate_powerSeries p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [powerSeriesCoeffData_e0]; exact bivariate_X_ne_zero p 0
  · rw [powerSeriesCoeffData_e1]; exact bivariate_X_ne_zero p 1
  · rw [powerSeriesCoeffData_e2]; exact neg_ne_zero.mpr (mul_ne_zero (Units.ne_zero _) (X_add_X_add_X_mul_X_ne_zero p))
  · intro r h
    rw [powerSeriesCoeffData_e2, powerSeriesCoeffData_e0] at *
    have hw : (X 0 + X 1 + X 0 * X 1 : PS) ∣ X 0 * r :=
      dvd_trans (dvd_neg.mpr (dvd_mul_left _ _)) h
    obtain ⟨q, hq⟩ := hw
    have h1 : (X 0 : PS) ∣ X 1 * ((1 + X 0) * q) := ⟨r - q, by linear_combination -hq⟩
    obtain ⟨q', rfl⟩ := ((bivariate_isUnit_one_add_X p 0).dvd_mul_left).mp (bivariate_X_dvd_of_dvd_X_mul p (by decide) h1)
    have hr : r = (X 0 + X 1 + X 0 * X 1) * q' :=
      mul_left_cancel₀ (bivariate_X_ne_zero p 0) (by linear_combination hq)
    exact ⟨-((1 + X 0) * (1 + X 1)) * q', by
      linear_combination hr - ((X 0 + X 1 + X 0 * X 1) * q') * powerSeriesCoeffData_inv_T0_mul_T1_mul p⟩
  · intro r h
    rw [powerSeriesCoeffData_e1, powerSeriesCoeffData_e0] at *
    exact bivariate_X_dvd_of_dvd_X_mul p (by decide) h
  · intro s
    rw [isUnit_iff_constantCoeff, powerSeriesCoeffData_e0, powerSeriesCoeffData_e1]; simp

end

end TameKummerData
