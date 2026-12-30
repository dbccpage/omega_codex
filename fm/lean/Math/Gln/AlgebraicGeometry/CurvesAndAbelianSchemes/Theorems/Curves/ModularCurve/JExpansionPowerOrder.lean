import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularFunctionField
import Mathlib.RingTheory.Algebraic.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt

noncomputable section
open HahnSeries

namespace ModularCurve
p2m_export "ModularCurve" "jExpansionOverField jNum constantCoeff_jNum ofPowerSeries_coeff_of_neg jExpansion_pow"
p2m_open "ModularCurve"
namespace CharLRows

variable (K : Type*) [CommRing K]

theorem jExpansionOverField_pow (n : ℕ) :
    (jExpansionOverField K) ^ n = HahnSeries.single (-(n : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((jNum.map (Int.castRingHom K)) ^ n) := by
  have h : n • (-1 : ℤ) = -(n : ℤ) := by simp
  rw [jExpansionOverField, mul_pow, HahnSeries.single_pow, one_pow, h, ← map_pow]

theorem constantCoeff_jNum_map : PowerSeries.constantCoeff (jNum.map (Int.castRingHom K)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_jNum, map_one]

theorem coeff_jExpansionOverField_pow_self (n : ℕ) : ((jExpansionOverField K) ^ n).coeff (-(n : ℤ)) = 1 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, neg_add_cancel,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_jNum_map, one_pow]

theorem coeff_jExpansionOverField_pow_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) : ((jExpansionOverField K) ^ n).coeff m = 0 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul]
  exact ofPowerSeries_coeff_of_neg _ (by omega)

theorem coeff_jExpansionOverField_neg_one : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := by
  simpa using coeff_jExpansionOverField_pow_self K 1

theorem algebraMap_laurentSeries_eq_single (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.single 0 c := by
  have h1 : algebraMap K (PowerSeries K) c = PowerSeries.C c := by simp
  rw [HahnSeries.algebraMap_apply', h1, HahnSeries.ofPowerSeries_C]
  rfl

theorem aeval_jExpansionOverField_eq_zero {p : Polynomial K} (hp : Polynomial.aeval (jExpansionOverField K) p = 0) : p = 0 := by
  by_contra hp0
  set n := p.natDegree with hn
  have hcoeff : (Polynomial.aeval (jExpansionOverField K) p).coeff (-(n : ℤ)) = p.coeff n := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum,
      Finset.sum_eq_single n]
    · rw [algebraMap_laurentSeries_eq_single, HahnSeries.coeff_single_zero_mul,
        coeff_jExpansionOverField_pow_self, mul_one]
    · intro i hi hin
      have hilt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hin
      rw [algebraMap_laurentSeries_eq_single, HahnSeries.coeff_single_zero_mul,
        coeff_jExpansionOverField_pow_of_lt, mul_zero]
      omega
    · intro hn'
      exact absurd (Finset.self_mem_range_succ n) hn'
  rw [hp] at hcoeff
  simp only [HahnSeries.coeff_zero] at hcoeff
  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff.symm)

theorem transcendental_jExpansionOverField : Transcendental K (jExpansionOverField K) :=
  transcendental_iff.mpr fun _ hp => aeval_jExpansionOverField_eq_zero K hp

theorem jExpansionOverField_ne_zero [Nontrivial K] : jExpansionOverField K ≠ 0 := by
  intro h
  have h1 : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := coeff_jExpansionOverField_neg_one K
  rw [h, HahnSeries.coeff_zero] at h1
  exact zero_ne_one h1

theorem order_jExpansionOverField [Nontrivial K] : (jExpansionOverField K).order = -1 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
  · rw [coeff_jExpansionOverField_neg_one]
    exact one_ne_zero
  · by_contra hlt
    rw [not_le] at hlt
    refine HahnSeries.coeff_order_eq_zero.not.mpr (jExpansionOverField_ne_zero K) ?_
    have h := coeff_jExpansionOverField_pow_of_lt K (n := 1) (m := (jExpansionOverField K).order)
      (by simpa using hlt)
    simpa using h

end CharLRows

end ModularCurve
end

open _root_.ModularCurve _root_.FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt.ModularCurve in
theorem solution (K : Type*) [CommRing K] {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    ((jExpansionOverField K) ^ b).coeff m = 0 :=
  CharLRows.coeff_jExpansionOverField_pow_of_lt K hm
end S_ModularCurve_coeff_jqModC_pow_of_lt
end FermatProofs
end
section

open ModularCurve
theorem ModularCurve.coeff_jExpansionOverField_pow_of_lt (K : Type*) [CommRing K] {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    ((jExpansionOverField K) ^ b).coeff m = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt.solution
end
