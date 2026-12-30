import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientInduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorNinthStatement_holds : PlaceDivisorNinthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC s u rd rp _ hR x t htL hty hu
  have hc : C.HasLaurentCoefficients := laurentExpansion_Cf_holds p K k Ω hp hUm C hC
  have : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨hτ, hrdτ, -, hux, hmem, hval, huniq⟩ :=
    Cv.coordinate_reduction_uniformizer hc hdiv hunif hR x htL hty hu
  refine ⟨⟨hux, huniq⟩, fun f hH j => ?_⟩
  set τ := t - algebraMap Ω C.F (C.vl x t) with hτdef
  set τ' := t - algebraMap Ω C.F (C.vl (rp x) t) with hτ'def
  obtain ⟨a, ha, -⟩ := (hc x τ hux).1 f
  obtain ⟨M0, hM0, -⟩ := id ha
  set m : ℕ := (max M0 j).toNat with hm
  have hmM : M0 ≤ (m : ℤ) := by rw [hm]; omega
  have hmj : j ≤ (m : ℤ) := by rw [hm]; omega
  have hbound : x.1.valuation (f : C.F) ≤ x.1.valuation τ ^ (-(m : ℤ)) := by
    refine ((hc x τ hux).2.2.1 (f : C.F) m).2 fun i hi => ?_
    rw [Cv.laurentCoeff_eq_of_isExp hc hux ha]
    exact hM0 i (by omega)
  set h : u := (⟨τ, hτ⟩ : u) ^ m * f with hh
  have hhF : (h : C.F) = τ ^ m * (f : C.F) := by simp [hh]
  have hrdh : rd h = τ' ^ m * rd f := by rw [hh, map_mul, map_pow, hrdτ]
  have hx : (h : C.F) ∈ x.1 := by
    rw [hhF, ← x.1.valuation_le_one_iff, map_mul, map_pow]
    calc x.1.valuation τ ^ m * x.1.valuation (f : C.F)
        ≤ x.1.valuation τ ^ m * x.1.valuation τ ^ (-(m : ℤ)) := by gcongr
      _ = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (B.Voc_unif_ne_zero x hux))]
  have hH' : ∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (h : C.F) ∈ x'.1 := by
    intro x' hx' hne
    rw [hhF]
    exact x'.1.mul_mem _ _ (x'.1.pow_mem (hmem x' hx') m) (hH x' hx' hne)
  have key := Cv.laurentCoeff_specializes_to_reduction_coeff hc hR x hτ hrdτ hux hu hval (((m : ℤ) - j).toNat) h hH' hx
  have e : -((((m : ℤ) - j).toNat : ℕ) : ℤ) = j - m := by omega
  rw [e, hhF, hrdh, Cv.laurentCoeff_uniformizer_pow_mul₂ hc hux, Cv.laurentCoeff_uniformizer_pow_mul₂ hc hu] at key
  exact key

end PadicSections.G.ThetaVarieties
