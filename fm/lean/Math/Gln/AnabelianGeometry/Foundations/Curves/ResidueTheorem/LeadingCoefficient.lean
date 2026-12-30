import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LaurentCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem valuation_sub_laurent_partial_sum_le (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (t : C.F) (ht : B.IsUnif V t) (d d' : ℤ) (a : C.F)
    (ha : V.1.valuation a ≤ V.1.valuation t ^ (-d')) :
    V.1.valuation (a - ∑ j ∈ Finset.Ioc d d', algebraMap Ω C.F (C.cf V t j a) * t ^ (-j)) ≤
      V.1.valuation t ^ (-d) := by
  have h3 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.2.1
  apply (h3 _ d).2
  intro i hi
  have hL : ∀ x, C.cf V t i x = LaurentCoeffLinearMap hp hU hC V t ht i x := fun x => rfl
  rw [hL, map_sub, map_sum]
  have hterm : ∀ j ∈ Finset.Ioc d d', LaurentCoeffLinearMap hp hU hC V t ht i
      (algebraMap Ω C.F (C.cf V t j a) * t ^ (-j)) = if i = j then C.cf V t j a else 0 := by
    intro j _
    rw [← Algebra.smul_def, map_smul, ← hL, laurentCoeff_uniformizer_zpow_neg₂ hp hU hC V t ht, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ← hL]
  simp only [Finset.mem_Ioc]
  by_cases hi' : i ≤ d'
  · rw [if_pos ⟨hi, hi'⟩, sub_self]
  · rw [if_neg (fun h => hi' h.2), sub_zero]
    exact (h3 a d').1 ha i (by omega)

theorem laurentCoeff_one_ne_zero_of_simple_pole (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (t : C.F) (ht : B.IsUnif V t) (g : C.F) (hg : V.1.valuation g = V.1.valuation t ^ (-1 : ℤ)) :
    C.cf V t 1 g ≠ 0 := by
  have h3 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.2.1
  intro h0
  have hz : ∀ i : ℤ, 0 < i → C.cf V t i g = 0 := by
    intro i hi
    by_cases h1 : i = 1
    · rw [h1]; exact h0
    · exact (h3 g 1).1 (by rw [hg]) i (by omega)
  have := (h3 g 0).2 hz
  rw [hg, valuation_uniformizer_zpow_le_zpow_iff ht] at this
  omega

end

end PadicSections.G.Mv
