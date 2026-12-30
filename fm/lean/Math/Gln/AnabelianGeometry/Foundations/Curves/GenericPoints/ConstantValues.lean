import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenericPointSpecializes

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem valuation_algebraMap_lt_one_place_above (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) (y : B.HPlace k L) (w : L)
    (hw : y.1.valuation w < 1) : (up y).1.valuation (algebraMap L F w) < 1 := by
  by_contra hge
  push Not at hge
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hge
    exact absurd hge (not_le.mpr zero_lt_one)
  have hprod : ∀ (V : ValuationSubring F) (a : F), a ≠ 0 → V.valuation a * V.valuation a⁻¹ = 1 := by
    intro V a ha
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have hw0' : algebraMap L F w ≠ 0 := (map_ne_zero _).mpr hw0
  have hinvF : (up y).1.valuation (algebraMap L F w⁻¹) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 := hprod (up y).1 _ hw0'
    rw [← map_inv₀] at h1
    have : (1 : _) * (up y).1.valuation (algebraMap L F w⁻¹) ≤
        (up y).1.valuation (algebraMap L F w) * (up y).1.valuation (algebraMap L F w⁻¹) :=
      mul_le_mul_left hge _
    rw [one_mul, h1] at this
    exact absurd hgt (not_lt.mpr this)
  have hmem : w⁻¹ ∈ y.1 := by
    have h3 : algebraMap L F w⁻¹ ∈ (up y).1 := (ValuationSubring.valuation_le_one_iff _ _).mp hinvF
    rw [← hup y]
    exact h3
  have hle : y.1.valuation w⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hmem
  have h2 : y.1.valuation w * y.1.valuation w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  have : y.1.valuation w * y.1.valuation w⁻¹ ≤ y.1.valuation w * 1 := mul_le_mul_right hle _
  rw [h2, mul_one] at this
  exact absurd hw (not_lt.mpr this)

theorem value_liftedPlace_algebraMap (hF : IsConstantCompositum k L κ F) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) (y : B.HPlace k L) (f : L)
    (hf : f ∈ y.1) : vl (up y) (algebraMap L F f) = algebraMap k κ (vl y f) := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF.2.1
  rw [← hF.2.2.1, ← map_sub]
  exact valuation_algebraMap_lt_one_place_above up hup y _ (valuation_sub_vl_lt_one hF.1 y f hf)

theorem ne_liftedPlace_of_value_not_constant (hF : IsConstantCompositum k L κ F) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) (P : B.HPlace κ F) (f : L)
    (hP : algebraMap L F f ∈ P.1) (hv : vl P (algebraMap L F f) ∉ Set.range (algebraMap k κ)) :
    ∀ y, P ≠ up y := by
  rintro y rfl
  have hf : f ∈ y.1 := by
    rw [← hup y]
    exact hP
  exact hv ⟨_, (value_liftedPlace_algebraMap hF up hup y f hf).symm⟩

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
