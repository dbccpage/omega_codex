import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

section gen
variable {KK F : Type} [Field KK] [Field F] [Algebra KK F]

theorem not_valuation_lt_one_of_inv_mem (V : ValuationSubring F) {x : F} (h0 : x ≠ 0) (h1 : x⁻¹ ∈ V) :
    ¬ V.valuation x < 1 := by
  intro hd
  have hinv : V.valuation x⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h1
  have : (1 : V.ValueGroup) < 1 := calc
    (1 : _) = V.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
    _ = V.valuation x * V.valuation x⁻¹ := map_mul _ _ _
    _ ≤ V.valuation x := mul_le_of_le_one_right' hinv
    _ < 1 := hd
  exact lt_irrefl _ this

theorem eq_of_valuation_algebraMap_sub_lt_one (V : HPlace KK F) {a : F} {c c' : KK}
    (h : V.1.valuation (algebraMap KK F c - a) < 1)
    (h' : V.1.valuation (algebraMap KK F c' - a) < 1) : c = c' := by
  by_contra hne
  have hd : V.1.valuation (algebraMap KK F (c - c')) < 1 := by
    have : algebraMap KK F (c - c') = (algebraMap KK F c - a) - (algebraMap KK F c' - a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have h0 : algebraMap KK F (c - c') ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap KK F).injective, sub_eq_zero]; exact hne
  exact not_valuation_lt_one_of_inv_mem V.1 h0 (by rw [← map_inv₀]; exact V.2.1 _) hd

end gen

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem valuation_mul_lt_one_of_mem₁₀ {F : Type} [Field F] (V : ValuationSubring F) {x y : F} (hx : x ∈ V)
    (hy : V.valuation y < 1) : V.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hx)) hy

theorem valuation_add_lt_one {F : Type} [Field F] (V : ValuationSubring F) {x y : F}
    (hx : V.valuation x < 1) (hy : V.valuation y < 1) : V.valuation (x + y) < 1 :=
  lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

section model
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem exists_residueEmbedding (hK : IsAlgClosed KK) (hF : IsFunField KK F) (V : HPlace KK F)
    (hV : Off (F1 := F1) V) (a : F1) :
    ∃ c : KK, V.1.valuation (algebraMap KK F c - algebraMap F1 F a) < 1 := by
  haveI := hK
  exact LimitDivisorLift.resid V ((PadicSections.V.CBaseT_base KK F hF).2.2.2.2.2.1 V) _ (hV a)

def OffPlaceResidueEmbedding (hK : IsAlgClosed KK) (hF : IsFunField KK F) (V : HPlace KK F)
    (hV : Off (F1 := F1) V) : F1 →ₐ[k1] KK where
  toFun a := Classical.choose (exists_residueEmbedding hK hF V hV a)
  map_one' := eq_of_valuation_algebraMap_sub_lt_one V (Classical.choose_spec (exists_residueEmbedding hK hF V hV 1))
    (by simp)
  map_mul' a b := eq_of_valuation_algebraMap_sub_lt_one V (Classical.choose_spec (exists_residueEmbedding hK hF V hV (a * b))) (by
    have ha := Classical.choose_spec (exists_residueEmbedding hK hF V hV a)
    have hb := Classical.choose_spec (exists_residueEmbedding hK hF V hV b)
    set ca := Classical.choose (exists_residueEmbedding hK hF V hV a)
    set cb := Classical.choose (exists_residueEmbedding hK hF V hV b)
    have : algebraMap KK F (ca * cb) - algebraMap F1 F (a * b) =
        algebraMap KK F ca * (algebraMap KK F cb - algebraMap F1 F b) +
          algebraMap F1 F b * (algebraMap KK F ca - algebraMap F1 F a) := by
      simp only [map_mul]; ring
    rw [this]
    exact valuation_add_lt_one _ (valuation_mul_lt_one_of_mem₁₀ _ (V.2.1 _) hb) (valuation_mul_lt_one_of_mem₁₀ _ (hV b) ha))
  map_zero' := eq_of_valuation_algebraMap_sub_lt_one V (Classical.choose_spec (exists_residueEmbedding hK hF V hV 0))
    (by simp)
  map_add' a b := eq_of_valuation_algebraMap_sub_lt_one V (Classical.choose_spec (exists_residueEmbedding hK hF V hV (a + b))) (by
    have ha := Classical.choose_spec (exists_residueEmbedding hK hF V hV a)
    have hb := Classical.choose_spec (exists_residueEmbedding hK hF V hV b)
    have : algebraMap KK F (Classical.choose (exists_residueEmbedding hK hF V hV a) +
        Classical.choose (exists_residueEmbedding hK hF V hV b)) - algebraMap F1 F (a + b) =
        (algebraMap KK F (Classical.choose (exists_residueEmbedding hK hF V hV a)) - algebraMap F1 F a) +
        (algebraMap KK F (Classical.choose (exists_residueEmbedding hK hF V hV b)) - algebraMap F1 F b) := by
      simp only [map_add]; ring
    rw [this]
    exact valuation_add_lt_one _ ha hb)
  commutes' r := eq_of_valuation_algebraMap_sub_lt_one V (Classical.choose_spec (exists_residueEmbedding hK hF V hV _)) (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, sub_self, map_zero]
    exact zero_lt_one)

theorem offPlaceResidueEmbedding_spec (hK : IsAlgClosed KK) (hF : IsFunField KK F) (V : HPlace KK F)
    (hV : Off (F1 := F1) V) (a : F1) :
    V.1.valuation (algebraMap KK F (OffPlaceResidueEmbedding (k1 := k1) hK hF V hV a) - algebraMap F1 F a) < 1 :=
  Classical.choose_spec (exists_residueEmbedding hK hF V hV a)

end model

end UltralimitFunctionField
end G
end PadicSections
