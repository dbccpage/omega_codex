import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtensionExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem off_or_exists_eq_placeOver (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, UltralimitFunctionField.Over x (e x)) (V : HPlace KK F) : UltralimitFunctionField.Off (F1 := F1) V ∨ ∃ x, V = e x := by
  have hdj := linearIndependent_algebraMap_model hM
  have hC1 := place_extension_of_linearDisjoint hdj hM
  obtain ⟨hk1, -, hF1, -, hgen, -⟩ := hM
  have := hk1
  rcases hC1.2 V with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, place_eq_of_comap_eq_of_constant_extension hF1 hgen x V (e x) hx (he x)⟩

theorem injective_of_over {e : HPlace k1 F1 → HPlace KK F} (he : ∀ x, UltralimitFunctionField.Over x (e x)) :
    Function.Injective e := fun x y h => Subtype.ext (by
  have hx : (e x).1.comap (algebraMap F1 F) = x.1 := he x
  have hy : (e y).1.comap (algebraMap F1 F) = y.1 := he y
  rw [← hx, ← hy, h])

theorem ne_of_off_of_over {e : HPlace k1 F1 → HPlace KK F} (he : ∀ x, UltralimitFunctionField.Over x (e x))
    {V : HPlace KK F} (hV : UltralimitFunctionField.Off (F1 := F1) V) (x : HPlace k1 F1) : V ≠ e x := by
  rintro rfl
  apply x.2.2
  have hx : (e x).1.comap (algebraMap F1 F) = x.1 := he x
  rw [← hx]
  ext a
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact hV a

theorem valuation_eq_of_isUnif₃ {K E : Type} [Field K] [Field E] [Algebra K E] {V : HPlace K E} {t t' : E}
    (ht : IsUnif V t) (ht' : IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem ne_zero_of_isUnif₁₁ {K E : Type} [Field K] [Field E] [Algebra K E] {x : HPlace K E} {π : E}
    (hπ : IsUnif x π) : π ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ : ∃ a, a ∉ x.1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact x.2.2 (eq_top_iff.2 fun a _ => h a)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ x.1.zero_mem)
  have hlt : x.1.valuation a⁻¹ < 1 := by
    have h1 : 1 < x.1.valuation a := by rw [← not_le, x.1.valuation_le_one_iff]; exact ha
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h1 := hπ.2 _ hlt
  rw [h0, map_zero] at h1
  exact (inv_ne_zero ha0) ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))

theorem inL_mapDomain_algebraMap (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, UltralimitFunctionField.Over x (e x)) (D : HDiv k1 F1) (f : F1) (hf : InL D f) :
    InL (D.mapDomain e) (algebraMap F1 F f) := by
  intro V t ht
  have hM' := hM
  obtain ⟨hk1, -, hF1, -, hgen, -⟩ := hM'
  have := hk1
  obtain ⟨-, hunif, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  rcases off_or_exists_eq_placeOver hM e he V with hoff | ⟨x, rfl⟩
  · have h0 : (D.mapDomain e) V = 0 := Finsupp.mapDomain_notin_range _ _ (by
      rintro ⟨x, hx⟩
      exact ne_of_off_of_over he hoff x hx.symm)
    rw [h0, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (hoff f)
  · rw [Finsupp.mapDomain_apply_of_injective (injective_of_over he)]
    obtain ⟨π, hπ⟩ := hunif x
    have hπ0 : π ≠ 0 := ne_zero_of_isUnif₁₁ hπ
    have hπF := isUnif_algebraMap hF1 hgen x (e x) (he x) hπ
    rw [valuation_eq_of_isUnif₃ ht hπF]
    have h2 : (e x).1.valuation (algebraMap F1 F π) ^ (-(D x)) =
        (e x).1.valuation (algebraMap F1 F (π ^ (-(D x)))) := by
      rw [map_zpow₀, map_zpow₀]
    have h1 := hf x π hπ
    rw [← map_zpow₀] at h1
    rw [h2]
    exact (valuation_algebraMap_le_iff₂ x (e x) (he x) f (zpow_ne_zero _ hπ0)).2 h1

end G
end PadicSections
