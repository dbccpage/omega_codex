import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.OpenStabilizerStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.Places
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.UniquePlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.EvaluationHomomorphism
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

section
variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem degreeOnePlace_xi (W : HPlace Om F) {K : Type} [Field K] [Algebra K F]
    (hdeg : W.deg = 1) (hK : ∀ a : K, algebraMap K F a ∈ W.1) :
    ∃ ξ : K →+* Om, ∀ a, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1 := by
  have hex : ∀ a : K, ∃ c : Om, W.1.valuation (algebraMap K F a - algebraMap Om F c) < 1 :=
    fun a => exists_valuation_sub_const_lt_one W hdeg _ ((W.1.valuation_le_one_iff _).2 (hK a))
  choose f hf using hex
  have hO : ∀ c : Om, W.1.valuation (algebraMap Om F c) ≤ 1 :=
    fun c => (W.1.valuation_le_one_iff _).2 (W.2.1 c)
  have hKl : ∀ a : K, W.1.valuation (algebraMap K F a) ≤ 1 :=
    fun a => (W.1.valuation_le_one_iff _).2 (hK a)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · exact CRdSixC2SecResValOmXi_uniq W _ _ _ (hf 1)
      (by rw [map_one, map_one, sub_self, map_zero]; exact zero_lt_one)
  · intro a b
    refine CRdSixC2SecResValOmXi_uniq W (algebraMap K F (a * b)) _ _ (hf (a * b)) ?_
    have e : algebraMap K F (a * b) - algebraMap Om F (f a * f b) =
        algebraMap K F a * (algebraMap K F b - algebraMap Om F (f b)) +
          algebraMap Om F (f b) * (algebraMap K F a - algebraMap Om F (f a)) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hKl a)).trans_lt (hf b)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hO _)).trans_lt (hf a)
  · exact CRdSixC2SecResValOmXi_uniq W _ _ _ (hf 0)
      (by rw [map_zero, map_zero, sub_self, map_zero]; exact zero_lt_one)
  · intro a b
    refine CRdSixC2SecResValOmXi_uniq W (algebraMap K F (a + b)) _ _ (hf (a + b)) ?_
    have e : algebraMap K F (a + b) - algebraMap Om F (f a + f b) =
        (algebraMap K F a - algebraMap Om F (f a)) + (algebraMap K F b - algebraMap Om F (f b)) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt (hf a) (hf b))

end

theorem placeStabilizerIsOpen_holds : PlaceStabilizerIsOpen := by
  classical
  intro k K _ _ _ _ hK Q s hT Om _ _ _ _ _ F _ _ _ act eta xP cP hS W
  obtain ⟨hB, hKa, hOma, -, -, -, -⟩ := hS
  by_cases hV : ∀ a : K, algebraMap K F a ∈ W.1
  · have : IsAlgClosed Om := hB.2.2.1
    have hdeg : W.deg = 1 := (CBaseT_base Om F (isFunField_of_isBaseChangeFunctionField hB)).2.2.2.2.2.1 W
    obtain ⟨ξ, hξ⟩ := degreeOnePlace_xi W hdeg hV
    have hk : ∀ c : k, ξ (algebraMap k K c) = algebraMap K Om (algebraMap k K c) :=
      fun c => CRdSixC2SecResValOmXi_uniq W _ _ _ (hξ (algebraMap k K c))
        (by rw [← hB.2.2.2.2.1 c, ← IsScalarTower.algebraMap_apply k K Om c, sub_self, map_zero]
            exact zero_lt_one)
    obtain ⟨G, hG⟩ := hK.1
    refine ⟨G.image ξ, fun σ hσ => ?_⟩
    have hfix : ∀ a : K, σ (ξ a) = ξ a := by
      intro a
      have ha : a ∈ IntermediateField.adjoin k (G : Set K) := by rw [hG]; trivial
      induction ha using IntermediateField.adjoin_induction with
      | mem x hx => exact hσ _ (Finset.mem_image_of_mem ξ hx)
      | algebraMap x => rw [hk x]; exact σ.commutes _
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    exact place_unique_of_valuation_sub_embedding_lt_one hB ξ _ _
      (fun a => (push_valuation_lt_one_iff_of_fixed W (by rw [map_sub, hKa, hOma, hfix])).2 (hξ a)) hξ
  · let P : HPlace k K := ⟨W.1.comap (algebraMap K F), fun c => by
        rw [ValuationSubring.mem_comap]
        change algebraMap K F (algebraMap k K c) ∈ W.1
        rw [← hB.2.2.2.2.1 c]; exact W.2.1 _,
      fun h => hV fun a => by
        have ha : a ∈ W.1.comap (algebraMap K F) := h ▸ ValuationSubring.mem_top a
        exact ha⟩
    refine ⟨∅, fun σ _ => ?_⟩
    exact funField_place_over_unique k K Om F hB (isFunField_of_isBaseChangeFunctionField hB) P _ _
      (push_comap_algebraMap_eq K (act σ) (hKa σ) W) rfl

end FrobeniusTraceConstantExtension
end G
end PadicSections
