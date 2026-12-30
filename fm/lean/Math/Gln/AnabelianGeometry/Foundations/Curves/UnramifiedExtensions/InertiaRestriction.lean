import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.TransitivityOnPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B

theorem mem_galoisInertiaSet_of_stabilizes₂ {k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]
    [Algebra L F] [IsScalarTower k L F] [IsAlgClosed k] (htr : Algebra.trdeg k F ≤ 1)
    (W : HPlace k F) (σ : F ≃ₐ[L] F) (hσ : ∀ a, σ a ∈ W.1 ↔ a ∈ W.1) : σ ∈ galoisInertiaSet L F W.1 := by
  refine ⟨hσ, fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₃ htr W ((W.1.valuation_le_one_iff a).2 ha)
  set x := a - algebraMap k F c with hx
  have hcW : algebraMap k F c ∈ W.1 := W.2.1 c
  have hxW : x ∈ W.1 := sub_mem ha hcW
  have hσc : σ (algebraMap k F c) = algebraMap k F c := by
    rw [IsScalarTower.algebraMap_apply k L F, AlgEquiv.commutes]
  have e : σ a - a = σ x - x := by rw [hx, map_sub, hσc]; ring
  have hσxW : σ x ∈ W.1 := (hσ x).2 hxW
  have hσx : W.1.valuation (σ x) < 1 := by
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ hσxW]
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ hxW).1 hc with h0 | hinv
    · left; rw [h0, map_zero]
    · right
      rw [← map_inv₀]
      exact fun h => hinv ((hσ _).1 h)
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hσx hc)

section

variable {L A : Type} [Field L] [Field A] [Algebra L A]

noncomputable def restrictToNormalSubfield {E F : IntermediateField L A} (h : E ≤ F) [Normal L E]
    (σ : F ≃ₐ[L] F) : E ≃ₐ[L] E :=
  letI : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower L E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  σ.restrictNormal E

theorem restrictToNormalSubfield_apply {E F : IntermediateField L A} (h : E ≤ F) [Normal L E]
    (σ : F ≃ₐ[L] F) (x : E) :
    IntermediateField.inclusion h (restrictToNormalSubfield h σ x) = σ (IntermediateField.inclusion h x) := by
  letI : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower L E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact AlgEquiv.restrictNormal_commutes σ E x

theorem restrictToNormalSubfield_mem_galoisInertiaSet {E F : IntermediateField L A} (h : E ≤ F) [Normal L E]
    (σ : F ≃ₐ[L] F) (W : ValuationSubring F) (hσ : σ ∈ galoisInertiaSet L F W) :
    restrictToNormalSubfield h σ ∈ galoisInertiaSet L E (W.comap (IntermediateField.inclusion h : E →+* F)) := by
  have key : ∀ a : E, restrictToNormalSubfield h σ a ∈ W.comap (IntermediateField.inclusion h : E →+* F) ↔
      a ∈ W.comap (IntermediateField.inclusion h : E →+* F) := by
    intro a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change IntermediateField.inclusion h (restrictToNormalSubfield h σ a) ∈ W ↔ IntermediateField.inclusion h a ∈ W
    rw [restrictToNormalSubfield_apply]
    exact hσ.1 _
  refine ⟨key, fun a ha => ?_⟩
  have hx : restrictToNormalSubfield h σ a - a ∈ W.comap (IntermediateField.inclusion h : E →+* F) :=
    sub_mem ((key a).2 ha) ha
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ hx]
  have hW : IntermediateField.inclusion h a ∈ W := ha
  have h2 := hσ.2 _ hW
  have hy : σ (IntermediateField.inclusion h a) - IntermediateField.inclusion h a ∈ W :=
    sub_mem ((hσ.1 _).2 hW) hW
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ hy] at h2
  have e : IntermediateField.inclusion h (restrictToNormalSubfield h σ a - a) =
      σ (IntermediateField.inclusion h a) - IntermediateField.inclusion h a := by
    rw [map_sub, restrictToNormalSubfield_apply]
  rcases h2 with h0 | hinv
  · left
    apply (IntermediateField.inclusion h).injective
    change IntermediateField.inclusion h _ = IntermediateField.inclusion h 0
    rw [e, h0, map_zero]
  · right
    intro hm
    apply hinv
    rw [ValuationSubring.mem_comap] at hm
    change IntermediateField.inclusion h _ ∈ W at hm
    rwa [map_inv₀, e] at hm

end

end G
end PadicSections
