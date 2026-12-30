import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B

theorem finite_places_valuation_ne_one_of_algClosed {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {u : F} (hu : u ≠ 0) :
    {W : HPlace k F | W.1.valuation u ≠ 1}.Finite := by
  obtain ⟨hU, hD⟩ := PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF
  obtain ⟨D, hDu⟩ := hD u hu
  refine D.support.finite_toSet.subset fun W hW => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hU W
  exact hW (by rw [hDu W t ht, h0, zpow_zero])

theorem exists_nonconstant_mem_generators {k F : Type} [Field k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (T : Set F) (hT : IntermediateField.adjoin k T = ⊤) :
    ∃ y ∈ T, y ∉ Set.range (algebraMap k F) := by
  by_contra h
  push Not at h
  have hle : IntermediateField.adjoin k T ≤ ⊥ :=
    IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.mem_bot.2 (h y hy)
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hx' : x ∈ (⊥ : IntermediateField k F) := hle (by rw [hT]; exact IntermediateField.mem_top)
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hx'
  exact hx (isAlgebraic_algebraMap a)

end Y
end PadicSections

end
