import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ConstantClass
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.PlaceDichotomy
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ClosedExtension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def genericPointsRelation : Prop := ∀ (κ₀ L : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L] (n g : ℕ),
  B.IsFunField κ₀ L → (n : κ₀) ≠ 0 → B.IsGenus κ₀ L (g : ℤ) → 1 ≤ g →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Field F) (_ : Algebra κ₀ Ω) (_ : Algebra Ω F)
    (_ : Algebra L F) (k' : IntermediateField κ₀ Ω) (m : ℕ), IsConstantCompositum κ₀ L Ω F ∧ IsAlgClosed k' ∧ 1 ≤ m ∧
    Algebra.trdeg κ₀ k' = (m : Cardinal) ∧ Algebra.trdeg k' Ω = 1 ∧
    letI := constantCompositumAlgebraConstants (L := L) (F := F) k'; letI := constantCompositumAlgebraBase (L := L) (F := F) (κ := Ω) k'
    letI := constantCompositumAlgebraTop (L := L) (F := F) k'
    ∀ (up : B.HPlace k' (constantCompositumSubfield (L := L) (F := F) k') → B.HPlace Ω F),
      (∀ y, (up y).1.comap (algebraMap (constantCompositumSubfield (L := L) (F := F) k') F) = y.1) →
      ∃ (x0 : B.HPlace k' (constantCompositumSubfield (L := L) (F := F) k')) (v u : Fin g → B.HPlace Ω F) (j j0 : Fin g),
        Function.Injective v ∧ Module.finrank Ω (B.LSp (∑ i, Finsupp.single (v i) (1 : ℤ))) = 1 ∧
        n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
          ((∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) ∈ B.Prin Ω F ∧
        (∀ y, v j ≠ up y) ∧ ∀ i, i ≠ j0 → ∃ y, u i = up y

theorem divisibleOverExtension_of_genericPointsRelation (hLV : PicardDivisibilityPointCriterion) (h : genericPointsRelation) : divisibleOverExtension := by
  intro κ₀ L _ _ _ _ n g hL hn hg hg1
  obtain ⟨Ω, F, _, _, _, _, _, _, k', m, hF, hk', hm, htr1, htr2, hrest⟩ := h κ₀ L n g hL hn hg hg1
  have := hk'
  let _ := constantCompositumAlgebraConstants (L := L) (F := F) k'
  let _ := constantCompositumAlgebraBase (L := L) (F := F) (κ := Ω) k'
  let _ := constantCompositumAlgebraTop (L := L) (F := F) k'
  obtain ⟨h1, h2⟩ := constantCompositumIsFunctionField_holds κ₀ L Ω F hF k' hk'
  obtain ⟨up, hup, hdiv, -⟩ := curveBaseChange_places_holds k' (constantCompositumSubfield (L := L) (F := F) k') Ω F h2
  obtain ⟨x0, v, u, j, j0, hv, hh0, hrel, hvj, hu⟩ := hrest up hup
  have hn' : (n : k') ≠ 0 := by
    intro h0
    apply hn
    have : algebraMap κ₀ k' (n : κ₀) = 0 := by rw [map_natCast]; exact h0
    exact (algebraMap κ₀ k').injective (by rw [this, map_zero])
  have hDv := picardDivisibility_constantClass hLV h2.1 h2.2.1 htr2 h2.2.2.1 h2.2.2.2 (exists_algebraMap_not_mem_constants h2) up hup hdiv
    (place_eq_lift_or_contains_base_field h2 up hup) n g hn' x0 v u hv hh0 hrel j j0 hvj hu
  exact ⟨k', constantCompositumSubfield (L := L) (F := F) k', inferInstance, hk', inferInstance, inferInstance, inferInstance,
    inferInstance, m, hm, h1, htr1, hDv⟩

theorem picZeroDivisibleReduction_of_genericPointsRelation (h : genericPointsRelation) : PicardDivisibilityImplication := fun _ _ _ hLV => picZeroDivisible_of_divisibleOverExtension (divisibleOverExtension_of_genericPointsRelation hLV h)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
