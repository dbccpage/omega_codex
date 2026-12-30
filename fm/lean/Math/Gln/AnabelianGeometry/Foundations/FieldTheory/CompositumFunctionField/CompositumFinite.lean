import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCompositumFinite

open HE KummerReductionSourceData

theorem finiteDimensional_galoisConstantCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (p n : ℕ)
    [FiniteDimensional K' (galoisClosureOverAdjoin K2 k y)] :
    FiniteDimensional (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) := by
  obtain ⟨t, ht⟩ : (galoisClosureOverAdjoin K2 k y).FG :=
    IntermediateField.essFiniteType_iff.mp inferInstance
  set A := IntermediateField.adjoin (constantExtensionInClosure K2 p n) (t : Set (Cl K')) with hA
  have hle : galoisConstantCompositum K2 k y p n ≤ A := by
    intro z hz
    have hz' : z ∈ constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y := hz
    have hsup : constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y ≤ A.restrictScalars K' := by
      refine sup_le (fun x hx => A.algebraMap_mem ⟨x, hx⟩) ?_
      rw [← ht]
      exact IntermediateField.adjoin_le_iff.mpr
        (fun w hw => IntermediateField.subset_adjoin (constantExtensionInClosure K2 p n) _ hw)
    exact hsup hz'
  haveI : FiniteDimensional (constantExtensionInClosure K2 p n) A :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsIntegral.isIntegral (R := K') x).tower_top)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

end ConstantCompositumFinite
end G
end PadicSections
