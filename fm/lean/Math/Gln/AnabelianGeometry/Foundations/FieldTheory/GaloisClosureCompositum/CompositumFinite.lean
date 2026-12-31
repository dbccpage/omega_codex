import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.RootsInNormalClosure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

theorem exists_finite_normalClosure_eq_adjoin {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [FiniteDimensional F K] : ∃ G : Set L, G.Finite ∧ normalClosure F K L = adjoin F G := by
  obtain ⟨G, hG⟩ := (⊤ : IntermediateField F (normalClosure F K L)).fg_of_noetherian
  refine ⟨(normalClosure F K L).val '' (G : Set _), G.finite_toSet.image _, ?_⟩
  rw [← adjoin_map, hG, ← AlgHom.fieldRange_eq_map, fieldRange_val]

theorem finiteDimensional_compositum_of_isSeparable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) (hfun : B.IsFunField k K2)
    (hsep : Algebra.IsSeparable (adjoin k {y}) K2) :
    FiniteDimensional (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) := by
  letI := (adjoinToClosure K2 k y).toAlgebra
  haveI : FiniteDimensional (adjoin k {y}) K2 := finiteDimensional_adjoin_simple_intermediateField K2 k y hfun hsep
  obtain ⟨G', hGf, hG'⟩ := exists_finite_normalClosure_eq_adjoin (F := adjoin k {y}) (K := K2) (L := Cl K')
  have hSG : minpolyRootsSet K2 k y ⊆ adjoin (constantExtensionInClosure K2 p n) G' := by
    intro z hz
    have hzN : z ∈ adjoin (adjoin k {y}) G' := by
      rw [← hG']
      exact minpolyRootsSet_subset_normalClosure K2 k y hsep hz
    have hle : (adjoin (adjoin k {y}) G').toSubfield ≤ (adjoin (constantExtensionInClosure K2 p n) G').toSubfield := by
      rw [adjoin_toSubfield, adjoin_toSubfield]
      apply Subfield.closure_mono
      rintro w (⟨a, rfl⟩ | hw)
      · left
        refine ⟨⟨adjoinToClosure K2 k y a, le_constantExtension K2 p n (algebraMap (adjoin k {y}) K2 a).2⟩, ?_⟩
        rfl
      · right; exact hw
    exact hle hzN
  have hKt : constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y ≤ (adjoin (constantExtensionInClosure K2 p n) G').restrictScalars K' := by
    refine sup_le (fun z hz => ?_) (adjoin_le_iff.2 hSG)
    exact IntermediateField.algebraMap_mem (adjoin (constantExtensionInClosure K2 p n) G') (⟨z, hz⟩ : constantExtensionInClosure K2 p n)
  have hle : galoisConstantCompositum K2 k y p n ≤ adjoin (constantExtensionInClosure K2 p n) G' := fun z hz => hKt hz
  haveI : Finite G' := hGf.to_subtype
  haveI : Algebra.IsAlgebraic (constantExtensionInClosure K2 p n) (Cl K') :=
    Algebra.IsAlgebraic.tower_top (K := K') (constantExtensionInClosure K2 p n)
  haveI : FiniteDimensional (constantExtensionInClosure K2 p n) (adjoin (constantExtensionInClosure K2 p n) G') :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

end KummerReductionSourceData
end G
end PadicSections
