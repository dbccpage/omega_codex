import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.PowerFixesLayer

namespace PadicSections
namespace G

open Polynomial IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem adjoin_adjoinSimple_gen_eq_top₂ (α : E) : adjoin F {AdjoinSimple.gen F α} = ⊤ := by
  apply IntermediateField.map_injective (F⟮α⟯).val
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rw [← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

section Rad

variable {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {a : F} {α : E}
  (hα : α ^ n = algebraMap F E a)

include hα in
theorem isIntegral_radical : IsIntegral F α :=
  ⟨X ^ n - C a, monic_X_pow_sub_C a (NeZero.ne n), by simp [hα]⟩

include hα in
theorem adjoinSimple_gen_pow_eq_algebraMap : (AdjoinSimple.gen F α) ^ n = algebraMap F F⟮α⟯ a := by
  apply Subtype.ext
  simp [hα]

include hζ hα in
theorem isSplittingField_radical_X_pow_sub_C : IsSplittingField F F⟮α⟯ (X ^ n - C a) where
  splits' := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap F F⟮α⟯).injective) (adjoinSimple_gen_pow_eq_algebraMap hα)
  adjoin_rootSet' := by
    have hint : IsIntegral F (AdjoinSimple.gen F α) :=
      (AdjoinSimple.isIntegral_gen F α).mpr (isIntegral_radical hα)
    have h1 : Algebra.adjoin F {AdjoinSimple.gen F α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, adjoin_adjoinSimple_gen_eq_top₂]
      rfl
    rw [eq_top_iff, ← h1]
    apply Algebra.adjoin_mono
    rintro _ rfl
    rw [mem_rootSet]
    refine ⟨X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (NeZero.ne n)) a, ?_⟩
    simp [adjoinSimple_gen_pow_eq_algebraMap hα]

include hζ hα in
theorem isGalois_simpleRadicalExtension (ha : a ≠ 0) (hn : (n : F) ≠ 0) : IsGalois F F⟮α⟯ := by
  have := isSplittingField_radical_X_pow_sub_C hζ hα
  exact IsGalois.of_separable_splitting_field (separable_X_pow_sub_C a hn ha)

end Rad

end G
end PadicSections
