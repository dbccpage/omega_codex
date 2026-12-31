import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.DegreeZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

theorem exists_algebraMap_eq_constantsEmbedding {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (hk : Finite k) (p n : ℕ) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) (c : k) :
    ∃ b : k3, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') =
      constantsEmbedding₂ K2 k c := by
  have : Fintype k := Fintype.ofFinite k
  set q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  set x : constantExtensionInClosure K2 p n := ⟨constantsEmbedding₂ K2 k c, le_constantExtension K2 p n (algebraMap k K2 c).2⟩
  have hx : x ^ q = x := by
    apply Subtype.ext
    show (constantsEmbedding₂ K2 k c) ^ q = constantsEmbedding₂ K2 k c
    rw [← map_pow, FiniteField.pow_card]
  have halg : IsAlgebraic k3 x := by
    refine ⟨X ^ q - X, FiniteField.X_pow_card_sub_X_ne_zero k3 hq, ?_⟩
    simp [hx]
  obtain ⟨b, hb⟩ := hF3.2.2 x halg
  exact ⟨b, by rw [hb]⟩

end KummerReductionSourceData
end G
end PadicSections
