import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Defs

noncomputable section

namespace PadicSections
namespace G

def ConstantSubfieldsClosed : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∃ (k0 : Subfield D.Om) (k : Subfield (HE.Cl K)),
      (∀ x : D.Om, x ∈ k0 ↔ x ∈ HE.algebraicConstants p D) ∧ (∀ y : HE.Cl K, y ∈ k ↔ y ∈ HE.kSet (K := K) p) ∧
      (∀ x : D.Om, IsIntegral k0 x → x ∈ k0) ∧ Infinite k0 ∧
      (∀ y : HE.Cl K, IsIntegral k y → y ∈ k) ∧
      ∃ io' : k0 →+* k, ∀ c : k0, ((io' c : k) : HE.Cl K) = io c

end G
end PadicSections
