import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Statement

noncomputable section

namespace PadicSections
namespace G

def PartnerOfProLHasLPowerOrder : Prop :=
  RootC1 → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' → ∀ g ∈ HE.GLa l D m' b, HE.IsProLElement l g →
    ∀ x ∈ HE.CorrespondenceFibre₂ (HE.PartnerPairLimitSetOfLevel p l D e1 t m' b) g, ∀ (hx : x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b)
      (M : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) [M.Normal], IsOpen (M : Set (HE.LevelConstantsFixingSubgroup p l D e1 m' b)) →
      ∃ a : ℕ, (⟨x, hx⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b) ^ (l ^ a) ∈ M

end G
end PadicSections

end
