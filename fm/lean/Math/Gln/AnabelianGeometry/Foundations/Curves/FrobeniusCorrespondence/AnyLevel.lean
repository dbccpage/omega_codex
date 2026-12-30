import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.Statement

noncomputable section

namespace PadicSections
namespace G

def GeneralLevelSubgroupIndex : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ H k0, CIsLevel (p := p) (l := l) D m H k0 →
    ∃ i, t ∈ D.R i ∧ ∀ z ∈ k0, z ∈ D.R i

def PartnerConjLeftStableAtLevel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ H k0, CIsLevel (p := p) (l := l) D m H k0 →
    (∃ i, t ∈ D.R i ∧ ∀ z ∈ k0, z ∈ D.R i) →
    ∀ g x, (g, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0 → ∀ c ∈ H, (c * g * c⁻¹, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0

def PartnerExistsAtLevel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ H k0, CIsLevel (p := p) (l := l) D m H k0 →
    (∃ i, t ∈ D.R i ∧ ∀ z ∈ k0, z ∈ D.R i) →
    ∀ g ∈ H, ∃ x, (g, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0

theorem isLevel_of_le {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    {m m' : ℕ} (b : ℕ) (h : m ≤ m') :
    CIsLevel (p := p) (l := l) D m (HE.GLa l D m' b) (HE.LevelConstants p l D m' b) :=
  Or.inl ⟨m', b, h, rfl, rfl⟩

theorem levelSubgroupIndex_of_general (h : GeneralLevelSubgroupIndex) : LevelSubgroupIndex := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc m' b hm
  exact h p l hl hpl ka K hK D hR io ch hKo m t ht htc _ _ (isLevel_of_le D b hm)

theorem partnerConjLeftStable_of_atLevel (h : PartnerConjLeftStableAtLevel) : PartnerConjLeftStable := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hi g x hgx c hc
  exact h p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 _ _ (isLevel_of_le D b hm) hi
    g x hgx c hc

theorem partnerExists_of_atLevel (h : PartnerExistsAtLevel) : PartnerExists := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hi g hg
  exact h p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 _ _ (isLevel_of_le D b hm) hi g hg

theorem partnerBasic_of_level_clauses (hX : PartnerConjRightStable) (hP : PartnerProfinitePowStable) (hI : GeneralLevelSubgroupIndex)
    (hG : PartnerConjLeftStableAtLevel) (hO : PartnerExistsAtLevel) : LevelCorrespondenceBasic :=
  partnerBasic_of_clauses hX hP (levelSubgroupIndex_of_general hI) (partnerConjLeftStable_of_atLevel hG) (partnerExists_of_atLevel hO)

end G
end PadicSections

end
