import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

def PartnerConjRightStable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (t : D.Om) (H : Subgroup (HE.GK K)) (k0 : Set D.Om) (g : HE.GK K) (x : HE.RatFuncZModGaloisGroup p),
    (g, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0 → ∀ c ∈ HE.ConstantsFixingSubgroup₂ p D e1 k0,
      (g, c * x * c⁻¹) ∈ HE.PartnerPairLimitSet p D e1 t H k0

def PartnerProfinitePowStable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K) (e1 : D.Om → HE.RatFuncZModClosure p)
    (t : D.Om) (H : Subgroup (HE.GK K)) (k0 : Set D.Om) (g g₁ : HE.GK K) (x x₁ : HE.RatFuncZModGaloisGroup p)
    (a : ProfiniteInteger), (g, x) ∈ HE.PartnerPairLimitSet p D e1 t H k0 → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
      (g₁, x₁) ∈ HE.PartnerPairLimitSet p D e1 t H k0

def LevelSubgroupIndex : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ m' b, m ≤ m' → ∃ i, t ∈ D.R i ∧ ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i

def PartnerConjLeftStable : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' →
    (∃ i, t ∈ D.R i ∧ ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i) →
    ∀ g x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b → ∀ c ∈ HE.GLa l D m' b,
      (c * g * c⁻¹, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b

def PartnerExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D →
    ∀ e1, HE.IsConstantFieldEmbedding p D e1 → ∀ m' b, m ≤ m' →
    (∃ i, t ∈ D.R i ∧ ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i) →
    ∀ g ∈ HE.GLa l D m' b, ∃ x, (g, x) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b

theorem partnerBasic_of_clauses (hX : PartnerConjRightStable) (hP : PartnerProfinitePowStable) (hI : LevelSubgroupIndex)
    (hG : PartnerConjLeftStable) (hO : PartnerExists) : LevelCorrespondenceBasic := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 MD m' b hm
  have hi := hI p l hl hpl ka K hK D hR io ch hKo m t ht htc m' b hm
  refine ⟨?_, hO p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hi,
    hG p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hi, ?_, ?_⟩
  · unfold HE.PartnerPairLimitSetOfLevel HE.PartnerPairLimitSet
    exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_closure
  · intro g x hgx c hc
    exact hX p K D e1 t _ _ g x hgx c hc
  · intro g x g₁ x₁ a hgx hg hx
    exact hP p K D e1 t _ _ g g₁ x x₁ a hgx hg hx

end G
end PadicSections

end
