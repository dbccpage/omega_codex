import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs

noncomputable section

namespace PadicSections
namespace K
namespace S3Base

variable (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] (p : ℕ)

theorem mem_iff (σ : E ≃ₐ[F] E) : σ ∈ S3N Om F E p ↔
    ∀ H : Subgroup (E ≃ₐ[F] E), (H.Normal ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
      (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ H) ∧ IsProPQuotient p H) → σ ∈ H := by
  unfold S3N
  simp only [Subgroup.mem_iInf]

theorem nNormal : (S3N Om F E p).Normal := by
  constructor
  intro n hn g
  rw [mem_iff] at hn ⊢
  intro H hH
  exact hH.1.conj_mem n (hn H hH) g

theorem nClosed : IsClosed (S3N Om F E p : Set (E ≃ₐ[F] E)) := by
  have : (S3N Om F E p : Set (E ≃ₐ[F] E)) = ⋂ (H : Subgroup (E ≃ₐ[F] E))
      (_ : H.Normal ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
        (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ H) ∧ IsProPQuotient p H), (H : Set (E ≃ₐ[F] E)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_iInter]
    exact mem_iff Om F E p σ
  rw [this]
  exact isClosed_iInter fun H => isClosed_iInter fun hH => hH.2.1

variable {Om F E} in
theorem stab_le {W : ValuationSubring E} (hW : W ∈ S3Over Om F E) :
    S3Stab F E W ≤ S3N Om F E p := by
  intro σ hσ
  rw [mem_iff]
  intro H hH
  exact hH.2.2.1 W hW hσ

end S3Base
end K
end PadicSections

end
