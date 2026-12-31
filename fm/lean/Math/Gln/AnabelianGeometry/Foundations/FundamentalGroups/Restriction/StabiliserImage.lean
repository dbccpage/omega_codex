import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerLifting

variable {L K₀ K₁ : Type} [Field L] [Field K₀] [Field K₁] [Algebra L K₀] [Algebra L K₁]
  [Algebra K₀ K₁] [IsScalarTower L K₀ K₁]

theorem lift [IsGalois L K₁] (f : (K₁ ≃ₐ[L] K₁) →* (K₀ ≃ₐ[L] K₀))
    (hf : ∀ s y, algebraMap K₀ K₁ (f s y) = s (algebraMap K₀ K₁ y))
    (W₁ : ValuationSubring K₁) (W₀ : ValuationSubring K₀) (hW : W₁.comap (algebraMap K₀ K₁) = W₀)
    (ta : K₀ ≃ₐ[L] K₀) (hta : ∀ a, ta a ∈ W₀ ↔ a ∈ W₀) :
    ∃ s : K₁ ≃ₐ[L] K₁, (∀ a, s a ∈ W₁ ↔ a ∈ W₁) ∧ f s = ta := by
  have hG : IsGalois K₀ K₁ := IsGalois.tower_top_of_isGalois L K₀ K₁
  have hA : ∀ y, algebraMap K₀ K₁ y ∈ W₁ ↔ y ∈ W₀ := fun y => by
    rw [← hW, ValuationSubring.mem_comap]
  let si : K₁ ≃ₐ[L] K₁ := ta.liftNormal K₁
  have hsi : f si = ta := by
    refine AlgEquiv.ext fun y => (algebraMap K₀ K₁).injective ?_
    rw [hf]
    exact AlgEquiv.liftNormal_commutes ta K₁ y
  let W₂ : ValuationSubring K₁ := W₁.comap si.toRingEquiv.toRingHom
  have hW₂ : ∀ x, x ∈ W₂ ↔ si x ∈ W₁ := fun x => Iff.rfl
  have htr : ∀ a : K₀, algebraMap K₀ K₁ a ∈ W₁ ↔ algebraMap K₀ K₁ a ∈ W₂ := by
    intro a
    rw [hW₂, ← hf, hsi, hA, hA, hta]
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K₀ K₁ hG W₁ W₂ htr
  let τ : K₁ ≃ₐ[L] K₁ := σ.restrictScalars L
  have hτ : f τ = 1 := by
    refine AlgEquiv.ext fun y => (algebraMap K₀ K₁).injective ?_
    rw [hf]
    exact σ.commutes y
  refine ⟨si * τ, fun a => (hW₂ _).symm.trans (hσ a), ?_⟩
  rw [map_mul, hsi, hτ, mul_one]

omit [IsScalarTower L K₀ K₁] in
theorem into (f : (K₁ ≃ₐ[L] K₁) →* (K₀ ≃ₐ[L] K₀))
    (hf : ∀ s y, algebraMap K₀ K₁ (f s y) = s (algebraMap K₀ K₁ y))
    (W₁ : ValuationSubring K₁) (W₀ : ValuationSubring K₀) (hW : W₁.comap (algebraMap K₀ K₁) = W₀)
    (s : K₁ ≃ₐ[L] K₁) (hs : ∀ a, s a ∈ W₁ ↔ a ∈ W₁) : ∀ a, f s a ∈ W₀ ↔ a ∈ W₀ := by
  have hA : ∀ y, algebraMap K₀ K₁ y ∈ W₁ ↔ y ∈ W₀ := fun y => by
    rw [← hW, ValuationSubring.mem_comap]
  intro a
  rw [← hA, ← hA, hf]
  exact hs _

end StabilizerLifting
end G
end PadicSections
