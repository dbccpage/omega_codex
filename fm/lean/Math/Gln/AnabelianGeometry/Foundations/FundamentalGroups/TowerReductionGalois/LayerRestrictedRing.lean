import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.LayerBijective

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T E Fb : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  [Field E] [Algebra F E] [Algebra E M] [IsScalarTower F E M] [Field Fb] [Algebra L Fb]
  [Normal F E] [Normal F M] [Normal L Fb]

theorem layer_residueAction_of_eq_comap (B : ValuationSubring M) (r : B →+* T)
    (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)
    (ρ : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T))
    (hρ : ∀ (σ : M ≃ₐ[F] M) (b c : B), (c : M) = σ b → ρ σ (r b) = r c)
    (j : L →+* F) (hrL : ∀ c : L, ∃ h : algebraMap F M (j c) ∈ B, r ⟨_, h⟩ = algebraMap L T c)
    (A' : ValuationSubring E) (hA' : A' = B.comap (algebraMap E M))
    (res : A' →+* Fb) (hres : Function.Surjective res)
    (hker : ∀ a, res a = 0 ↔ A'.valuation (a : E) < 1)
    (red : E → Fb) (hred : ∀ (a : E) (h : a ∈ A'), red a = res ⟨a, h⟩)
    (hjL : ∀ c : L, ∃ h : algebraMap F E (j c) ∈ A', res ⟨_, h⟩ = algebraMap L Fb c)
    (φ : (E ≃ₐ[F] E) ≃* (Fb ≃ₐ[L] Fb))
    (hφ : ∀ (σ : E ≃ₐ[F] E) (a : E), a ∈ A' → red (σ a) = φ σ (red a)) :
    (∀ σ : M ≃ₐ[F] M, (∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = r b) →
      ∀ e : E, σ (algebraMap E M e) = algebraMap E M e) ∧
    ∀ τ : T ≃ₐ[L] T,
      ∃ σ : M ≃ₐ[F] M, ∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = τ (r b) := by
  subst hA'
  have hφ' : ∀ (σ : E ≃ₐ[F] E) (a a' : B.comap (algebraMap E M)), (a' : E) = σ a →
      res a' = φ σ (res a) := by
    intro σ a a' h
    rw [← hred _ a.2, ← hred _ a'.2, h]
    exact hφ σ a a.2
  refine ⟨fixes_layer_of_residueAction_fixes B r hr res hres hker hB ρ hρ φ hφ',
    exists_residueAction_eq_on_layer B r hr res hres hker hB ρ hρ φ hφ' ?_⟩
  intro c
  obtain ⟨h1, e1⟩ := hjL c
  obtain ⟨h2, e2⟩ := hrL c
  rw [← e1, layerResidueEmbedding_res, ← e2]
  congr 1
  exact Subtype.ext (IsScalarTower.algebraMap_apply F E M (j c)).symm

end

end G
end PadicSections
