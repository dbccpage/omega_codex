import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.LayerResidueMap

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T E Fb : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  [Field E] [Algebra F E] [Algebra E M] [IsScalarTower F E M] [Field Fb] [Algebra L Fb]
  (B : ValuationSubring M) (r : B →+* T) (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
  (res : B.comap (algebraMap E M) →+* Fb) (hres : Function.Surjective res)
  (hker : ∀ a, res a = 0 ↔ (B.comap (algebraMap E M)).valuation (a : E) < 1)
  (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)
  [Normal F E] (ρ : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T))
  (hρ : ∀ (σ : M ≃ₐ[F] M) (b c : B), (c : M) = σ b → ρ σ (r b) = r c)
  (φ : (E ≃ₐ[F] E) ≃* (Fb ≃ₐ[L] Fb))
  (hφ : ∀ (σ : E ≃ₐ[F] E) (a a' : B.comap (algebraMap E M)), (a' : E) = σ a →
    res a' = φ σ (res a))

include hB hρ hφ in
theorem layerResidueEmbedding_restrictNormal_key (σ : M ≃ₐ[F] M) (y : Fb) :
    LayerResidueEmbedding B r hr res hres hker (φ (σ.restrictNormal E) y) =
      ρ σ (LayerResidueEmbedding B r hr res hres hker y) := by
  obtain ⟨a, rfl⟩ := hres y
  have hm : σ.restrictNormal E a ∈ B.comap (algebraMap E M) := by
    show algebraMap E M (σ.restrictNormal E a) ∈ B
    rw [AlgEquiv.restrictNormal_commutes]
    exact (hB σ _).2 a.2
  rw [← hφ _ a ⟨_, hm⟩ rfl, layerResidueEmbedding_res, layerResidueEmbedding_res]
  symm
  exact hρ σ _ _ (AlgEquiv.restrictNormal_commutes σ E a)

include hr hres hker hB hρ hφ in
theorem fixes_layer_of_residueAction_fixes (σ : M ≃ₐ[F] M)
    (h : ∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = r b) (e : E) :
    σ (algebraMap E M e) = algebraMap E M e := by
  have h1 : φ (σ.restrictNormal E) = 1 := by
    ext y
    obtain ⟨a, rfl⟩ := hres y
    apply (LayerResidueEmbedding B r hr res hres hker).injective
    rw [AlgEquiv.one_apply, layerResidueEmbedding_restrictNormal_key B r hr res hres hker hB ρ hρ φ hφ,
      layerResidueEmbedding_res]
    exact h _ ⟨a, rfl⟩
  have h2 : σ.restrictNormal E = 1 := φ.injective (by rw [h1, map_one])
  rw [← AlgEquiv.restrictNormal_commutes, h2]
  rfl

include hB hρ hφ in
theorem exists_residueAction_eq_on_layer [Normal F M] [Normal L Fb]
    (hψL : ∀ c : L, LayerResidueEmbedding B r hr res hres hker (algebraMap L Fb c) = algebraMap L T c)
    (τ : T ≃ₐ[L] T) :
    ∃ σ : M ≃ₐ[F] M, ∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = τ (r b) := by
  let ψ := LayerResidueEmbedding B r hr res hres hker
  letI : Algebra Fb T := ψ.toAlgebra
  haveI : IsScalarTower L Fb T := IsScalarTower.of_algebraMap_eq fun c => (hψL c).symm
  let τ' : Fb ≃ₐ[L] Fb := τ.restrictNormal Fb
  refine ⟨(φ.symm τ').liftNormal M, fun b ⟨e0, he0⟩ => ?_⟩
  have hm : e0 ∈ B.comap (algebraMap E M) := by
    show algebraMap E M e0 ∈ B
    rw [he0]; exact b.2
  have hrb : r b = ψ (res ⟨e0, hm⟩) := by
    rw [layerResidueEmbedding_res]
    exact congrArg r (Subtype.ext he0.symm)
  rw [hrb, ← layerResidueEmbedding_restrictNormal_key B r hr res hres hker hB ρ hρ φ hφ, AlgEquiv.restrict_liftNormal,
    MulEquiv.apply_symm_apply]
  exact AlgEquiv.restrictNormal_commutes τ Fb _

end

end G
end PadicSections
