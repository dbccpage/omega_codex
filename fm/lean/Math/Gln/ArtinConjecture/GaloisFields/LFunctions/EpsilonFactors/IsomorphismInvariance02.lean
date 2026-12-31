import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuousInParameter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonPartCongruence

theorem rankinSelbergEpsilon_congr {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ σ' : LocalCorrespondence.Irr x m)
    (h : ∀ P Pd ε, LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s := by
  have e : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' := by
    funext P Pd ε; exact propext (h P Pd ε)
  have key : ∀ Q Q' : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop, Q = Q' →
      (if h : ∃ P Pd ε : ℂ → ℂ, Q P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then h.choose_spec.choose_spec.choose s else 0) =
      (if h : ∃ P Pd ε : ℂ → ℂ, Q' P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then h.choose_spec.choose_spec.choose s else 0) := by
    rintro Q _ rfl; rfl
  exact key _ _ e

theorem whittakerModel_subset_of_intertwiner {x : LocalCorrespondence.LF} {m : ℕ} (σ σ' : LocalCorrespondence.Irr x m) (e : σ.V ≃ₗ[ℂ] σ'.V)
    (he : ∀ g a, σ'.π g (e a) = e (σ.π g a)) (ψ : AddChar x.K Circle) : σ.Wh ψ ⊆ σ'.Wh ψ := by
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp e.symm.toLinearMap, e a, ?_, ?_⟩
  · intro u hu hu1 b
    have h1 : σ'.π u b = e (σ.π u (e.symm b)) := by
      rw [← he u (e.symm b), LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, LinearEquiv.symm_apply_apply]
    exact hΛ u hu hu1 _
  · funext g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]

theorem iso_data {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') :
    ∃ e : σ.V ≃ₗ[ℂ] σ'.V, ∀ g a, σ'.π g (e a) = e (σ.π g a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem iso_whittakerModel_eq {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') (ψ : AddChar x.K Circle) :
    σ.Wh ψ = σ'.Wh ψ := by
  obtain ⟨e, he⟩ := iso_data h
  have he' : ∀ g b, σ.π g (e.symm b) = e.symm (σ'.π g b) := by
    intro g b
    apply e.injective
    rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact Set.Subset.antisymm (whittakerModel_subset_of_intertwiner σ σ' e he ψ) (whittakerModel_subset_of_intertwiner σ' σ e.symm he' ψ)

theorem cc_iff {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') (ω : x.Kˣ →* ℂˣ) :
    σ.IsCentralCharacter ω ↔ σ'.IsCentralCharacter ω := by
  obtain ⟨e, he⟩ := iso_data h
  constructor
  · intro hc z b
    have := he (RamanujanSelberg.blockScalarDiagonal m z) (e.symm b)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, hc, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  · intro hc z a
    apply e.injective
    rw [← he, hc, LinearEquiv.map_smul]

theorem le_iff {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ')
    (P Pd ε : ℂ → ℂ) : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε := by
  have hW : ∀ ψ, σ.Wh ψ = σ'.Wh ψ := iso_whittakerModel_eq h
  have hW' : ∀ k (h' : m = k + 1) ψ, (h' ▸ σ : LocalCorrespondence.Irr x (k + 1)).Wh ψ = (h' ▸ σ' : LocalCorrespondence.Irr x (k + 1)).Wh ψ := by
    intro k h' ψ; subst h'; exact hW ψ
  have hC : ∀ ω, σ.IsCentralCharacter ω ↔ σ'.IsCentralCharacter ω := cc_iff h
  unfold LocalCorrespondence.HasLocalLAndEpsilonFactors
  simp only [hW, hW', hC]

theorem rankinSelbergEpsilon_iso {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ')
    (s : ℂ) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s :=
  rankinSelbergEpsilon_congr D τ σ σ' (le_iff D τ h) s

end ArtinGaloisProofs.EpsilonPartCongruence
