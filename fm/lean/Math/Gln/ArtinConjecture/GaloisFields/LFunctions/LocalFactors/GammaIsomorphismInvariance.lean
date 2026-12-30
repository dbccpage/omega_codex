import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessFixedParameters
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GammaFactorOfParameter
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem iso_equiv {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') :
    ∃ e : σ.V ≃ₗ[ℂ] σ'.V, ∀ g a, σ'.π g (e a) = e (σ.π g a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') : σ'.Iso σ := by
  obtain ⟨e, he⟩ := iso_equiv h
  refine ⟨e.symm, fun g a => ?_⟩
  have := he g (e.symm a)
  simp only [LinearEquiv.apply_symm_apply] at this
  simp [this]

theorem whittakerModel_subset_of_iso₄ {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (ψ : AddChar x.K Circle) :
    σ.Wh ψ ⊆ σ'.Wh ψ := by
  obtain ⟨e, he⟩ := iso_equiv h
  have hs : ∀ g b, e.symm (σ'.π g b) = σ.π g (e.symm b) := by
    intro g b
    have := he g (e.symm b)
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [this, LinearEquiv.symm_apply_apply]
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp e.symm.toLinearMap, e a, fun u hu h1 b => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs]
    exact hΛ u hu h1 _
  · funext g
    simp [he]

theorem whittakerModel_eq_of_iso₄ {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (ψ : AddChar x.K Circle) :
    σ.Wh ψ = σ'.Wh ψ :=
  Set.Subset.antisymm (whittakerModel_subset_of_iso₄ h ψ) (whittakerModel_subset_of_iso₄ (iso_symm h) ψ)

theorem cc_imp {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (ω : x.Kˣ →* ℂˣ) :
    σ.IsCentralCharacter ω → σ'.IsCentralCharacter ω := by
  obtain ⟨e, he⟩ := iso_equiv h
  intro hc z b
  have := he (RamanujanSelberg.blockScalarDiagonal n z) (e.symm b)
  simp only [LinearEquiv.apply_symm_apply] at this
  rw [this, hc, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]

theorem cc_iff {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (ω : x.Kˣ →* ℂˣ) :
    σ.IsCentralCharacter ω ↔ σ'.IsCentralCharacter ω := ⟨cc_imp h ω, cc_imp (iso_symm h) ω⟩

theorem iso_cast {x : LocalCorrespondence.LF} {n k : ℕ} {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (e : n = k) :
    (e ▸ σ : LocalCorrespondence.Irr x k).Iso (e ▸ σ') := by
  subst e; exact h

theorem le_eq {x : LocalCorrespondence.LF} {m n : ℕ} (D : LocalCorrespondence.Ms x) (τ : LocalCorrespondence.Irr x m) {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') :
    LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' := by
  funext P Pd ε
  unfold LocalCorrespondence.HasLocalLAndEpsilonFactors
  have hW : ∀ ψ, σ.Wh ψ = σ'.Wh ψ := whittakerModel_eq_of_iso₄ h
  have hW' : ∀ (k : ℕ) (e : n = k + 1) ψ, (e ▸ σ : LocalCorrespondence.Irr x (k + 1)).Wh ψ = (e ▸ σ' : LocalCorrespondence.Irr x (k + 1)).Wh ψ :=
    fun k e ψ => whittakerModel_eq_of_iso₄ (iso_cast h e) ψ
  simp only [cc_iff h, hW, hW']

theorem gam_shape {A B : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop} (hAB : A = B) (s : ℂ) :
    (if h : ∃ P Pd ε, A P Pd ε then h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s)
      else 0) =
    (if h : ∃ P Pd ε, B P Pd ε then h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s)
      else 0) := by
  subst hAB; rfl

theorem gam_eq {x : LocalCorrespondence.LF} {m n : ℕ} (D : LocalCorrespondence.Ms x) (τ : LocalCorrespondence.Irr x m) {σ σ' : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (s : ℂ) :
    rankinSelbergGamma D τ σ s = rankinSelbergGamma D τ σ' s := by
  unfold rankinSelbergGamma
  exact gam_shape (A := fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε)
    (B := fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) (by rw [le_eq D τ h]) s

end ArtinGaloisProofs.GammaFactorOfParameter
