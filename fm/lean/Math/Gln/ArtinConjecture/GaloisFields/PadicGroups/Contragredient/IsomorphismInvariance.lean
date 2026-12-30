import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitRieszRepresentative

theorem iso_eq {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) :
    ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ (g : x.G n) (a : σ.V), (τ.π g) (e a) = e ((σ.π g) a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) : τ.Iso σ := by
  obtain ⟨e, he⟩ := iso_eq h
  refine ⟨e.symm, fun g b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [he]

theorem whittakerModel_subset_of_iso₅ {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) :
    σ.Wh ψ ⊆ τ.Wh ψ := by
  obtain ⟨e, he'⟩ := iso_eq h
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, ?_, ?_⟩
  · intro u hu hu1 b
    obtain ⟨c, rfl⟩ := e.surjective b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he', LinearEquiv.symm_apply_apply]
    exact hΛ u hu hu1 c
  · funext g
    simp [he']

theorem whittakerModel_eq_of_iso₅ {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) :
    σ.Wh ψ = τ.Wh ψ :=
  le_antisymm (whittakerModel_subset_of_iso₅ h ψ) (whittakerModel_subset_of_iso₅ (iso_symm h) ψ)

theorem dual_cong {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' τ : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (hd : σ.IsDual τ) :
    σ'.IsDual τ := by
  obtain ⟨e, he⟩ := iso_eq h
  obtain ⟨B, hB, hinv⟩ := hd
  refine ⟨B ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · intro h0
    apply hB
    ext a b
    have := congrArg (fun L => L (e a) b) h0
    simpa using this
  · intro g a b
    obtain ⟨c, rfl⟩ := e.surjective a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]
    exact hinv g c b

end ArtinGaloisProofs.SplitRieszRepresentative
