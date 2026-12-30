import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IsotypicProjection
set_option autoImplicit false
namespace ArtinGaloisProofs.PureDataAtPlaces

theorem iso_eq {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) :
    ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ (g : x.G n) (a : σ.V), τ.π g (e a) = e (σ.π g a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) : τ.Iso σ := by
  obtain ⟨e, he⟩ := iso_eq h
  refine ⟨e.symm, fun g b => ?_⟩
  have := he g (e.symm b)
  simp only [LinearEquiv.apply_symm_apply] at this
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  apply e.injective
  simp [this]

theorem whittakerModel_subset_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) :
    σ.Wh ψ ⊆ τ.Wh ψ := by
  obtain ⟨e, he⟩ := iso_eq h
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp e.symm.toLinearMap, e a, fun u hu1 hu2 b => ?_, ?_⟩
  · have h1 : τ.π u b = e (σ.π u (e.symm b)) := by
      rw [← he]; simp
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, h1,
      LinearEquiv.symm_apply_apply]
    exact hΛ u hu1 hu2 _
  · funext g
    simp [he]

theorem whittakerModel_eq_of_iso₂ {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) :
    σ.Wh ψ = τ.Wh ψ :=
  Set.Subset.antisymm (whittakerModel_subset_of_iso h ψ) (whittakerModel_subset_of_iso (iso_symm h) ψ)

theorem iso_cc {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) {ω : x.Kˣ →* ℂˣ}
    (hc : σ.IsCentralCharacter ω) : τ.IsCentralCharacter ω := by
  obtain ⟨e, he⟩ := iso_eq (iso_symm h)
  intro z b
  apply (LinearEquiv.injective e)
  rw [← he, hc z (e b), LinearEquiv.map_smul]

theorem iso_sc {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hs : σ.SC) : τ.SC := by
  obtain ⟨e, he⟩ := iso_eq h
  intro i hi hin
  have h0 := hs i hi hin
  rw [eq_top_iff]
  intro b _
  have hb : e.symm b ∈ Submodule.span ℂ _ := h0 ▸ Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem (f := e.toLinearMap) hb
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hmap
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨c, ⟨u, a, rfl⟩, rfl⟩
  exact ⟨u, e a, by simp [he]⟩

theorem iso_dual {x : LocalCorrespondence.LF} {n : ℕ} {σ σ' τ : LocalCorrespondence.Irr x n} (h : σ.Iso σ') (hd : σ.IsDual τ) :
    σ'.IsDual τ := by
  obtain ⟨e, he⟩ := iso_eq (iso_symm h)
  obtain ⟨B, hB0, hB⟩ := hd
  refine ⟨B.comp e.toLinearMap, ?_, fun g a b => ?_⟩
  · intro h0
    apply hB0
    ext a b
    have := congrArg (fun L => L (e.symm a) b) h0
    simpa using this
  · simp [← he, hB]

end ArtinGaloisProofs.PureDataAtPlaces
