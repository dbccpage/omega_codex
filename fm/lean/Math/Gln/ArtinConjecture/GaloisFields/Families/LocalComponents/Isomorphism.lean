import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem iso_app {σ τ : LocalCorrespondence.Irr x n} {e : σ.V ≃ₗ[ℂ] τ.V}
    (he : ∀ g a, τ.π g (e a) = ((1 : x.Kˣ →* ℂˣ) (Matrix.GeneralLinearGroup.det g) : ℂ) • e (σ.π g a))
    (g : x.G n) (a : σ.V) : τ.π g (e a) = e (σ.π g a) := by
  rw [he g a]; simp

theorem iso_app_symm {σ τ : LocalCorrespondence.Irr x n} {e : σ.V ≃ₗ[ℂ] τ.V}
    (he : ∀ g a, τ.π g (e a) = ((1 : x.Kˣ →* ℂˣ) (Matrix.GeneralLinearGroup.det g) : ℂ) • e (σ.π g a))
    (g : x.G n) (b : τ.V) : e.symm (τ.π g b) = σ.π g (e.symm b) := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  have := iso_app he g (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

theorem sc_of_iso {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hs : σ.SC) : τ.SC := by
  obtain ⟨e, he⟩ := h
  intro i hi hin
  have h1 := hs i hi hin
  rw [eq_top_iff]
  intro b _
  have hb : e.symm b ∈ Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a} :=
    h1 ▸ Submodule.mem_top
  have hmap : Submodule.map (e : σ.V →ₗ[ℂ] τ.V)
      (Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}) ≤
      Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : τ.V), c = τ.π (RamanujanSelberg.uni u) a - a} := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨c, ⟨u, a, rfl⟩, rfl⟩
    refine ⟨u, e a, ?_⟩
    simp [map_sub, iso_app he]
  have := hmap ⟨e.symm b, hb, LinearEquiv.apply_symm_apply e b⟩
  exact this

theorem whittakerModel_subset_of_iso₃ {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (ψ : AddChar x.K Circle) : σ.Wh ψ ⊆ τ.Wh ψ := by
  obtain ⟨e, he⟩ := h
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp (e.symm : τ.V →ₗ[ℂ] σ.V), e a, fun u hu hu1 b => ?_, ?_⟩
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [iso_app_symm he, hΛ u hu hu1]
  · funext g
    simp [iso_app he]

theorem generic_of_iso {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hg : σ.Generic) : τ.Generic := fun ψ hc hne => by
  obtain ⟨W, hW, h0⟩ := hg ψ hc hne
  exact ⟨W, whittakerModel_subset_of_iso₃ h ψ hW, h0⟩

theorem iso_of_cast {m : ℕ} (h : n = m) {σ τ : LocalCorrespondence.Irr x n}
    (hi : LocalCorrespondence.Irr.Iso (h ▸ σ : LocalCorrespondence.Irr x m) (h ▸ τ : LocalCorrespondence.Irr x m)) : LocalCorrespondence.Irr.Iso σ τ := by
  subst h; exact hi
end loc

variable {F : Type} [Field F] [NumberField F]

theorem loc_of_iso {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (hl : ArtinGalois.Aut.Loc v φ σ)
    (h : σ.Iso τ) : ArtinGalois.Aut.Loc v φ τ := by
  obtain ⟨hs, T, hT0, hTe, hTc⟩ := hl
  obtain ⟨e, he⟩ := h
  refine ⟨hs, T.comp (e.symm : τ.V →ₗ[ℂ] σ.V), ?_, fun g y x => ?_, fun y hy => hTc _ hy⟩
  · intro h0
    apply hT0
    ext a : 1
    have := LinearMap.congr_fun h0 (e a)
    simpa using this
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [iso_app_symm he, hTe]

end ArtinGaloisProofs.TowerMemberLocalComponents
