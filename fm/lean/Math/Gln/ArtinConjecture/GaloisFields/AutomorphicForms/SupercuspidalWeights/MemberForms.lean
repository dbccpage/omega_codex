import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.IsomorphismInvariance
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.PureDataAtPlaces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces

theorem localMass_iso {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QS G) {m : ℕ} (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) {σ₁ σ₂ σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)}
    (h1 : σ₁.Iso σ₁') (h2 : σ₂.Iso σ₂') (b : ℂ) : Q.Bv Φ σ₁ σ₂ b ↔ Q.Bv Φ σ₁' σ₂' b := by
  unfold ArtinGalois.EllipticWhittakerLocal.QS.Bv
  rw [whittakerModel_eq_of_iso₂ h1, whittakerModel_eq_of_iso₂ h2]

theorem exists_memberForm {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    (hN : Tw.N = 2 * n + 1) (τ : ArtinGalois.PW.Mem Tw i) : ∃ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember (n := n) τ φ := by
  have hfl : τ.1 ∈ Tw.Floor i.1 := by
    obtain ⟨t0, ht0, hF⟩ := i.2.2
    have h : τ.1 ∈ (i.2.1 : Set Tw.Dat) := τ.2.1
    generalize τ.1 = t at h ⊢
    rw [hF] at h
    exact h.1
  obtain ⟨f, hf⟩ := hfl
  obtain ⟨n', pos, φ, cusp⟩ := f
  have hn : n' = 2 * n + 1 := hf.1.1.trans hN
  subst hn
  exact ⟨φ, cusp, hf⟩

end ArtinGaloisProofs.PureDataAtPlaces
