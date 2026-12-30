import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ConstantOnRamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WhittakerUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ComponentsIsomorphic
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonConstantInFamily
open DworkFamily.St ArtinGalois.FieldTowers

theorem le_eq1 {x : LocalCorrespondence.LF} {n m : ℕ} (D : LocalCorrespondence.Ms x) {σ σ' : LocalCorrespondence.Irr x n} (τ : LocalCorrespondence.Irr x m) (h : σ.Iso σ') :
    LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ = LocalCorrespondence.HasLocalLAndEpsilonFactors D σ' τ := by
  funext P Pd ε
  unfold LocalCorrespondence.HasLocalLAndEpsilonFactors
  have hW : ∀ ψ, σ.Wh ψ = σ'.Wh ψ := ArtinGaloisProofs.WhittakerKirillovProducts.whittakerModel_congr_iso h
  have hW' : ∀ (k : ℕ) (e : n = k + 1) ψ, (e ▸ σ : LocalCorrespondence.Irr x (k + 1)).Wh ψ = (e ▸ σ' : LocalCorrespondence.Irr x (k + 1)).Wh ψ := by
    intro k e ψ
    subst e
    exact ArtinGaloisProofs.WhittakerKirillovProducts.whittakerModel_congr_iso h ψ
  simp only [hW, hW']

theorem eps_eq1 {x : LocalCorrespondence.LF} {n m : ℕ} (D : LocalCorrespondence.Ms x) {σ σ' : LocalCorrespondence.Irr x n} (τ : LocalCorrespondence.Irr x m) (h : σ.Iso σ') (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D σ τ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D σ' τ s := by
  let f : ((ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) → ℂ := fun L =>
    if h : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then h.choose_spec.choose_spec.choose s else 0
  show f (LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ) = f (LocalCorrespondence.HasLocalLAndEpsilonFactors D σ' τ)
  rw [le_eq1 D τ h]

theorem sameFam_refl' {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    (ht : t ∈ Tw.Floor e) : ArtinGalois.PW.SameFam Tw e t t := by
  obtain ⟨f, hm⟩ := ht
  refine ⟨f, f, ArtinGaloisProofs.FamilyCount.member_n hm, ArtinGaloisProofs.FamilyCount.member_n hm, hm, hm,
    ⟨fun z => (f.cusp.cen z).choose, fun z g => (f.cusp.cen z).choose_spec g,
      fun z g => (f.cusp.cen z).choose_spec g⟩, fun w _ => ?_⟩
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex f (ArtinGaloisProofs.FamilyCount.member_sph hm) w
  exact ⟨σ, σ, hσ, hσ, ArtinGaloisProofs.FamilyCount.iso_refl _⟩

theorem fam_mem {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {n : ℕ} (hN : Tw.N = 2 * n + 1)
    (i : ArtinGalois.PW.Fam Tw) : ∃ t' ∈ i.2.1, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : _),
      Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ := by
  obtain ⟨e, F, t, ht, hF⟩ := i
  refine ⟨t, ?_, ?_⟩
  · show t ∈ F
    rw [hF]
    exact ⟨ht, sameFam_refl' ht⟩
  · obtain ⟨⟨n1, p1, φ1, c1⟩, hm⟩ := ht
    have hn : n1 = 2 * n + 1 := (ArtinGaloisProofs.FamilyCount.member_n hm).trans hN
    subst hn
    exact ⟨φ1, c1, hm⟩

end ArtinGaloisProofs.EpsilonConstantInFamily
