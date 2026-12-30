import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Assembly
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section

theorem ArtinGalois.Fam.HidaExistenceSeparation.twistedNonvanishingTowers_holds : ArtinGalois.Fam.HidaExistenceSeparation.HidaFamilyExistence := ArtinGaloisProofs.HidaGeneralisedEigenvectors.twistedNonvanishingTowers

theorem ArtinGalois.Fam.HidaExistenceSeparation.n_join_holds : ArtinGalois.Fam.HidaExistenceSeparation.N_join := by
  unfold ArtinGalois.Fam.HidaExistenceSeparation.N_join
  intro h13 h13o hD hS1 hS2 hC _ hH B D c 𝔊 φ0 𝓕 b Z hZ
  obtain ⟨χ0, y0, Fs0, h0, -⟩ := hD hH B D c 𝔊 φ0 𝓕 b Z hZ 1 one_ne_zero
  obtain ⟨Zn, h1, hcap⟩ := ArtinGalois.Fam.HidaExistenceSeparation.twistedNonvanishingTowers_holds hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ χ0 y0 Fs0 h0
  have hcap' : ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ArtinGalois.Fam.HidaExistenceSeparation.Cap 𝓕 Z Zn χ y Fs := fun χ y Fs hy =>
    hC ArtinGalois.Fam.HidaExistenceSeparation.twistedNonvanishingTowers_holds hS1 hS2 hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ Zn h1 χ0 y0 Fs0 χ y Fs h0 hy hcap
  refine ⟨Zn, h1, hcap', ?_⟩
  intro χ y Fs hy
  obtain ⟨s, P, hm, hd, hl, he, hsep⟩ := hS1 hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ Zn h1 χ y Fs hy (hcap' χ y Fs hy)
  exact ⟨s, P, hm, hS2 hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ Zn h1 χ y Fs hy (hcap' χ y Fs hy) s P
    ⟨hm, hd, hl, he, hsep⟩, hd, hl, he⟩
