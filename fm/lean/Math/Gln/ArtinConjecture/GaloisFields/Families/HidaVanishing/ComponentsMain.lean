import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Components
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open ArtinGalois.Fam ArtinGaloisProofs.HeckePointLift in
theorem ArtinGalois.Fam.HidaVanishing.pCo_holds : ArtinGalois.Fam.HidaVanishing.PCo := by
  unfold ArtinGalois.Fam.HidaVanishing.PCo
  intro _ hH _ _ _
  obtain ⟨hUp, -, hS, -, -, -, -⟩ := hH
  unfold ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hy s hsep
  obtain ⟨H, C, rfl, hC, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, ⟨l, -, hl⟩, -⟩ := hS B D c
  obtain ⟨f, hf, hfu⟩ := (hS B D c).2.2.2.2.2.1 b
  exact main C hC hUp.occurringPointsClosed₂ hUp.f64 𝓕 b l hl f hf hfu Z hZ y hy.2.1 s hsep
