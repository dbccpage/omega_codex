import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.IntegralLimit
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F11_one

theorem ArtinGalois.Fam.F11_one.n_join_holds : ArtinGalois.Fam.F11_one.N_join := by
  unfold ArtinGalois.Fam.F11_one.N_join
  intro hH hD hB
  unfold ArtinGalois.Fam.N_F11_1
  intro _ hUp hO hS hDe hF hR hN
  have hy : Hyps := ⟨hUp, hO, hS, hDe, hF, hR, hN⟩
  unfold HidaFamilyLimitTheorem AllF
  intro B D c 𝔊 φ0 𝓕 b Z hZ
  have hH' := hH hy
  have h := hH' B D c 𝔊 φ0 𝓕 b Z hZ
  obtain ⟨Zn, h1, h2, h3⟩ := h
  have hD' := hD hy
  have hd := hD' B D c 𝔊 φ0 𝓕 b Z hZ
  have ha := ArtinGaloisProofs.F11_one.integralLimit_of_separation hS hd hZ h2 h3
  have hB' := hB hy
  have hb := hB' B D c 𝔊 φ0 𝓕 b Z hZ Zn h1 h2 h3
  exact ⟨Zn, h1, h2, ha, hb⟩
