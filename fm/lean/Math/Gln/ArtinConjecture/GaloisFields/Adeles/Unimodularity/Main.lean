import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
set_option autoImplicit false

theorem ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds : ArtinGalois.AdelicMeasuresSpectralDensities.UnimodularityClaim := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.UnimodularityClaim ArtinGalois.AdelicMeasuresSpectralDensities.Unimod
  intro k _ _ r Z
  have := Z.h
  exact ⟨ArtinGaloisProofs.a12_unimod.g_right Z.μ, ArtinGaloisProofs.a12_unimod.g_inv Z.μ, ArtinGaloisProofs.a12_unimod.u_right Z, ArtinGaloisProofs.a12_unimod.u_inv Z⟩
