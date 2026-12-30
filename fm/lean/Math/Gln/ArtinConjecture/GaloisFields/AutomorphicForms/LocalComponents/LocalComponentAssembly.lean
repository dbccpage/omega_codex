import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FiniteProductFactorization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.SphericalEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField
open scoped Classical
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.thLoc3J_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThLoc3J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThLoc3J
  intro hSep hIntw hThetaTranslatesAtPlace hKernelConjPlaceTranslation
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThLoc3
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, hk1⟩ := hThetaTranslatesAtPlace h1 h2 h3 h4 h5 h6 h7 h8 h9 k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, hk2⟩ := hKernelConjPlaceTranslation h1 h2 h3 h4 h5 h6 h7 h8 h9 k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i J φ a hE j Φs Φi hprod hfin v h hv ω E htest hdual hdist hlin hfw o => ?_⟩
  obtain ⟨a₀, ha⟩ := hk1 κ (le_of_max_le_left hκ) Tw hN S t ht i Φs Φi hprod hfin v h hv ω E htest hdual hdist hlin
    hfw o
  obtain ⟨σb, b₀, htr, hb⟩ := hk2 κ (le_of_max_le_right hκ) Tw hN S t ht i Φs Φi hprod hfin v h hv ω E htest hdual
    hdist hlin hfw o
  have hw : (g.Qs v h).w ∈ Tw.S := by
    rw [(g.hs v h).1]
    exact (Finset.mem_subtype).1 hv
  have hcw := ArtinGaloisProofs.ConjugatePlaceSphericalVector.conjOf_mem Tw hw
  have hsph := ArtinGaloisProofs.ConjugatePlaceSphericalVector.sph_of_eig hE j
  refine ⟨hIntw k _ _ (E.τ₁ o) a₀ (φ j) hsph (hE.2.1 j) fun l hl x =>
      hSep k _ Tw.S _ J φ a hE _ hw l (fun x => ha l hl x) j x, σb,
    hIntw k _ _ σb b₀ (φ j) hsph (hE.2.1 j) fun l hl x =>
      hSep k _ Tw.S _ J φ a hE _ hcw l (fun x => hb l hl x) j x, htr⟩
