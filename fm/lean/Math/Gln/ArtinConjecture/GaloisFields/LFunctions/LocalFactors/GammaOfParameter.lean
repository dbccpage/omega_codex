import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.GammaIsomorphismInvariance
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.gamPar2_holds : ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.GamPar2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.GamPar2
  intro hT hP k _ _ k' L K _ _ hS T r c t S S' hc hc' a ε rr a' ε' rr' hL hL' w
  refine ⟨fun σ σ' h h' D m τ s => ArtinGaloisProofs.GammaFactorOfParameter.gam_eq D τ (hP k k' L K hS T r c t S S' hc hc' a ε rr a' ε' rr' hL hL' w σ σ' h h') s, ?_⟩
  intro σb σb' σ₂ σ₂' hb hb' htr htr' D m τ s
  have hI := hP k k' L K hS T r c t S S' hc hc' a ε rr a' ε' rr' hL hL' (ArtinGalois.PW.conjOf w) σb σb' hb hb'
  obtain ⟨σ₀, -, -, -, hu⟩ := hT k w r σb
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.GammaFactorOfParameter.iso_equiv hI
  obtain ⟨e, Tr, hec, hek, hπ⟩ := htr'
  have htr'' : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb σ₂' := by
    refine ⟨e, f.trans Tr, hec, hek, fun x y => ?_⟩
    simp only [LinearEquiv.trans_apply, ← hf, hπ]
  rw [← hu σ₂ htr D m τ s, ← hu σ₂' htr'' D m τ s]
