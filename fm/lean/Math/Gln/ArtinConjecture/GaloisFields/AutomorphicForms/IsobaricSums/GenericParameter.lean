import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericPoints
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TransportUniqueness
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.parGen2_holds : ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.ParGen2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.ParGen2
  intro hG hT k _ _ k' L K _ _ hS T r c t S hpt a ε rr hL w
  refine ⟨fun σ hσ => ?_, fun σb σ₂ hσb htr => ?_⟩
  · obtain ⟨h1, h2⟩ := hG k k' L K hS T r c t S hpt a ε rr hL w σ hσ
    exact ⟨h1, h2, ArtinGalois.EllipticWhittakerLocal.cC_holds _ _ σ⟩
  · obtain ⟨h1, h2⟩ := hG k k' L K hS T r c t S hpt a ε rr hL (conjOf w) σb hσb
    obtain ⟨σ₀, htr0, hg0, he0, -⟩ := hT k w r σb
    have htr0' : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb σ₀ := htr0
    have hi := ArtinGaloisProofs.ParameterIsoInvariance.iso_of_transport_of_transport htr0' htr
    exact ⟨ArtinGaloisProofs.ParameterIsoInvariance.gen_iso hi (hg0 h1), ArtinGaloisProofs.ParameterIsoInvariance.exponentBound_of_iso hi (he0 h2),
      ArtinGalois.EllipticWhittakerLocal.cC_holds _ _ σ₂⟩
