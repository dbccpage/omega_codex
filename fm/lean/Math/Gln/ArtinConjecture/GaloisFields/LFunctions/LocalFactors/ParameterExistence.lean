import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.ParameterExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TwistExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WhittakerModels
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs

theorem ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.parEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.ParEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.ParEx
  intro k _ _ k' L K _ _ hS T r c t a ε rr hL
  obtain ⟨S', hS'⟩ := ArtinGaloisProofs.AdmissiblePointExistence.pt_ex T c t
  refine ⟨S', hS', fun w => ?_⟩
  obtain ⟨σ₁, h1⟩ := ArtinGaloisProofs.AdmissiblePointExistence.par_ex hL S' hS'.1 w r hS'.2.1
  obtain ⟨σb, hb⟩ := ArtinGaloisProofs.AdmissiblePointExistence.par_ex hL S' hS'.1 (conjOf w) r hS'.2.1
  exact ⟨σ₁, σb, ArtinGaloisProofs.ConjugateCompletionIso.tr _ σb, h1, hb, ArtinGaloisProofs.ConjugateCompletionIso.trp_self_tr _ σb⟩
