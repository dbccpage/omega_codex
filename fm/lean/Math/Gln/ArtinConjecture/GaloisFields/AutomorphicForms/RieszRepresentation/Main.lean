import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.ArchimedeanLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.RealityForSystems
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mz.archimedeanRatioOfHeckeOrthogonal_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.ArchimedeanRatioOfHeckeOrthogonal := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.ArchimedeanRatioOfHeckeOrthogonal
  intro hU hSp hFV hHO hP hH
  intro k _ _ k' L K _ _ hS T gc hbf g n O hn
  obtain ⟨κ₀, hκ⟩ := hP hH k k' L K hS T gc hbf g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hN S hSY V c C I hT hNm hL => ?_⟩
  refine ArtinGaloisProofs.RieszArchimedeanLinearity.arch_core S (hFV hH k g (2 * n + 1))
    (fun i τ τ' ψ φ h1 h2 h3 => hHO hH k k' L K hS T gc hbf g n O hn Tw hN i τ τ' ψ φ h1 h2 h3) ?_ V c C I hT hNm hL
  intro i
  obtain ⟨ψ, h1, h2, -⟩ := hκ κ hκ' Tw hN S hSY i
  exact ⟨ψ, h1, h2⟩

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mz.xAsReY_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XAsReY := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.XAsReY
  exact ArtinGaloisProofs.RieszArchimedeanLinearity.asReY
