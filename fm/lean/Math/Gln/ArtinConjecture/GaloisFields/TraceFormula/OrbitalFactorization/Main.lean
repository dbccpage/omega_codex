import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem hFactJ_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HFactJ := by
  intro h1 h2 h3 h4 h5 h6
  unfold ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  unfold ForLargeUniformSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc _ g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr r' hr' => ?_⟩⟩⟩
  subst hr'
  have hR := (Finset.mem_Icc.mp hr).2
  exact ArtinGaloisProofs.OrbitalKernelFactorization.factB h1 h2 h3 h4 h5 h6 T gc g n O κ Tw S M r' (by omega)

end ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
