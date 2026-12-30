import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.LocalAbsoluteValue
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGaloisProofs.LocalAbsoluteValues

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.hAbSplit_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HAbSplit := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HAbSplit
  intro k _ _ g r v z
  refine ⟨fun a => ((ab a / loc g v a : ℝ) : ℂ) ^ z, ?_, ?_, ?_⟩
  · intro w hw y a
    show ((ab (a * RamanujanSelberg.finitePlaceEmbedding w y) / loc g v (a * RamanujanSelberg.finitePlaceEmbedding w y) : ℝ) : ℂ) ^ z = ((ab a / loc g v a : ℝ) : ℂ) ^ z
    rw [inv_jFin g v hw y a]
  · intro h a
    beta_reduce
    rw [key g v a z, loc_split g v h a]
    rfl
  · intro h a
    beta_reduce
    rw [key g v a z, loc_inert g v h a]
    rfl
