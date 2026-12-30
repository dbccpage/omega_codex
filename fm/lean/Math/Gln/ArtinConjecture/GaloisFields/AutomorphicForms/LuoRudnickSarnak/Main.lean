import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.RankinSelbergWeights
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.ComparisonReductions.luoRudnickSarnakOfLocalGlobal_holds : ArtinGalois.ComparisonReductions.LuoRudnickSarnakOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.LuoRudnickSarnakOfLocalGlobal ArtinGalois.LocalConstantReductions.LuoRudnickSarnakOfComparison
  intro _ _ _ _
  intro F _ _ f hf
  exact ArtinGaloisProofs.LuoRudnickSarnakBound₂.bound f hf
