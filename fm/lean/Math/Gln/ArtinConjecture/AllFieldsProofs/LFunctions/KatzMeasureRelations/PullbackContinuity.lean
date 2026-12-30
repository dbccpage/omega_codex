import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.RayClassFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

theorem ArtinAllFieldsProofs.Z.G.headPullContAll_holds : ArtinAllFieldsProofs.Z.G.HeadPullContAll := by
  intro p _ K _ S rec hrec f hf
  exact ArtinAllFieldsLemmas.FiniteOrderTwistDensity.continuous_pull rec hrec.1 hf
