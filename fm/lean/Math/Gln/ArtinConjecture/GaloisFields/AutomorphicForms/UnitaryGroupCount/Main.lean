import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.DimensionReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.PadicComplexComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.PadicCount
set_option autoImplicit false
open ArtinGalois.UnitaryFormCount ArtinGalois.DC

theorem ArtinGalois.DC.n_dc2_holds : ArtinGalois.DC.DefiniteCountOfAbstractCount := by
  unfold ArtinGalois.DC.DefiniteCountOfAbstractCount
  intro hA hD hC hDe hT hH hS hSC
  exact ArtinGaloisProofs.UnitaryCountDimensionReduction.divisionCount_of_dim_core hD (ArtinGaloisProofs.UnitaryCountDimensionReduction.core_of ArtinGaloisProofs.UnitaryCountDimensionReduction.absCP_holds hSC hA hC hDe hT hH hS)
