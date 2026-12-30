import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.TensorFactor
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false

theorem ArtinGalois.AbelianUnramifiedComparison.abelianComparisonReduction_holds : ArtinGalois.AbelianUnramifiedComparison.AbelianComparisonReduction := fun hLoc hM =>
  ArtinGaloisProofs.AbelianParameterLocalExtension.core (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc) hLoc hM
