import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Reduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false

theorem ArtinGalois.LocalConstantReductions.bounded_parameters_reduction_holds : ArtinGalois.LocalConstantReductions.TwistComparisonOfLocalConstants := by
  unfold ArtinGalois.LocalConstantReductions.TwistComparisonOfLocalConstants
  intro _ hM hB hO hMk hFG hFS hE22
  have hWa := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  exact ArtinGaloisProofs.e_l1c.main hM hB hO hMk hFG hFS hE22 hWa (ArtinGalois.EL.weilRepSecondReduction_holds hM.llc hWa) (ArtinGalois.EL.weilRepThirdReduction_holds hM.llc hWa)
    (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc)
