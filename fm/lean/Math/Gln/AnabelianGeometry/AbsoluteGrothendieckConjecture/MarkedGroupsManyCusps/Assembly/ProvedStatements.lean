import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.LengthTwoWordProjection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.LengthThreeCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem projDerivProjVanishes_holds : ProjDerivProjVanishes p := ProjectorDerivativeVanishing.proj_deriv_proj_eq_zero_of_projector_of_cusp_relations p (ExistsTypeProjector.proj_main p) (CuspTorsionRelations.cuspRelationsAtTorsionPoints_holds p)

theorem diagonalisableIntegerLengthTwo_holds : DiagonalisableIntegerLengthTwo p :=
  diagonalisableIntegerLengthTwo_of_blocks p (FoxCalculus.existsFoxData_holds p) (DerivativeNaturality.nat_main p) (projDerivProjVanishes_holds p) (LengthTwoWordProjection.g4n_main p) (ReducedMagnusExpansion.g6n_main p)
    (derivTensorSumMarkedBasis_of_anyBasis p (ExistsTypeProjector.surface_generators_free_basis p) (MagnusSeriesIdentities.derivTensorSumAnyBasis_holds p)) (MagnusSeriesIdentities.lengthOneBlockDiagonalisable_holds p) (MagnusSeriesIdentities.derivSymmetricPart_holds p)

theorem propositionAllCuspNumbers_holds : PropositionAllCuspNumbers p :=
  propositionAllCuspNumbers_of_foxData p (FoxCalculus.existsFoxData_holds p) (CuspTorsionRelations.cuspRelationsAtTorsionPoints_holds p) (LengthTwoWordProjection.g4n_main p) (ReducedMagnusExpansion.g6n_main p)

theorem conditionDOfWCuspidal_of_openSubgroupType (hSch : OpenSubgroupTypeWithCusps p) (hLink : LinkStatement p) : ConditionDOfWCuspidal p :=
  conditionDOfWCuspidal_of_propositionAllCuspNumbers p hSch (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictionToOpenSubgroup_holds₃ p) hLink (propositionAllCuspNumbers_holds p)

theorem conditionDUnderNoStableClass_of_openSubgroupType (hSch : OpenSubgroupTypeWithCusps p) (hLink : LinkStatement p) : ConditionDUnderNoStableClass p :=
  conditionDUnderNoStableClass_of_conditionDOfWCuspidal p (conditionDOfWCuspidal_of_openSubgroupType p hSch hLink)

theorem conditionDForTripod_of_openSubgroupType (hSch : OpenSubgroupTypeWithCusps p) (hLink : LinkStatement p) : ConditionDForTripod p :=
  conditionDForTripod_of_conditionDOfWCuspidal p (conditionDOfWCuspidal_of_openSubgroupType p hSch hLink)

end AbsoluteGrothendieck.MagnusFoxCusps.Top
