import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.EigenHomomorphismRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.StuffleRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.Main
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem propositionAllCuspNumbers_of_foxData (hFOX : ExistsFoxData p) (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) (hG4 : G4N_Cut p) (hG6 : G6N_Cut p) :
    PropositionAllCuspNumbers p :=
  propositionAllCuspNumbers_of_blocks p hFOX (DerivativeNaturality.nat_main p) (ProjectorDerivativeVanishing.proj_deriv_proj_eq_zero_of_idempotent_of_cusp p (ExistsTypeProjector.proj_main p) hCuspTorsionRelations) hG4 hG6
    (existsMagnusSeriesMarkedBasis_of_anyBasis p (ExistsTypeProjector.surface_generators_free_basis p) (MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p)) (MagnusSeriesIdentities.magnusIdentityTwo_holds p) (MagnusSeriesIdentities.magnusIdentityThree_holds p)
    (magnusCoordRepMarkedBasis_of_anyBasis p (ExistsTypeProjector.surface_generators_free_basis p) (MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds p)) (derivTensorSumMarkedBasis_of_anyBasis p (ExistsTypeProjector.surface_generators_free_basis p) (MagnusSeriesIdentities.derivTensorSumAnyBasis_holds p))
    (MagnusSeriesIdentities.lengthOneBlockDiagonalisable_holds p) (MagnusSeriesIdentities.derivSymmetricPart_holds p)

theorem conditionDOfWCuspidal_of_foxData (hSch : OpenSubgroupTypeWithCusps p) (hRes : RestrictionStatement p) (hLink : LinkStatement p) (hFOX : ExistsFoxData p)
    (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) (hG4 : G4N_Cut p) (hG6 : G6N_Cut p) : ConditionDOfWCuspidal p :=
  conditionDOfWCuspidal_of_propositionAllCuspNumbers p hSch hRes hLink (propositionAllCuspNumbers_of_foxData p hFOX hCuspTorsionRelations hG4 hG6)

theorem conditionDUnderNoStableClass_of_foxData (hSch : OpenSubgroupTypeWithCusps p) (hRes : RestrictionStatement p) (hLink : LinkStatement p) (hFOX : ExistsFoxData p)
    (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) (hG4 : G4N_Cut p) (hG6 : G6N_Cut p) : ConditionDUnderNoStableClass p :=
  conditionDUnderNoStableClass_of_conditionDOfWCuspidal p (conditionDOfWCuspidal_of_foxData p hSch hRes hLink hFOX hCuspTorsionRelations hG4 hG6)

theorem conditionDForTripod_of_foxData (hSch : OpenSubgroupTypeWithCusps p) (hRes : RestrictionStatement p) (hLink : LinkStatement p) (hFOX : ExistsFoxData p)
    (hCuspTorsionRelations : CuspRelationsAtTorsionPoints p) (hG4 : G4N_Cut p) (hG6 : G6N_Cut p) : ConditionDForTripod p :=
  conditionDForTripod_of_conditionDOfWCuspidal p (conditionDOfWCuspidal_of_foxData p hSch hRes hLink hFOX hCuspTorsionRelations hG4 hG6)

end AbsoluteGrothendieck.MagnusFoxCusps.Top
