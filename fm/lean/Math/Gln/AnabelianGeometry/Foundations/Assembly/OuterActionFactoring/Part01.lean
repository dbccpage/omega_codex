import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Main
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Theorem
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueAutomorphismMain
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.AutomorphismOrder

namespace PadicSections
namespace G

theorem innerAction_of_frattini_of_basis (hFG : GaloisGroupProLFinitelyGenerated) (hFrattiniAvoidField : LiftConjugationFrattiniQuotient) (hGal : TowerGaloisProperty)
    (hBasis : FinitelyGeneratedProfiniteOpenBasis) (hExt : TowerAutomorphismExtension) (hCont : LiftActionContinuous) (hLim : TowerReductionExists)
    (hC3 : ConstantReductionRankOne) : TrivialLiftActsInner :=
  innerAction_of_trivial_on_tower hFG hFrattiniAvoidField hGal hBasis cgAutOrd_holds hExt hCont residueAutomorphismInduced_holds₂ hLim
    gaussRing_preserved rank_one_over_place hC3

end G
end PadicSections
