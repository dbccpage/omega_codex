import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.OuterActionFactoring.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.CharacteristicBasis

namespace PadicSections
namespace G

theorem innerAction_of_frattini_of_continuity (hFG : GaloisGroupProLFinitelyGenerated) (hFrattiniAvoidField : LiftConjugationFrattiniQuotient) (hGal : TowerGaloisProperty)
    (hExt : TowerAutomorphismExtension) (hCont : LiftActionContinuous) (hLim : TowerReductionExists) (hC3 : ConstantReductionRankOne) :
    TrivialLiftActsInner :=
  innerAction_of_frattini_of_basis hFG hFrattiniAvoidField hGal characteristicOpenSubgroupBasis_holds hExt hCont hLim hC3

end G
end PadicSections
