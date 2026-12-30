import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.OuterActionFactoring.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniFromCharacters
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.Main

namespace PadicSections
namespace G

theorem innerAction_of_split_frattini (hFG : GaloisGroupProLFinitelyGenerated) (hJ : LiftConjPreservesCharOnJ) (hJ0 : LiftConjPreservesCharVanishingOnJ)
    (hGal : TowerGaloisProperty) (hExt : TowerAutomorphismExtension) (hLim : TowerReductionExists) (hC3 : ConstantReductionRankOne) :
    TrivialLiftActsInner :=
  innerAction_of_frattini_of_continuity hFG (frattini_step_of_lift_conj hJ hJ0) hGal hExt (liftContinuity_of_extension hExt) hLim hC3

end G
end PadicSections
