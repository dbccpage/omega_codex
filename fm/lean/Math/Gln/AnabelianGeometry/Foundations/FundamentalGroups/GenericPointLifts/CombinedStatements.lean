import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Extension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Part02

namespace PadicSections
namespace G

theorem lifts_nonempty_continuous_restrict_extend : PairLiftExists ∧ LiftTrivialNearIdentity ∧ AutomorphismRestrictsToTower ∧
    TowerAutomorphismExtends ∧ ValuationRingExtendsFromTower :=
  ⟨pairLiftExists_main, liftTrivialNearIdentity_main, automorphismRestrictsToTower_main, towerAutomorphismExtends_main,
    valuationRingExtendsFromTower_main⟩

end G
end PadicSections
