import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.IntersectionReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.FiniteRamification

noncomputable section

namespace PadicSections
namespace G
namespace TowerExhaustion

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem finRam_holds : FiniteRamification₂ :=
  fun k L A _ _ _ _ _ hk hL E hfd hg => finiteRamification_holds k L A hk hL E hfd hg

theorem u_holds : CurveSequenceStatements.TowerExhaustedByLevels (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q) :=
  TowerExhaustionOfFinite.u_of finRam_holds

end TowerExhaustion
end G
end PadicSections
