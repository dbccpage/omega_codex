import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.CharacterLifting
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.GeneratorRank
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankPropertyRestriction

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramified_tower_lifting_and_rank_of_kummer (hK : TowerKummerTheory) : UnramifiedTowerLiftingAndRank := by
  intro k L A _ _ _ _ _ l S hT h0
  exact ⟨character_lifting_unramified_tower hK l S hT h0, generator_rank_unramified_tower hK l S hT h0⟩

end G
end PadicSections

end
