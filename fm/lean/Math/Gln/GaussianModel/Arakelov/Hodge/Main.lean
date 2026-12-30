import Gln.GaussianModel.Arakelov.Hodge.CurrentsAtInfinity
import Gln.GaussianModel.Arakelov.InfinitePlaces.ConjugatePlaces

namespace Arakelov.Hodge
open GaussianVarieties GaussianVarieties.Weil Arakelov.Statement

theorem theoremC [Ground] [Plain] : HodgeTheoryAtInfinitePlaces acts.theorem1 := (Places.local_group Count.theorem2).imp_right fun k v i =>
  have ⟨_, general, _, _, _, moves⟩ := exists_modelCurrents
  ⟨k v i, fun _ _ => Arch.compares_of general i fun h j w => exists_comparison w (moves h j w).1 (moves h j w).2 (Places.faithful Count.theorem2 w)⟩

end Arakelov.Hodge
