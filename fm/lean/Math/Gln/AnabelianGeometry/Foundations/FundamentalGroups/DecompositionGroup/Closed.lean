import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.StabiliserClosed

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR SpecialisationGaussData PlaceDecompositionGroup

theorem decompositionGroupClosed_holds : DecompositionGroupClosed := by
  intro K _ p l n a u _ _ _ _ P
  exact PlaceStabilizerClosed.isClosed_keep (K0 := RatFunc (HE.Cl K)) (M := MarkedLineTower l a) P.w

end G
end PadicSections
