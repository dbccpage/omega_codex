import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.CharacterCokernelBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.CharacterForm
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.CharacterLifting

noncomputable section

namespace PadicSections
namespace G

open B

theorem character_eigen_of_kummer_of_unit_coker (hK : TowerKummerTheory) (hU : LayerUnitCokernelBounded)
    (hL : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
      (S : Set (HPlace k L)), twTowHyp k L A l S → CgLift l (towerGaloisGroup₂ k L A l S)) : TwEigC :=
  character_eigen_of_coker_bound_of_lift (character_coker_bound_of_kummer hK hU) (character_lift_of_group_lift hL)

end G
end PadicSections

end
