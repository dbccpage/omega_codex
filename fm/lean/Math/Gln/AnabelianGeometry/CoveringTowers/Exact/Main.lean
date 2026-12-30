import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Limit
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

theorem normalisationTheorem : NormalisationTheorem :=
  Exact.Twist.normalisationTheorem_of fun _ _ _ _ _ _ h =>
    Exact.Twist.equalityStep h (by apply Exact.classStep)

end MainClauses.AnabelianReciprocity.Tower
