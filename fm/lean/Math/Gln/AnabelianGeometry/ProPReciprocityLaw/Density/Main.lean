import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.BigAtCharacter
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.InvariantSupport
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Magnus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Monsky
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Tate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter

theorem localBigMonodromy (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → LocalDensity p) :
    LocalBigMonodromy := fun p _ _ _ _ _ _ _ _ _ _ hp hX =>
  hasBigMonodromy_of_steps hX (tateInertia p) (monsky hX.surface) (invariantSupport hX.surface hp)
    (magnusTrace hX.surface (le_trans (by decide) hX.six_le)) clifford (bigAtCharacter (density p hp) hX)

end MainClauses.AnabelianReciprocity.ProP.Density
