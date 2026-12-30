import Gln.AnabelianGeometry.TeichmullerForms.Prym.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Compactification

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym

theorem hasPrymLevels [Rigidity.RiemannExistence] {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) (𝒳 : Moduli.GenericCurve g P) : 𝒳.HasPrymLevels p :=
  TorelliLevels.hasPrymLevels 𝒳 hg hP (torelliLevels hg hP) (largeRamification hg hP)

end MainClauses.AnabelianReciprocity.Forms.Prym
