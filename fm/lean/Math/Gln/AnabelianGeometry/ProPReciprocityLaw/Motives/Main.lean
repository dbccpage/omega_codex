import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Subquotients
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.ChangeOfEmbedding
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.DeRham
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Faltings
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsEigenspaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Jacobians
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Subvarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Uniformisation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
include hp

theorem curveMembersAreParts : CurveMembersAreParts p :=
  curveMembersAreParts_of (eigenspacesAreParts hp) changeOfEmbedding
    (curveMembersAreEigenspaces hp (jacobiansExist p))

theorem globalMembersAreParts (tate : AxSenTate p) (approximation : Approximation)
    (homology : HomologyIsSum) (ring : ∃ B : DeRhamRing p, FontaineMazur B ∧ ConstituentsAreDeRham B)
    (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian) (lattices : AbelianUniformBounds.LatticeUniformBounds) : GlobalMembersAreParts p := by
  obtain ⟨B, fontaineMazur, constituents⟩ := ring
  exact globalMembersAreParts_of (eigenspacesAreParts hp) changeOfEmbedding
    (globalMembersAreAbelian B fontaineMazur (subquotientsAreDeRham B tate (lifting B tate))
      (levelsAreDeRham hp tate approximation homology constituents))
    (uniformisation quotient (jacobiansExist p))
    (subquotientsAreEigenspaces hp (faltings_of_lattices p lattices))

end MainClauses.AnabelianReciprocity.ProP.Motives
