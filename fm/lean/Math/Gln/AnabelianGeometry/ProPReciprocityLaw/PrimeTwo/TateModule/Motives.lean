import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.PrymEigenspacesOnJacobians
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.DeRham
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Eigenspaces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open AnabelianReciprocityLaw.DeRham ProP.Motives

variable (p : ℕ) [Fact p.Prime]

theorem curveMembersAreParts : CurveMembersAreParts p :=
  curveMembersAreParts_of eigenspacesAreParts changeOfEmbedding
    (curveMembersAreEigenspaces (jacobiansExist p))

theorem globalMembersAreParts (tate : AxSenTate p) (approximation : Approximation)
    (homology : HomologyIsSum) (ring : ∃ B : DeRhamRing p, FontaineMazur B ∧ ConstituentsAreDeRham B)
    (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian) (lattices : AbelianUniformBounds.LatticeUniformBounds) : GlobalMembersAreParts p := by
  obtain ⟨B, fontaineMazur, constituents⟩ := ring
  exact globalMembersAreParts_of eigenspacesAreParts changeOfEmbedding
    (globalMembersAreAbelian B fontaineMazur (subquotientsAreDeRham B tate (lifting B tate))
      fun N τ h => isDeRham_of_isCurveRep tate approximation homology constituents (levelsAreCurves p N τ h))
    (uniformisation quotient (jacobiansExist p))
    (subquotientsAreEigenspaces (faltings_of_lattices p lattices))

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
