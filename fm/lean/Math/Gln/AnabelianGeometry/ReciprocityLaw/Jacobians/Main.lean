import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Averaging
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Correspondences
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.CurveThroughOrigin
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Hom
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.LargeNumberField
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.PushForward
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Quotient
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Torsion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians

theorem homIsCorrespondence : HomIsCorrespondence :=
  homIsCorrespondence_of pushForward values torsionOfJacobian

theorem faltings_classGroups (hJ : JacobianExists) (hF : FaltingsHolds) : ProPGrothendieck.FW.F1 ∧ ProPGrothendieck.FW.F2 :=
  have h := faltingsNearOne_of hJ hF descent torsionOfJacobian homIsCorrespondence
  ⟨Average.semisimple h, Average.tate (correspondences_of pushForward) h⟩

theorem quotientOfJacobian (hJ : JacobianExists) (hF : FaltingsHolds) (hS : OntoSimple) :
    Motives.QuotientOfJacobian :=
  quotientOfJacobian_of hJ hF hS curveThroughOrigin torsionOfJacobian homIsCorrespondence

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
