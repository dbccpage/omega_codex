import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Main
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.SplitExtension
import Gln.AnabelianGeometry.TeichmullerForms.Ihara.Action

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup

theorem iharaIsomorphism : IharaIsomorphism :=
  Ihara.iharaIsomorphism_of_surjective lGroupTheorem_holds
    ((Ihara.surjectiveForSomeMarking PadicSections.GrothendieckTeichmullerTheory.main).iharaValue lGroupTheorem_holds)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
