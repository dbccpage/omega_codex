import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.ProPReciprocityTheorem
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.CurvesFromReciprocity
import Gln.AnabelianGeometry.CoveringTowers.Forms.Conclusion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem eigenformsAreCurves : EigenformsAreCurves :=
  Eigenforms.eigenformsAreCurves_of_proPReciprocity AnabelianReciprocityLaw.typeOfModel proPReciprocity curveIsUnique Tower.towerTheorem
    Tower.curveTheorem

end MainClauses.AnabelianReciprocity.ProP
