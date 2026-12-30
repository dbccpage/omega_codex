import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NormalisedTowersAreCurves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Asymmetric
import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Conclusion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem asymmetricEigenformsAreCurves : AsymmetricEigenformsAreCurves :=
  Eigenforms.asymmetricEigenformsAreCurves_of_normalised eigenformsAreCurves Tower.exactMatchingTheorem
    Tower.exactTowerTheorem

end MainClauses.AnabelianReciprocity.ProP
