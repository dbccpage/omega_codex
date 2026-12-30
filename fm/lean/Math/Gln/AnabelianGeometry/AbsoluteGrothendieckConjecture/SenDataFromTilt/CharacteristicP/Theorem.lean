import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.FrobeniusPowerIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.GaloisDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.TraceFormBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.LaurentDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.TateSenConditions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.SenDataFromTilt.Stmt

theorem charP_tilt_descent_basis : CharPNormalCosetFamily := by
  intro p _ hp Cb _ _ _ _ _ _ TD I _ H Ub hH hcoc
  have hEm := normFieldLevelProps_holds TD
  have hdense := laurentUnionDense_holds TD
  have descentField2 := gammaActionOnNormField_holds TD
  have hT23 := dc_T23 TD hp hEm hdense descentField2
  exact exists_tilt_invertible_nullCol_base_change TD (existsGammaOfLevel_holds p) (existsOpenNormalCocycleClose_holds p) (tiltAlmostEtaleDescent_holds TD)
    (tiltAlmostOrthonormalBasis_holds TD) (ln_lin hp TD hEm hT23 descentField2 charPIterateSubOne_holds) I H Ub hH hcoc

end AbsoluteGrothendieck.SenDataFromTilt.CharP
