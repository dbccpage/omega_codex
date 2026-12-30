import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.TateSenConditions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP
open AbsoluteGrothendieck.SenDataFromTilt.Stmt

theorem charP_tilt_descent_basis_atEveryPrime : CharPNormalCosetFamilyAtEveryPrime := by
  intro p _ hp Cb _ _ _ _ _ _ TD I _ H Ub hH hcoc
  have hEm := normFieldLevelProps_holds TD
  have hdense := laurentUnionDense_holds TD
  have descentField2 := gammaActionOnNormField_holds TD
  have hT23 := tiltTateSenConditions_of_laurentUnionDense_atEveryPrime TD hp hEm hdense descentField2
  exact exists_tilt_invertible_nullCol_base_change_atEveryPrime TD (existsGammaOfLevel_holds p) (existsOpenNormalCocycleClose_holds p) (tiltAlmostEtaleDescent_holds TD)
    (tiltAlmostOrthonormalBasis_holds TD) (tiltDecompletionProductBasis_of_tateSen_atEveryPrime hp TD hEm hT23 descentField2 charPIterateSubOne_holds) I H Ub hH hcoc

end AbsoluteGrothendieck.SenDataFromTilt.CharP
