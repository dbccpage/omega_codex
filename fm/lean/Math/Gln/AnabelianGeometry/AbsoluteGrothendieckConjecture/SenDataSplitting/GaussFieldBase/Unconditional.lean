import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.W71.GaussFieldBase

theorem base_all (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.L0.BaseStatement p := leafBaseOverGaussField_of_restriction p AbsoluteGrothendieck.GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂

end AbsoluteGrothendieck.W71.GaussFieldBase
