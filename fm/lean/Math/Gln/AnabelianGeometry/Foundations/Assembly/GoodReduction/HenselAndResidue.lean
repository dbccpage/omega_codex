import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.ReductionNotPower
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueAutomorphismMain

namespace PadicSections
namespace G

theorem reductionOfNonPowerIsNonPower_holds : ReductionOfNonPowerIsNonPower :=
  reduction_not_pow_of_not_pow F0_holds.2.1 F0_holds.2.2.2.2.2.1

theorem multivariateHenselLemma_holds : MultivariateHenselLemma := multivariateHensel_holds

theorem residueAutomorphismInduced_holds : ResidueAutomorphismInduced := residueAutomorphismInduced_holds₂

end G
end PadicSections
