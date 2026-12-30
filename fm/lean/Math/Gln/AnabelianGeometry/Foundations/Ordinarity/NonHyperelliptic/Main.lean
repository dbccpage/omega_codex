import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.DegreeTwoFunction
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.StableSubfield
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.FixedPlace

universe u

namespace PadicSections
namespace O

theorem not_hyperelliptic_of_free_aut (q : ℕ) (hU : UniformizersExist.{u}) (hP : PoleDegreeEqFieldDegree.{u}) (hR : RiemannRochLargeDegreeUpperBound.{u})
    (hM : MobiusFixesPlace.{u}) (hB : QuadraticPlaceFibreLeTwo.{u}) : NonhyperellipticOfFreeAut.{u} q :=
  not_hyperelliptic_of_stable_of_fixesPlace q (degreeTwoFunctionOfPencil_of_riemannRoch q hU hP hR) (hyperellipticSubfieldStable_of_riemannRoch q hP hR) (hyperellipticOddPrimeAutFixesPlace_of_mobius q hM hB)

end O
end PadicSections
