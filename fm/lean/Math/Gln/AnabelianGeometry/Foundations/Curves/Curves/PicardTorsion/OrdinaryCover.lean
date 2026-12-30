import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.QuotientStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace K

theorem ClTorDivP_main : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite := picDivisible_of_divisible_finiteFieldClosure picZero_divisible_finiteField_closure

theorem ClOrdOne_main (q : ℕ) : PadicSections.O.OrdinaryCoverSingleForm.{0} q :=
  ClOrdOne_of picZero_divisible_finiteField_closure q PadicSections.V.riemannRochCanonicalFiniteClosure_holds PadicSections.V.holomorphicForms_dim_finiteClosure

theorem ClOrdOneB (q : ℕ) (_hR : PadicSections.V.RiemannRochCanonicalFiniteClosure) (_hH : PadicSections.V.HolomorphicFormsDimFiniteClosure₂) : PadicSections.O.OrdinaryCoverSingleForm.{0} q :=
  ClOrdOne_main q

end K
end PadicSections
