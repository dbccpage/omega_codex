import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.FromSteps
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.KernelCharTwo
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.FormNonzero
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.OrderConditionShift
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.RegularComponents
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.NewRegularForms
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Decomposition
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.RegularOfOrderBound
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.ComponentOrderBound

namespace PadicSections
namespace G

theorem bOrd_ofRegOut (hRo : OrderOfRegularComponent) : CartierInjectiveCriterionCharTwo :=
  bOrd_of bOrdKer_main bOrdNz_main form_ne_zero_of_divisor BOrdDecP_main BOrdNewP_main bOrdAvg_main
    bOrdRegIn_main hRo bOrdShift_main

theorem bOrd_main : CartierInjectiveCriterionCharTwo := bOrd_ofRegOut regular_component_order_bound

end G
end PadicSections
