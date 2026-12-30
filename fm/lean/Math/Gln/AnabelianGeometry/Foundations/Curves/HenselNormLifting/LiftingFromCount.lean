import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.DivisorCount
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.LiftingSeparatingCase

noncomputable section

namespace PadicSections
namespace G

theorem equalChar_lifting_of_choices_normPoly_jacobian (hRU : Api_RedUnit5G.{0}) (hCh : NormLiftingChoices) (hTh : NormPolynomialReduction)
    (hJac : HasseJacobianNonvanishing) : DivisibleDivisorFunctionLifting :=
  equalChar_hensel_lifting_of_separating_count hRU hCh hTh hJac (divisor_eq_nsmul_sum_places_over hRU)

end G
end PadicSections
