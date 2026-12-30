import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CartierHypothesisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PolynomialConditions

namespace PadicSections
namespace G

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem j0_top (p : ℕ) (hIn : CartierKernelExactFiniteDim) (hk : IsAlgClosed k) (hp : CharP k p) (hpr : p.Prime)
    (hF : PadicSections.B.IsFunField k F) : ExactFormBihomogeneousLocus k F p :=
  j0_main p (hIn p k F hk hp hpr hF) (cartierReduction_holds p) (cartierKernelPolynomialCondition_holds p)

end G
end PadicSections
