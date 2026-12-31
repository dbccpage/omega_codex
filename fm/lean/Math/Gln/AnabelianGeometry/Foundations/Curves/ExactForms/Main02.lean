import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.FromCartierHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CartierHypothesis

namespace PadicSections
namespace G

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem j0Full (p : ℕ) (hk : IsAlgClosed k) (hp : CharP k p) (hpr : p.Prime)
    (hF : PadicSections.B.IsFunField k F) : ExactFormBihomogeneousLocus k F p :=
  j0_top p cartierKernelExactFiniteDim_holds hk hp hpr hF

end G
end PadicSections
