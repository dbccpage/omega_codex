import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.PolynomialConditions

namespace PadicSections
namespace G

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem jFull (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] (hk : IsAlgClosed k) (hp : CharP k p)
    (hpr : p.Prime) (hF : PadicSections.B.IsFunField k F) : MovingExactFormLocus k F p K₁ :=
  j_main p K₁ hF (cartierKernelExactFiniteDim_holds p k F hk hp hpr hF) (cartierReduction_holds p) (movingJetMinorCondition_holds p K₁)

end G
end PadicSections
