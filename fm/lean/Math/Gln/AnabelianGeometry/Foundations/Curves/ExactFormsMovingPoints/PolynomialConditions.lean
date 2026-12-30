import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.ConditionsFromJets
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Jets

namespace PadicSections
namespace G

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem movingJetMinorCondition_holds (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] : MovingJetMinorCondition k F p K₁ :=
  movingJetMinorCondition_of_hasseDerivativeJets p K₁ (exists_hasseDerivative_jets p)

end G
end PadicSections
