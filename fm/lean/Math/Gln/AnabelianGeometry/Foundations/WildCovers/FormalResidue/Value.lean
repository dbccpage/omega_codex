import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValueMul
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValueSubst
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValueDerivative

namespace PadicSections

theorem discPrimitiveValues_holds : PadicSections.Y.DiscPrimitiveValues := by
  intro O _ π ε w₁ eζ n e H h hε he _ hH S
  refine ⟨PadicSections.Y.derivative_subst_one_add_X_pow_identity ε n e H h hε he hH, ?_⟩
  intro _ hw hn hev
  exact PadicSections.Y.isAdicSeriesValue_mul hw e _ hev (PadicSections.Y.isAdicSeriesValue_subst_one_add_X_pow_sub_one hw n hn H)

end PadicSections
