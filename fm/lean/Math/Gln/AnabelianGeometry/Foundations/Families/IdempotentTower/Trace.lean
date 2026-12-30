import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.CyclicTrace

noncomputable section

namespace PadicSections
namespace G
namespace CornerMapTrace

open TruncatedWittModel IdempotentCornerMaps

theorem cornerTraceEqMatrixTrace_holds : PadicSections.G.IdempotentCornerMaps.CornerTraceEqMatrixTrace := by
  intro W _ p Sg Md hAx κ _ _ e g he rh b
  have : Module.Free (PowerQuotientRing W p κ) (Md.L κ) := (hAx.1 κ).1
  have : Module.Finite (PowerQuotientRing W p κ) (Md.L κ) := (hAx.1 κ).2.1
  have h1 := PadicSections.G.PsiCyclicTrace.trcyc_holds (PowerQuotientRing W p κ) (Md.L κ) e 1 g he
  have h2 : LinearMap.trace (PowerQuotientRing W p κ) (Md.L κ) (e * g * e)
      = LinearMap.trace (PowerQuotientRing W p κ) (Md.L κ) (1 * e * g) := by
    rw [LinearMap.trace_mul_comm (PowerQuotientRing W p κ) (e * g) e, ← mul_assoc, he, one_mul]
  rw [h2, h1, LinearMap.trace_eq_matrix_trace (PowerQuotientRing W p κ) b]
  rfl

end CornerMapTrace
end G
end PadicSections
