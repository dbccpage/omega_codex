import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceSeparation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem reduction_place_eq_of_liesOver {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huL : ∀ V : B.HPlace k L, ∃ t : L, B.IsUnif V t)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (P : B.HPlace κ F) (Q : B.HPlace k L) (hPQ : P.1.comap (algebraMap L F) = Q.1) : rp P = Q := by
  obtain ⟨-, -, -, -, h5, -, -⟩ := hRd
  apply PadicSections.H.YFixQuotA3.eq_of_le huL hdL
  intro f hf
  rw [← hPQ]
  exact (h5 P f hf).1

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
