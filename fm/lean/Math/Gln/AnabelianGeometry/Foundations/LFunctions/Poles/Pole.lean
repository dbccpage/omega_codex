import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.TraceFormulaStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def LratX : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    3 ≤ f.card → IsHecke f ch → GalOf pi f ch et →
    ∃ A : Multiset (PadicAlgCl l), (∀ a ∈ A, ‖a‖ = 1) ∧
      ∀ m : ℕ, 1 ≤ m → tS pi f (y0 j W s) ch m = -ps A m

def Pole : Prop := LratX → TwistedTraceFormula₂

theorem poles_lemma1 (hX : LratX) (hP : Pole) : TwistedTraceFormula₂ := hP hX

end FunctionFieldLFunctionRoots
end G
end PadicSections
