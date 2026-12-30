import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafRepresentation

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def GoodCharactersGiveRepresentation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k') (v : Valuation (EllAdicAlgClosure l) NNReal), v (p : EllAdicAlgClosure l) < 1 →
  ∀ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l), IsGoodCharacterFamily l v ch₀ ch₁ chₜ →
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (rh : (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')) → Matrix.GeneralLinearGroup (Fin 2) E),
    IsTripodSheafRepresentation l e ch₀ ch₁ chₜ j rh

end FiniteSupportSections
end G
end PadicSections
