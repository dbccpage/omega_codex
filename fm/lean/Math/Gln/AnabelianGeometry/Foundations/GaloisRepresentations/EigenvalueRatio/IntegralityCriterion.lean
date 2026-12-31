import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def AuxiliaryStatementThirteen : Prop :=
  ∀ (E : Type) [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (A : Matrix.GeneralLinearGroup (Fin 2) E)
    (a b : AlgebraicClosure E),
    (Matrix.charpoly (A : Matrix (Fin 2) (Fin 2) E)).map (algebraMap E (AlgebraicClosure E)) =
      (X - C a) * (X - C b) →
    ((∃ y ∈ PP, ι y = algebraMap E (AlgebraicClosure E)
        ((Matrix.trace (A : Matrix (Fin 2) (Fin 2) E)) ^ 2 / Matrix.det (A : Matrix (Fin 2) (Fin 2) E))) ↔
      ∃ y ∈ PP, y⁻¹ ∈ PP ∧ ι y = a / b)

end EigenvalueRatioUnit
end G
end PadicSections
