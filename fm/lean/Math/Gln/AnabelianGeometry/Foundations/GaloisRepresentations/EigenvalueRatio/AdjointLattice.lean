import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def TensorDualLatticeExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (Dd : Type) [Field Dd]
    (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) →
    ∃ R : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 4) E,
      (∀ i j, Continuous fun g => (R g : Matrix (Fin 4) (Fin 4) E) i j) ∧
      (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin 4) (Fin 4) E) i j)) ∧
      (∀ g, W g = 1 → R g = 1) ∧
      ∀ g (a b : AlgebraicClosure E),
        (Matrix.charpoly (W g : Matrix (Fin 2) (Fin 2) E)).map (algebraMap E (AlgebraicClosure E)) =
          (X - C a) * (X - C b) →
        (Matrix.charpoly (R g : Matrix (Fin 4) (Fin 4) E)).map (algebraMap E (AlgebraicClosure E)) =
          (X - C 1) ^ 2 * (X - C (a / b)) * (X - C (b / a))

end EigenvalueRatioUnit
end G
end PadicSections
