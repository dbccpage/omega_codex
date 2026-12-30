import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersDVR

open VirtualEigenvalueFunctions₂

def Stmt : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), 1 ≤ N →
    IsDomain (PadicCyclotomicIntegers l N) ∧ IsDiscreteValuationRing (PadicCyclotomicIntegers l N) ∧
    ∃ _ : Algebra ℤ_[l] (PadicCyclotomicIntegers l N),
      (∀ a : ℤ_[l], ((algebraMap ℤ_[l] (PadicCyclotomicIntegers l N) a : PadicCyclotomicIntegers l N) : PadicAlgCl l) =
        (algebraMap ℚ_[l] (PadicAlgCl l)) (a : ℚ_[l])) ∧ Module.Finite ℤ_[l] (PadicCyclotomicIntegers l N)

end CyclotomicIntegersDVR
end G
end PadicSections
