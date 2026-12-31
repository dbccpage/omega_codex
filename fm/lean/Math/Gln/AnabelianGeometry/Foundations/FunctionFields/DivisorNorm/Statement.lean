import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

namespace PadicSections
namespace H

open PadicSections.B

def DivisorNormCharZero : Prop :=
  ∀ (K F' F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
    [Algebra F' F] [IsScalarTower K F' F], IsFunField K F' → IsFunField K F →
    FiniteDimensional F' F →
    ∃ Nm : HDiv K F →+ HDiv K F',
      (∀ (Q : HPlace K F) (P : HPlace K F'), (∀ a : F', a ∈ P.1 ↔ algebraMap F' F a ∈ Q.1) →
        Nm (Finsupp.single Q 1) = Finsupp.single P 1) ∧
      (∀ D ∈ Prin K F, Nm D ∈ Prin K F') ∧
      (∀ D' ∈ DegreeZeroDivisors K F', ∃ D ∈ DegreeZeroDivisors K F, Nm D = D') ∧
      ∀ (s : ConstantPreservingAut₃ K F) (s' : ConstantPreservingAut₃ K F'), (∀ a : F', s.σ (algebraMap F' F a) = algebraMap F' F (s'.σ a)) →
        ∀ D, Nm (HDiv.push s D) = HDiv.push s' (Nm D)

end H
end PadicSections
