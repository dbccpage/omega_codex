import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace Y

open B

def RiemannRochSerreDualityForForms (k F : Type u) [Field k] [Field F] [Algebra k F] (g : ℤ) : Prop :=
  ∀ E : HDiv k F, FiniteDimensional k (PadicSections.O.BoundedPoleForms k F E) ∧
    (Module.finrank k (PadicSections.O.BoundedPoleForms k F E) : ℤ) =
      E.deg + g - 1 + (Module.finrank k (LSp (-E)) : ℤ)

def IsNonHyperelliptic (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ P Q : HPlace k F,
    Module.finrank k (LSp (Finsupp.single P (1 : ℤ) + Finsupp.single Q 1)) ≤ 1

def BasePointFormExists : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ),
    IsFunField k F → IsGenus k F g → 2 ≤ g → RiemannRochSerreDualityForForms k F g → IsNonHyperelliptic k F →
    ∀ D ∈ DegreeZeroDivisors k F, D ∉ Prin k F → ∀ z : HPlace k F, D z = 0 →
      ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ ∃ ω ∈ PadicSections.O.BoundedPoleForms k F (j • D),
        ω ∉ PadicSections.O.BoundedPoleForms k F (j • D - Finsupp.single z 1)

end Y
end PadicSections
