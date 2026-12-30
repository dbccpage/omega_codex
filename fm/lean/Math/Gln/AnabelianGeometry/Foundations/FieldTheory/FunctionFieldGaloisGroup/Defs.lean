import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

variable (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]

abbrev GaloisClosureAutGroup := A ≃ₐ[E] A

def IsFrobeniusPeriodicConstant (a : A) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a

def GeometricAutSubgroup : Subgroup (GaloisClosureAutGroup E A) where
  carrier := {g | ∀ a : A, IsFrobeniusPeriodicConstant p A a → g a = a}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh a ha
    show g (h a) = a
    rw [hh a ha, hg a ha]
  inv_mem' := by
    intro g hg a ha
    show g.symm a = a
    conv_lhs => rw [← hg a ha]
    exact g.symm_apply_apply a

def ClosurePlace : Type := {W : ValuationSubring A // W ≠ ⊤}

variable {E A}

def ValuationSubringImage (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) : ValuationSubring A :=
  W.comap (g.symm : A →+* A)

def FixesValuationSubring (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) : Prop := ValuationSubringImage g W = W

def IsInertiaElement (g : GaloisClosureAutGroup E A) (W : ValuationSubring A) : Prop :=
  FixesValuationSubring g W ∧ ∀ a : A, a ∈ W → W.valuation (g a - a) < 1

def IsProPrimeElement (r : ℕ) (g : GaloisClosureAutGroup E A) : Prop := ∀ a : A, ∃ n : ℕ, (g ^ (r ^ n)) a = a

def IsConjugateAdicPower (r : ℕ) [Fact r.Prime] (x y : GaloisClosureAutGroup E A) (a : ℤ_[r]) : Prop :=
  ∀ (N : ℕ) (b : A), (x ^ (r ^ N)) b = b → (x ^ (r ^ N)) (y.symm b) = y.symm b →
    (y * x * y⁻¹) b = (x ^ (PadicInt.appr a N)) b

end G
end PadicSections
