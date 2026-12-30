import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def poleDiv (E : B.HDiv K F) : B.HDiv K F :=
  E.mapRange (fun n => max 0 (-n)) (by simp)

def PolesAre (f : F) (D : B.HDiv K F) : Prop :=
  ∃ E : B.HDiv K F, B.IsDivOf K F f E ∧ D = poleDiv E

variable (K F)

def U3a (g : ℤ) : Prop :=
  IsAlgClosed K → B.IsFunField K F → B.IsGenus K F g →
  ∀ (f : F) (D : B.HDiv K F), f ≠ 0 → PolesAre f D → 1 ≤ D.deg →
  ∀ m : ℕ, 2 * g - 1 + D.deg ≤ (m : ℤ) * D.deg →
    B.LSp ((m + 1 : ℤ) • D) = B.LSp ((m : ℤ) • D) ⊔ (B.LSp ((m : ℤ) • D)).map (LinearMap.mulLeft K f)

def U3b (g : ℤ) : Prop :=
  IsAlgClosed K → B.IsFunField K F → B.IsGenus K F g →
  ∀ (f : F) (D : B.HDiv K F), f ≠ 0 → PolesAre f D → 1 ≤ D.deg → D.deg ≤ g + 1 →
  ∀ (x : F) (E : B.HDiv K F) (N : ℕ), x ≠ 0 → PolesAre x E → E.deg ≤ N →
    ∃ P : Polynomial K, P ≠ 0 ∧ P.natDegree ≤ N ∧
      Polynomial.aeval f P * x ∈ B.LSp ((2 * N : ℤ) • D)

def U3c (g : ℤ) : Prop :=
  IsAlgClosed K → B.IsFunField K F → B.IsGenus K F g →
  ∃ (f : F) (D : B.HDiv K F), f ≠ 0 ∧ PolesAre f D ∧ 1 ≤ D.deg ∧ D.deg ≤ g + 1

def FunctionDegreeEqDegPoleDivisor (g : ℤ) : Prop :=
  IsAlgClosed K → B.IsFunField K F → B.IsGenus K F g →
  ∀ (f : F) (D : B.HDiv K F), f ≠ 0 → PolesAre f D → 1 ≤ D.deg →
    (Module.finrank (IntermediateField.adjoin K {f}) F : ℤ) = D.deg

def ElementDegreeSubadditivity (g : ℤ) : Prop :=
  IsAlgClosed K → B.IsFunField K F → B.IsGenus K F g →
    (∀ c : K, functionDegree₂ K F (algebraMap K F c) = 0) ∧
    (∀ a b : F, functionDegree₂ K F (a + b) ≤ functionDegree₂ K F a + functionDegree₂ K F b) ∧
    (∀ a b : F, functionDegree₂ K F (a * b) ≤ functionDegree₂ K F a + functionDegree₂ K F b) ∧
    (∀ a : F, functionDegree₂ K F a⁻¹ = functionDegree₂ K F a)

end UltralimitFunctionField
end G
end PadicSections
