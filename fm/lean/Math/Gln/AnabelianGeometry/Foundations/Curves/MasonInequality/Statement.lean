import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B

def IsSUnitAtPlaces {k F : Type} [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F)) (z : F) : Prop :=
  z ≠ 0 ∧ ∀ V : HPlace k F, V ∉ S → V.1.valuation z = 1

def IsPthPower {F : Type} [Field F] (p : ℕ) (z : F) : Prop := ∃ w : F, w ^ p = z

def CuspCrossRatio {F : Type} [Field F] (ai am am' : F) : F := (am - ai) / (am' - ai)

def MasonInequality : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → IsFunField k F → ∀ g : ℤ, IsGenus k F g →
    ∀ (S : Finset (HPlace k F)) (z : F), IsSUnitAtPlaces S z → IsSUnitAtPlaces S (1 - z) → ¬ IsPthPower p z →
      (UltralimitFunctionField.functionDegree₂ k F z : ℤ) ≤ 2 * g - 2 + S.card

def MasonTupleFiniteness : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → IsFunField k F → ∀ (S : Finset (HPlace k F)) (n : ℕ),
    {a : Fin n → Option F | HR.PtNorm a ∧
      (∀ (i m m' : Fin n) (ai am am' : F), i ≠ m → i ≠ m' → m ≠ m' →
        a i = some ai → a m = some am → a m' = some am' → IsSUnitAtPlaces S (CuspCrossRatio ai am am')) ∧
      ((∃ (i : Fin n) (zi : F), a i = some zi ∧ ¬ IsPthPower p zi) ∨
        ∃ (i j : Fin n) (zi zj : F), a i = some zi ∧ a j = some zj ∧ ¬ IsPthPower p (zi / zj))}.Finite

end GenusZeroPrimeToP
end G
end PadicSections
