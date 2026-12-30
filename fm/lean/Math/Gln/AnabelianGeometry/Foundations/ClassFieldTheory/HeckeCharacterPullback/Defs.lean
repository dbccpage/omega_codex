import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def DivisorOfNormFormula : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 → Algebra.IsSeparable K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    ∃ (bel : B.HPlace ka1 K1 → B.HPlace ka K) (r : B.HPlace ka1 K1 → ℕ),
      (∀ w, PlaceLiesOver₄ w (bel w)) ∧
      (∀ w, Nat.card ka1 ^ w.deg = Nat.card ka ^ ((bel w).deg * r w)) ∧
      ∀ b : K1, b ≠ 0 → ∀ D1 : B.HDiv ka1 K1, B.IsDivOf ka1 K1 b D1 →
        B.IsDivOf ka K (Algebra.norm K b)
          (D1.sum fun w n => Finsupp.single (bel w) (n * (r w : ℤ)))

def NormCongruentOneAtPlace : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 → Algebra.IsSeparable K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ (b : K1) (v : B.HPlace ka K),
    (∀ w : B.HPlace ka1 K1, PlaceLiesOver₄ w v → w.1.valuation (b - 1) < 1) →
      v.1.valuation (Algebra.norm K b - 1) < 1

def PlacesResidueApproximation : Prop :=
  ∀ (ka F : Type) [Field ka] [Finite ka] [Field F] [Algebra ka F], B.IsFunField ka F →
  ∀ (S : Finset (B.HPlace ka F)) (c : B.HPlace ka F → F),
    ∃ b : F, ∀ w ∈ S, w.1.valuation (b - c w) < 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
