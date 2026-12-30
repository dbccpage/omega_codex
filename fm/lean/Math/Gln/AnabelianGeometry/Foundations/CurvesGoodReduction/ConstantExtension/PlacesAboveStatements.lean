import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.AlgebraicStatements

noncomputable section

namespace PadicSections
namespace V

open B

def ZeroDivisorDegreeEqFinrank : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∀ x : F, Transcendental K x →
    ∃ (s : Finset (HPlace K F)) (o : HPlace K F → ℕ), (∀ P, P ∈ s ↔ P.1.valuation x < 1) ∧
      (∀ P ∈ s, 0 < P.deg ∧ ∀ t : F, IsUnif P t → P.1.valuation x = P.1.valuation t ^ o P) ∧
      ∑ P ∈ s, o P * P.deg = Module.finrank (IntermediateField.adjoin K {x}) F

def ValuationIsPowerOfUniformizer : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ (P : HPlace K F) (t g : F), IsUnif P t → g ≠ 0 → ∃ m : ℤ, P.1.valuation g = P.1.valuation t ^ m

def ConstantExtensionKeepsDegree : Prop :=
  ∀ (K F K' F' : Type) [Field K] [CharZero K] [Field F] [Field K'] [Field F'] [Algebra K F]
    [Algebra K' F'] (ι : K →+* K') (j : F →+* F'), IsAlgebraicAlong ι → IsFunField K F →
    IsFunField K' F' → IsConstExtAlong K F K' F' ι j → ∀ x : F, Transcendental K x →
    Transcendental K' (j x) ∧ Module.finrank (IntermediateField.adjoin K' {j x}) F' =
      Module.finrank (IntermediateField.adjoin K {x}) F

def PlacesOverCountGeDegree : Prop :=
  ∀ (K F K' F' : Type) [Field K] [CharZero K] [Field F] [Field K'] [IsAlgClosed K'] [Field F']
    [Algebra K F] [Algebra K' F'] (ι : K →+* K') (j : F →+* F'), IsAlgebraicAlong ι →
    IsFunField K F → IsFunField K' F' → IsConstExtAlong K F K' F' ι j → ∀ P : HPlace K F,
    ∃ s : Finset (HPlace K' F'), (∀ Q ∈ s, PlaceLiesOverAlong j P Q) ∧ P.deg ≤ s.card

def PlacesOverAlgClosedConstantExtension : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [IsAlgClosed E']
    [Field FE'] [Algebra K FK] [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'),
    IsAlgebraicAlong ι → IsFunField K FK → IsFunField E' FE' → IsConstExtAlong K FK E' FE' ι j →
    ∀ P : HPlace K FK,
    ∃ (s : Finset (HPlace E' FE')) (e : HPlace E' FE' → ℕ),
      (∀ Q, Q ∈ s ↔ PlaceLiesOverAlong j P Q) ∧ (∀ Q ∈ s, 0 < Q.deg) ∧
      (∀ Q ∈ s, ∀ t tQ : _, IsUnif P t → IsUnif Q tQ →
        Q.1.valuation (j t) = Q.1.valuation tQ ^ e Q) ∧
      ∑ Q ∈ s, e Q * Q.deg = P.deg

end V
end PadicSections
