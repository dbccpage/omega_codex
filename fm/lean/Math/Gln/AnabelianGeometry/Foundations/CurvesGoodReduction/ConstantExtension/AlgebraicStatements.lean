import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.Statements

noncomputable section

namespace PadicSections
namespace V

open B

def IsAlgebraicAlong {K K' : Type} [Field K] [Field K'] (ι : K →+* K') : Prop :=
  ∀ x : K', ∃ q : Polynomial K, q ≠ 0 ∧ q.eval₂ ι x = 0

def ExistsAlgebraicConstantExtension : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∃ (K' F' : Type) (_ : Field K') (_ : IsAlgClosed K') (_ : Field F') (_ : Algebra K' F')
      (ι : K →+* K') (j : F →+* F'), IsAlgebraicAlong ι ∧ IsConstExtAlong K F K' F' ι j ∧
      IsFunField K' F' ∧
      ∀ a : K', (∀ s : ConstantPreservingAut₃ K' F', (∀ x : F, s.σ (j x) = j x) →
        s.σ (algebraMap K' F' a) = algebraMap K' F' a) → a ∈ Set.range ι

def ConormAlgebraicConstantExtension : Prop :=
  ∀ (K F K' F' : Type) [Field K] [CharZero K] [Field F] [Field K'] [Field F'] [Algebra K F]
    [Algebra K' F'] (ι : K →+* K') (j : F →+* F'), IsAlgebraicAlong ι → IsFunField K F →
    IsFunField K' F' → IsConstExtAlong K F K' F' ι j →
    ∃ (π : HPlace K F → HPlace K' F') (φ : HDiv K F →+ HDiv K' F'),
      (∀ (g : F) (E : HDiv K F), g ≠ 0 → IsDivOf K F g E → IsDivOf K' F' (j g) (φ E)) ∧
      (∀ P : HPlace K F, P.deg = 1 →
        PlaceLiesOverAlong j P (π P) ∧ φ (Finsupp.single P 1) = Finsupp.single (π P) 1) ∧
      ∀ (E : HDiv K F) (Q : HPlace K' F'), φ E Q ≠ 0 → ∃ P ∈ E.support, PlaceLiesOverAlong j P Q

def PlacesOverAlgebraicConstantExtension : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsAlgebraicAlong ι → IsFunField K FK →
    IsFunField E' FE' → IsConstExtAlong K FK E' FE' ι j → ∀ P : HPlace K FK,
    ∃ (s : Finset (HPlace E' FE')) (e : HPlace E' FE' → ℕ),
      (∀ Q, Q ∈ s ↔ PlaceLiesOverAlong j P Q) ∧ (∀ Q ∈ s, 0 < Q.deg) ∧
      (∀ Q ∈ s, ∀ t tQ : _, IsUnif P t → IsUnif Q tQ →
        Q.1.valuation (j t) = Q.1.valuation tQ ^ e Q) ∧
      ∑ Q ∈ s, e Q * Q.deg = P.deg

end V
end PadicSections
