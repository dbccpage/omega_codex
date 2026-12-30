import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PassageToCompletion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.ConormStatements

noncomputable section

namespace PadicSections
namespace V

open B

def ExistsAlgClosedConstantExtension : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsFunField K F →
    ∃ (K' F' : Type) (_ : Field K') (_ : IsAlgClosed K') (_ : Field F') (_ : Algebra K' F')
      (ι : K →+* K') (j : F →+* F'), IsConstExtAlong K F K' F' ι j ∧ IsFunField K' F' ∧
      ∀ a : K', (∀ s : ConstantPreservingAut₃ K' F', (∀ x : F, s.σ (j x) = j x) →
        s.σ (algebraMap K' F' a) = algebraMap K' F' a) → a ∈ Set.range ι

def ConormConstantExtension : Prop :=
  ∀ (K F K' F' : Type) [Field K] [CharZero K] [Field F] [Field K'] [Field F'] [Algebra K F]
    [Algebra K' F'] (ι : K →+* K') (j : F →+* F'), IsFunField K F → IsFunField K' F' →
    IsConstExtAlong K F K' F' ι j →
    ∃ (π : HPlace K F → HPlace K' F') (φ : HDiv K F →+ HDiv K' F'),
      (∀ (g : F) (E : HDiv K F), g ≠ 0 → IsDivOf K F g E → IsDivOf K' F' (j g) (φ E)) ∧
      (∀ P : HPlace K F, P.deg = 1 →
        PlaceLiesOverAlong j P (π P) ∧ φ (Finsupp.single P 1) = Finsupp.single (π P) 1) ∧
      ∀ (E : HDiv K F) (Q : HPlace K' F'), φ E Q ≠ 0 → ∃ P ∈ E.support, PlaceLiesOverAlong j P Q

end V
end PadicSections
