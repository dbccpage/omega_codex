import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.WeilPairing

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def PrincipalReductionTorsionIsometryStable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (D : PadicSections.Y.L0Data K F) (B : FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  (∀ (m : ℕ) (γ : D.C.Γ), D.C.IsIsom γ → ∀ X X' : DegreeZeroDivisors D.C.E D.C.FZ,
    (X' : HDiv D.C.E D.C.FZ) = HDiv.push (D.C.act γ) X →
    HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass X) → HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass X')) ∧
  ∀ (m : ℕ) (γ : D.C.Γ), D.C.IsIsom γ →
    (∀ c : D.C.E, ‖D.C.io c‖ ≤ 1 → ‖D.C.io (D.C.sE γ c) - D.C.io c‖ < 1) →
    ∀ (e : Fin D.C.h → ℤ_[D.q]) (X : DegreeZeroDivisors D.C.E D.C.FZ),
      (X : HDiv D.C.E D.C.FZ) - (HDiv.push (D.C.act γ) (B.tl e m) - B.tl e m) ∈ Prin D.C.E D.C.FZ →
      HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass X)

def FormsPrincipalReductionTorsionStable : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    PadicSections.Y.L0Good D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h,
    B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.FormsMatrixIntegralInvertible → B.MatrixEntriesInCyclotomicExtClosure → B.Cls → B.ClsRed → ClassesLieInEigenpart D B →
    B.Key → B.TorsionFunctionsFixed D.C → (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) →
    B.DeckActsOnClasses D.C.ta → PrincipalReductionTorsionIsometryStable D B

end K
end PadicSections
