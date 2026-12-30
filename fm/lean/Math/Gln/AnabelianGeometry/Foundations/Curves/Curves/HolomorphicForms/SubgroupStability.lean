import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsometryStability
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsotypicClasses

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def PrincipalReductionTorsionAddSubClosed {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (D : PadicSections.Y.L0Data K F) (B : FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  (∀ (m : ℕ) (X Y : DegreeZeroDivisors D.C.E D.C.FZ), HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass X) →
    HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass Y) →
    HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass (X + Y)) ∧ HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass (X - Y))) ∧
  ∀ (m : ℕ) (γ : D.C.Γ), D.C.IsIsom γ → ∀ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q],
    ActsOnClassesModPrincipalReduction B (D.C.act γ) A →
    ∀ (e : Fin D.C.h → ℤ_[D.q]) (X : DegreeZeroDivisors D.C.E D.C.FZ),
      (X : HDiv D.C.E D.C.FZ) - (HDiv.push (D.C.act γ) (B.tl e m) - B.tl (A.mulVec e) m) ∈
        Prin D.C.E D.C.FZ →
      HasPrincipalReductionTorsion D.C m (V.DegreeZeroClass X)

def FormsPrincipalReductionTorsionAddSub : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    PadicSections.Y.L0Good D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h,
    B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.FormsMatrixIntegralInvertible → B.MatrixEntriesInCyclotomicExtClosure → B.Cls → B.ClsRed → ClassesLieInEigenpart D B →
    B.Key → B.TorsionFunctionsFixed D.C → (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) →
    B.DeckActsOnClasses D.C.ta → PrincipalReductionTorsionAddSubClosed D B

end K
end PadicSections
