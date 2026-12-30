import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.CurveData
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.FormsAndChart
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsotypicClasses

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def HasPrincipalReductionTorsion {q : ℕ} [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q) (m : ℕ) (x : PicardZero C.E C.FZ) : Prop :=
  ∃ D : DegreeZeroDivisors C.E C.FZ, V.DegreeZeroClass D = x ∧ ((q : ℤ) ^ m) • (D : HDiv C.E C.FZ) ∈ Prin C.E C.FZ ∧
    (∃ a : Fin C.l → ℤ,
      (∀ j : ZMod C.l, ‖C.io (∑ i, (a i : C.E) * C.ζl ^ ((i : ℕ) * j.val)) -
        (if j ∈ C.ResidueIndexSet then 1 else 0)‖ ≤ ‖(q : ℂ_[q])‖ ^ m) ∧
      ∑ i, a i • (HDiv.push C.ta)^[(i : ℕ)] (D : HDiv C.E C.FZ) - D ∈ Prin C.E C.FZ) ∧
    ∀ (D' : HDiv C.E C.FZ) (f : C.FZ), f ≠ 0 → IsDivOf C.E C.FZ f (((q : ℤ) ^ m) • D') →
      D' - D ∈ Prin C.E C.FZ → f ∈ C.G.A → f⁻¹ ∈ C.G.A →
      ∃ g ∈ C.G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io), a ≠ 0 ∧
        C.G.red f = algebraMap _ C.Fb a * C.G.red g ^ (q ^ m)

def WeilPairingIsotropic {q : ℕ} [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q) : Prop :=
  ∀ (m : ℕ) (e : PicardZero C.E C.FZ → PicardZero C.E C.FZ → C.E), V.IsWeilPairingOfLevel (q ^ m) e →
    ∀ x y, HasPrincipalReductionTorsion C m x → HasPrincipalReductionTorsion C m y → e x y = 1

def FormsClassesData.Perf {q : ℕ} [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q) (B : FormsClassesData C.io C.G C.h) : Prop :=
  ∀ (m : ℕ) (e : PicardZero C.E C.FZ → PicardZero C.E C.FZ → C.E), V.IsWeilPairingOfLevel (q ^ m) e →
    ∀ x, HasPrincipalReductionTorsion C m x →
      (∀ (e' : Fin C.h → ℤ_[q]) (D' : DegreeZeroDivisors C.E C.FZ),
        (D' : HDiv C.E C.FZ) - B.tl e' m ∈ Prin C.E C.FZ → e x (V.DegreeZeroClass D') = 1) → x = 0

def WeilPairingPrincipalReduction : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    PadicSections.Y.L0Good D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h,
    B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.FormsMatrixIntegralInvertible → B.MatrixEntriesInCyclotomicExtClosure → B.Cls → B.ClsRed → ClassesLieInEigenpart D B → B.Key →
    B.TorsionFunctionsFixed D.C → (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) →
    B.DeckActsOnClasses D.C.ta → WeilPairingIsotropic D.C ∧ B.Perf D.C

end K
end PadicSections
