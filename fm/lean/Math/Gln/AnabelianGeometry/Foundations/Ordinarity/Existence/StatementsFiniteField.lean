import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.BasePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace O
open PadicSections.B

def NonprincipalSpecialityIndexFbar : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k F → ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, D.deg = 0 → D ∉ Prin k F →
      (Module.finrank k (BoundedPoleForms k F (-D)) : ℤ) = g - 1

def DifferentialBasePointsFiniteFbar : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k F → ∀ D : HDiv k F, BoundedPoleForms k F D ≠ ⊥ →
      {V : HPlace k F | BoundedPoleForms k F (D - Finsupp.single V 1) = BoundedPoleForms k F D}.Finite

def RiemannRochGenusSubOneFbar : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k F → ∀ g : ℤ, IsGenus k F g → ∀ A : HDiv k F, A.deg = g - 1 →
      Module.finrank k (LSp A) = Module.finrank k (BoundedPoleForms k F (-A))

def DifferentialZerosFiniteFbar : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k F → ∀ ω : KaehlerDifferential k F, ω ≠ 0 →
      {V : HPlace k F | ∀ t : F, IsUnif V t →
        ∃ h : F, ω = h • dd (k := k) t ∧ V.1.valuation h < 1}.Finite

end O
end PadicSections
