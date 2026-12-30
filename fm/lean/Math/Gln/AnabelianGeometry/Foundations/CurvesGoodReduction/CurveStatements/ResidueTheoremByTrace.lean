import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremFiniteField

namespace PadicSections
namespace V

open B

noncomputable def TraceToAdjoin {k F : Type} [Field k] [Field F] [Algebra k F] (x h : F) : F :=
  ((Algebra.trace (IntermediateField.adjoin k {x}) F h : IntermediateField.adjoin k {x}) : F)

def LaurentExpansionExists : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (V : HPlace k F) (t : F), IsUnif V t → ∃ φ : F →ₐ[k] LaurentSeries k, IsLaurentExpansionAt V t φ

def ExpansionOfDerivative : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (V : HPlace k F) (t : F) (φ : F →ₐ[k] LaurentSeries k), IsLaurentExpansionAt V t φ →
    ∀ h : F, ∃ u : F, O.dd (k := k) h = u • O.dd (k := k) t ∧
      ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1)

def SeparatingFunctionVanishingExists : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (S : Finset (HPlace k F)) (m : ℕ), ∃ x : F, O.dd (k := k) x ≠ 0 ∧
    ∀ P ∈ S, ∀ t : F, IsUnif P t → P.1.valuation x ≤ P.1.valuation t ^ m

def TraceRegularAtZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ x h : F, O.dd (k := k) x ≠ 0 →
    (∀ (V : HPlace k F) (t : F), IsUnif V t → V.1.valuation x < 1 →
      ∃ u : F, h • O.dd (k := k) x = u • O.dd (k := k) t ∧ V.1.valuation u ≤ 1) →
    ∃ p q : Polynomial k, q.eval 0 ≠ 0 ∧ Polynomial.aeval x q * TraceToAdjoin (k := k) x h = Polynomial.aeval x p

def ResidueSumEqTraceValue : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ x h : F, O.dd (k := k) x ≠ 0 →
    (∀ (V : HPlace k F) (t : F), IsUnif V t → V.1.valuation x < 1 →
      ∃ u : F, (x * h) • O.dd (k := k) x = u • O.dd (k := k) t ∧ V.1.valuation u ≤ 1) →
    ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
    ∀ p q : Polynomial k, q.eval 0 ≠ 0 →
      Polynomial.aeval x q * (x * TraceToAdjoin (k := k) x h) = Polynomial.aeval x p →
      {V : HPlace k F | V.1.valuation x < 1}.Finite ∧
        ∑ᶠ (V : HPlace k F) (_ : V.1.valuation x < 1), r V (h • O.dd (k := k) x) = p.eval 0 / q.eval 0

def LaurentExpansionOfBaseFacts : Prop := CurveBasicProperties.{0} → LaurentExpansionExists ∧ ExpansionOfDerivative

def ResidueMapOfLaurentExpansion : Prop := LaurentExpansionExists → ExpansionOfDerivative → ResidueMapExists₂

def LineCoordinateOfRiemannRoch : Prop := CurveBasicProperties.{0} → RiemannRochAlgClosed.{0} → SeparatingFunctionVanishingExists

def LocalTraceOfLaurentExpansion : Prop := CurveBasicProperties.{0} → LaurentExpansionExists → ExpansionOfDerivative → TraceRegularAtZero

def TraceResidueOfLaurentExpansion : Prop := CurveBasicProperties.{0} → LaurentExpansionExists → ExpansionOfDerivative → ResidueSumEqTraceValue

def ResidueSumOfTraceToLine : Prop :=
  CurveBasicProperties.{0} → LaurentExpansionExists → ExpansionOfDerivative → SeparatingFunctionVanishingExists → TraceRegularAtZero → ResidueSumEqTraceValue → ResidueSumZeroFiniteClosure

theorem residueMapExists_and_residueSum (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (sE : LaurentExpansionOfBaseFacts) (sR : ResidueMapOfLaurentExpansion)
    (sX : LineCoordinateOfRiemannRoch) (sL : LocalTraceOfLaurentExpansion) (sT : TraceResidueOfLaurentExpansion) (sS : ResidueSumOfTraceToLine) :
    ResidueMapExists₂ ∧ ResidueSumZeroFiniteClosure := by
  obtain ⟨hE, hD⟩ := sE hB
  exact ⟨sR hE hD, sS hB hE hD (sX hB hRR) (sL hB hE hD) (sT hB hE hD)⟩

end V
end PadicSections
