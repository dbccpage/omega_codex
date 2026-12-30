import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace K

open B

def ResidueZeroOfRegular : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  FunctionFieldBasicFacts k F → ∀ (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k), PadicSections.V.IsResidueMapAt V r →
    ∀ (η : KaehlerDifferential k F) (K : HDiv k F), (∀ E : HDiv k F, O.FormIn E η ↔ -K ≤ E) →
      ∀ f : F, (∀ t : F, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(K V))) →
        r (f • η) = 0

def UniformizerDifferentialUnit : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  FunctionFieldBasicFacts k F → Module.finrank F (KaehlerDifferential k F) = 1 →
  ∀ (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k) (t : F) (φ : F →ₐ[k] LaurentSeries k),
    PadicSections.V.IsLaurentExpansionAt V t φ →
    (∀ f h : F, r (f • KaehlerDifferential.D k F h) = PadicSections.V.LaurentResidueMulDeriv (φ f) (φ h)) →
    ∀ t' : F, IsUnif V t' → ∃ w : F,
      KaehlerDifferential.D k F t' = w • KaehlerDifferential.D k F t ∧ V.1.valuation w = 1

def ExistsResidueOne : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  FunctionFieldBasicFacts k F → Module.finrank F (KaehlerDifferential k F) = 1 →
  ∀ (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k), PadicSections.V.IsResidueMapAt V r →
    ∀ (η : KaehlerDifferential k F) (K : HDiv k F), (∀ E : HDiv k F, O.FormIn E η ↔ -K ≤ E) →
      ∃ f : F, (∀ t : F, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(K V) - 1)) ∧
        r (f • η) = 1

def ResidueSumWeilDifferential : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  FunctionFieldBasicFacts k F → Module.finrank F (KaehlerDifferential k F) = 1 →
  ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, PadicSections.V.IsResidueMapAt V (r V)) →
    (∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0) →
    ∀ (η : KaehlerDifferential k F) (K : HDiv k F), (∀ E : HDiv k F, O.FormIn E η ↔ -K ≤ E) →
      ∃ ρ : Module.Dual k (RepartitionSpace k F), ρ ≠ 0 ∧ ∀ D : HDiv k F, ρ ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K

end K
end PadicSections
