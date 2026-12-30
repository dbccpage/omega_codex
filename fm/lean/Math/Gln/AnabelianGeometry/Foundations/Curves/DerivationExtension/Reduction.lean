import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations

noncomputable section

open Classical

namespace PadicSections.G.DerivationDescentParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def DrK : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → (∀ f ∈ C.F₀, δ f = 0) → X ∈ RationallySpannedDivisors C L →
    X ∈ B.DegreeZeroDivisors Ω C.F → IsLocalEquationFamilyOver C L X γ → (∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.av δ 0 X γ h = 0) →
    ∀ f ∈ C.RiemannRochProductSpace X, f ∈ C.FunctionSubfieldOver L → δ f ∈ C.RiemannRochProductSpace X

def DrE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → (∀ f ∈ C.F₀, δ f = 0) → X ∈ RationallySpannedDivisors C L →
    X ∈ B.DegreeZeroDivisors Ω C.F → (∀ f ∈ C.RiemannRochProductSpace X, f ∈ C.FunctionSubfieldOver L → δ f ∈ C.RiemannRochProductSpace X) →
    ∀ a ∈ C.fl X, D a = 0

theorem dr_of_drK_drE (hK : DrK) (hE : DrE) : LocalEquationAuxiliaryB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ X γ hD hL h0 hX hX0 hγ hav
  exact hE p K k Ω hp hU C hC L D δ X hD hL h0 hX hX0
    (hK p K k Ω hp hU C hC Δ L D δ X γ hD hL h0 hX hX0 hγ hav)

end PadicSections.G.DerivationDescentParts
