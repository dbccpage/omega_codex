import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RegularLiftIdentity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (D : Ω → Ω) (δ : C.F → C.F) (x : C.F)
    (δ' : C'.F → C'.F) (x' : C'.F),
    IsPointFieldDegreeZeroDivisor k C P X → X ∈ RationallySpannedDivisors C (C'.ptF ⊥ P) → DerOn (⊥ : IntermediateField K Ω).toSubfield D →
    IsDerivationLiftToFunctions C ⊥ D δ → x ∈ C.FunctionSubfieldOver ⊥ → Δ.IsPolarPartOfDerivation ⊥ δ (Finsupp.single C.inf x) →
    IsDerivationLiftToFunctions C' ⊥ D δ' → x' ∈ C'.FunctionSubfieldOver ⊥ → Δ'.IsPolarPartOfDerivation ⊥ δ' (Finsupp.single C'.inf x') →
    IsForwardDifferentialMap k Δ Δ' P X A →
    ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver ⊥ → ∀ ζ : C'.CurvePlace₂ →₀ C'.F,
      PhR k p Δ Δ' P X (Finsupp.single C.inf (x * (h : C.F))) ζ →
      ∃ f : C'.F, IsCongruentModAdeles C' 0 (ζ + Finsupp.single C'.inf (x' * ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F))) f

end PadicSections.G.Mv
