import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsAdmissibleDifferentialChoice {K : Type} (k : Type) {Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (X : C.Dv)
    (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F) : Prop :=
  IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D ∧ IsDerivationLiftToFunctions C (C'.ptF (k0 K k Ω) P) D δ ∧ δ Δ.t₀ = 0 ∧
    IsLocalEquationFamilyOver C (C'.ptF (k0 K k Ω) P) X γ

def SrAx : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
  ∃ (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F),
    IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ ∧ ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P (A h) = Δ.av δ 0 X γ h

def SrAb : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
  ∀ (D D' : Ω → Ω) (δ δ' : C.F → C.F) (γ γ' : C.CurvePlace₂ → C.F),
    IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ → IsAdmissibleDifferentialChoice k Δ Δ' P X D' δ' γ' →
    ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → Δ.av δ 0 X γ h = Δ.av δ' 0 X γ' h

end PadicSections.G.Mv
