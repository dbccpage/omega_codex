import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

def SourceAutEquivariance : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    ∀ γ ∈ RationalAutomorphisms k C, ∀ (A₂ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B₂ : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      IsForwardDifferentialMap k Δ Δ' P (PadicSections.B.HDiv.push (ka γ) X) A₂ → IsBackwardDifferentialMap k p Δ Δ' P (PadicSections.B.HDiv.push (ka γ) X) B₂ →
      (∀ h h₂ : Δ.FormsWithBoundedPoles 0, (h₂ : C.F) = Δ.sh γ h → A₂ h₂ = A h) ∧
        ∀ η : Δ'.FormsWithBoundedPoles 0, ((B₂ η : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh γ (B η)

def TargetAutEquivariance : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    ∀ γ' ∈ RationalAutomorphisms k C', ∀ (A₂ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B₂ : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      IsForwardDifferentialMap k Δ Δ' (PadicSections.B.HPlace.push (ka γ') P) X A₂ → IsBackwardDifferentialMap k p Δ Δ' (PadicSections.B.HPlace.push (ka γ') P) X B₂ →
      (∀ h : Δ.FormsWithBoundedPoles 0, ((A₂ h : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.sh γ' (A h)) ∧
        ∀ η η₂ : Δ'.FormsWithBoundedPoles 0, (η₂ : C'.F) = Δ'.sh γ' η → B₂ η₂ = B η

def GaloisEquivariance : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
      IsForwardDifferentialMap k Δ Δ' (C'.gp σ P) (C.gs σ X) A ∧ IsBackwardDifferentialMap k p Δ Δ' (C'.gp σ P) (C.gs σ X) B

theorem correspondenceEquivariance_of_source_target_galois (h1 : SourceAutEquivariance) (h2 : TargetAutEquivariance) (h3 : GaloisEquivariance) : SrG := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X A B hX hA hB
  exact ⟨h1 p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hX hA hB,
    h2 p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hX hA hB,
    h3 p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hX hA hB⟩

end PadicSections.G.Mv
