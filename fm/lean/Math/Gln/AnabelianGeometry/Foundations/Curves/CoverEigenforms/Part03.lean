import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def CoverEigenDictionary : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C Cm : Cv k Ω, C.IsCurveModel → Cm.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [CommGroup G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] Cm.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)), Cov C Cm j ρ →
  ∀ Δm : CoordinateDerivation₂ Cm, Δm.t₀ = j Δ.t₀ →
  ∀ (χ₁ : G →* Ωˣ) (y₁ : Cm.F) (Dy : Cm.Dv) (D : C.Dv), y₁ ≠ 0 → IsCharacterEigenvector ρ χ₁ y₁ →
    B.IsDivOf Ω Cm.F y₁ Dy → ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy →
  ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ E : ℕ,
    (∀ H : Cm.F, (H ∈ Δm.FormsWithBoundedPoles 0 ∧ IsCharacterEigenvector ρ (χ₁ ^ (σ * (p : ℤ) ^ E)) H) ↔
      ∃ h ∈ Δ.FormsWithBoundedPoles ((σ * (p : ℤ) ^ E) • D), H = y₁ ^ (σ * (p : ℤ) ^ E) * j h) ∧
    ∀ e ≤ E, ∀ h : C.F,
      (Δm.CartierOperator p)^[e] (y₁ ^ (σ * (p : ℤ) ^ E) * j h) = y₁ ^ (σ * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] h)

end PadicSections.G.Mv
