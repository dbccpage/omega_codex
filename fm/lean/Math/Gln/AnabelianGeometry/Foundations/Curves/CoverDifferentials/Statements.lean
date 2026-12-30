import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace Statements₄

def P1 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ →
  ∀ h : C.F, Δ₁.CartierOperator p (j h) = j (Δ.CartierOperator p h)

def P2 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ →
  ZarhinThetaJacobians.IsDivisorPullback₂ j Δ.K₀ Δ₁.K₀

def P3 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ →
  ∀ χ : G →* Ωˣ, ∃ y ∈ C₁.FunctionSubfieldOver (k0 k k Ω), y ≠ 0 ∧ IsCharacterEigenvector ρ χ y

def P4 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (G : Type) [Group G] [Fintype G],
    ¬ p ∣ Fintype.card G → ∀ (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)), Cov C C₁ j ρ →
  ∀ Δ₁ : CoordinateDerivation₂ C₁, Δ₁.t₀ = j Δ.t₀ →
  ∀ χ : G →* Ωˣ, ∀ (y : C₁.F) (Dy : C₁.Dv), y ≠ 0 → IsCharacterEigenvector ρ χ y → B.IsDivOf Ω C₁.F y Dy →
      (∃ D : C.Dv, ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy) ∧
      ∀ D : C.Dv, ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy → ∀ h : C₁.F, (h ∈ Δ₁.FormsWithBoundedPoles 0 ∧ IsCharacterEigenvector ρ χ h) ↔ ∃ h₀ ∈ Δ.FormsWithBoundedPoles D, h = y * j h₀

theorem glue (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) : CoverDifferentialsSecondProperty := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov Δ₁ ht
  refine ⟨h1 p k Ω hp hU C C₁ hC hC₁ Δ G hG j ρ hcov Δ₁ ht, h2 p k Ω hp hU C C₁ hC hC₁ Δ G hG j ρ hcov Δ₁ ht,
    fun χ => ⟨h3 p k Ω hp hU C C₁ hC hC₁ Δ G hG j ρ hcov Δ₁ ht χ, h4 p k Ω hp hU C C₁ hC hC₁ Δ G hG j ρ hcov Δ₁ ht χ⟩⟩

end Statements₄

end PadicSections.G.Mv
