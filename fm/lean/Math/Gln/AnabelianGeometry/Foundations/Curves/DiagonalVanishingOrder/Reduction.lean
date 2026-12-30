import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def DiagonalValueAtRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    C.IsRationalPointOver (k0 K k Ω) V → f / S.Δ₁.dr τ ^ j ∈ V.1 ∧
      ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → s.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl V (f / S.Δ₁.dr τ ^ j))

def DiagonalValueAtNonrationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    ¬ C.IsRationalPointOver (k0 K k Ω) V → f / S.Δ₁.dr τ ^ j ∈ V.1 ∧
      ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → s.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl V (f / S.Δ₁.dr τ ^ j))

theorem diagonalValue_glue (hP : DiagonalValueAtRationalPoint) (hN : DiagonalValueAtNonrationalPoint) : Mv.D1a := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL
  by_cases hV : C.IsRationalPointOver (k0 K k Ω) V
  · exact hP p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hV
  · exact hN p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hV

end PadicSections.G
