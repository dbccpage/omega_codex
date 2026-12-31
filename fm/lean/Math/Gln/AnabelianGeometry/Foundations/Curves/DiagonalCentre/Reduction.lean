import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def GenericDiagonalCentreExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → ∃ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀

def DiagonalCentreSpecializes : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀ → ∀ V' : C.CurvePlace₂, ∃ s' : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s' V' x₀

def LeadingTermsAtDiagonalPlace : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (φ : Ω), S.Dvx (k0 K k Ω) x s₁ x₀ → φ ∈ S.E (k0 K k Ω) x → φ ≠ 0 →
      ∃ (j : ℤ) (f : C.F), f ≠ 0 ∧ S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f

theorem diagonalCentre_glue (hE : GenericDiagonalCentreExists) (hS : DiagonalCentreSpecializes) (hL : LeadingTermsAtDiagonalPlace) : Mv.D0a := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hF x x₀ hx₀
  refine ⟨fun s V hA => ?_, fun s₁ φ hD hφ h0 =>
    hL p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ φ hD hφ h0⟩
  obtain ⟨s₁, hs₁⟩ := hE p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hF x x₀ hx₀ s V hA
  exact ⟨⟨s₁, hs₁⟩, hS p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ hs₁⟩

end PadicSections.G
