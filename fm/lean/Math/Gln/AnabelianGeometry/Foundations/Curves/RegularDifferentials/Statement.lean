import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SpanningDifferentialsDiagonalFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∃ (n : ℕ) (α : Fin n → C.F) (u : Fin n → Ω),
    (∀ i, α i ∈ S.Δ₁.FormsWithBoundedPoles 0 ∧ α i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧ (∀ i, u i ∈ S.E₀ (k0 K k Ω)) ∧
    (∀ i (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V →
      PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s.SpecializesTo₂ (u i) 0) ∧
    (∀ i (s₁ : Sp Ω), s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ →
      S.IsLeadingCoefficient (k0 K k Ω) s₁ 1 (u i) (α i)) ∧
    ∀ f ∈ S.Δ₁.FormsWithBoundedPoles 0, f ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ∃ c : Fin n → Ω, (∀ i, c i ∈ k0 K k Ω) ∧ f = ∑ i, algebraMap Ω C.F (c i) * α i

end PadicSections.G.Mv
