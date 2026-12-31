import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.CompositePoint

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def LeadingTermsBaseField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀ →
  ∀ e ∈ S.E₀ (k0 K k Ω), e ≠ 0 → ∃ (j : ℤ) (f : C.F), f ≠ 0 ∧ S.IsLeadingCoefficient (k0 K k Ω) s₁ j e f

def ApproximationByBaseField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀ →
  ∀ φ ∈ S.E (k0 K k Ω) x, φ ≠ 0 → ∃ e ∈ S.E₀ (k0 K k Ω), e ≠ 0 ∧ s₁.SpecializesTo₂ ((φ - e) / e) 0

theorem to_one_add {Ω : Type} [Field Ω] (s : Sp Ω) {u : Ω} (h : s.SpecializesTo₂ u 0) : s.SpecializesTo₂ (1 + u) 1 := by
  obtain ⟨hu, hv⟩ := h
  refine ⟨add_mem s.w.one_mem hu, ?_⟩
  have e : (⟨1 + u, add_mem s.w.one_mem hu⟩ : s.w) = 1 + ⟨u, hu⟩ := rfl
  rw [e, map_add, map_one, hv, add_zero]

theorem leadingTermsAtDiagonalPlace_of_baseField (hE : LeadingTermsBaseField) (hA : ApproximationByBaseField) : LeadingTermsAtDiagonalPlace := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ φ hD hφ h0
  obtain ⟨e, he, he0, hu⟩ := hA p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ hD φ hφ h0
  obtain ⟨j, f, hf0, hfL, hto⟩ := hE p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ hD e he he0
  refine ⟨j, f, hf0, hfL, ?_⟩
  have h1 : s₁.SpecializesTo₂ (1 + (φ - e) / e) 1 := to_one_add s₁ hu
  have e2 : φ / S.δ S.Δ₁.t₀ ^ j = (e / S.δ S.Δ₁.t₀ ^ j) * (1 + (φ - e) / e) := by
    field_simp
    ring
  rw [e2]
  simpa using SpecializationComposition.to_mul s₁ hto h1

end PadicSections.G
