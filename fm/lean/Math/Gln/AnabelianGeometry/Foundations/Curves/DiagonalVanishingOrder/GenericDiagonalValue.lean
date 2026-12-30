import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.RationalPoint
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def TaylorValueGenericDiagonal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    s₁.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl S.P₂ (f / S.Δ₁.dr τ ^ j))

def CompositeCentredOnDiagonal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂), S.Dvx (k0 K k Ω) x s₁ x₀ → C.IsRationalPointOver (k0 K k Ω) V →
    ∀ s₂ : Sp Ω, s₂.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₂ V →
    ∃ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ ∧ (∀ a, a ∈ s.w ↔ ∃ b, s₁.SpecializesTo₂ a b ∧ b ∈ s₂.w) ∧
      ∀ a b c, s₁.SpecializesTo₂ a b → s₂.SpecializesTo₂ b c → s.SpecializesTo₂ a c

def GenericPointSpecializes : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → ∃ s₂ : Sp Ω, s₂.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₂ V

def RegularOfFiniteSpecializations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω),
    (∀ s₂ : Sp Ω, s₂.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₂ V → C.vl S.P₂ g ∈ s₂.w) → g ∈ V.1

theorem eq_of_specialization_to {Ω : Type} [Field Ω] (s : Sp Ω) {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') :
    b = b' := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  rfl

theorem diagonalQuotientValue_of_taylorValue (hDe2 : Mv.DerivationStatementTwo) (hT : TaylorValueGenericDiagonal) (hC : CompositeCentredOnDiagonal) (hX : GenericPointSpecializes)
    (hR : RegularOfFiniteSpecializations) : DiagonalQuotientValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hP hreg
  have htay := hT p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL
  have hgF : f / S.Δ₁.dr τ ^ j ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    div_mem hL.1 (zpow_mem (((hDe2 p K k Ω hp hU C hC'.1 S.Δ₁).2.2.2 (k0 K k Ω)).2 τ hE.1) j)
  have hgV : f / S.Δ₁.dr τ ^ j ∈ V.1 := by
    refine hR p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ V hP _ hgF ?_
    intro s₂ hs₂ hct
    obtain ⟨s, hs, hmem, -⟩ := hC p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V hD hP s₂ hs₂ hct
    obtain ⟨b, hb, hb2⟩ := (hmem _).1 (hreg s hs)
    rw [eq_of_specialization_to s₁ htay hb]
    exact hb2
  refine ⟨hgV, ?_⟩
  obtain ⟨s₂, hs₂, hct⟩ := hX p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ V hP
  obtain ⟨s, hs, -, hcomp⟩ := hC p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V hD hP s₂ hs₂ hct
  exact ⟨s, hs, hcomp _ _ _ htay (hct _ hgF hgV)⟩

end PadicSections.G
