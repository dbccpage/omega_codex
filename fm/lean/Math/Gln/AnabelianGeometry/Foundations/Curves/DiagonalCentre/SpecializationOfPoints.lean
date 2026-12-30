import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.Reduction

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def SpecializationBetweenGenericPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∃ s₁ : Sp Ω, s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) ∧ PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ ∧ PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₂ S.P₂

def CompositeKeepsClassModLattice : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₁ : Sp Ω), s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₂ S.P₂ →
  ∀ V' : C.CurvePlace₂, ∃ s' : Sp Ω, s'.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C (k0 K k Ω) s' S.P₁ V' ∧ PlaceSpecializesTo C (k0 K k Ω) s' S.P₂ V' ∧
    T.red s' (S.rep x) - T.red s₁ (S.rep x) ∈ T.Λ

def DiagonalCentreClassDifference : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (V : C.CurvePlace₂) (s s' : Sp Ω), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s'.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s' S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s' S.P₂ V →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) ∧
      T.red s' (S.rep x) - T.red s (S.rep x) - (σ • (S.rep x) - (S.rep x)) ∈ T.Λ

def TwistedDiagonalCentre : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₁ : Sp Ω) (σ : Ω ≃ₐ[K] Ω), s₁.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₁ S.P₂ → PlaceSpecializesTo C (k0 K k Ω) s₁ S.P₂ S.P₂ →
    (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) →
    ∃ s₂ : Sp Ω, s₂.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) ∧ PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₁ S.P₂ ∧ PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₂ S.P₂ ∧
      T.red s₂ (S.rep x) - T.red s₁ (S.rep x) - (σ • (S.rep x) - (S.rep x)) ∈ T.Λ

theorem ov_of_ov_ptF {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (P : C.CurvePlace₂) (s : Sp Ω) (h : s.IsSpecializationOver (C.ptF L0 P)) : s.IsSpecializationOver L0 :=
  fun c hc => h c (IntermediateField.subset_adjoin K _ (Or.inl hc))

theorem genericDiagonalCentreExists_of_twistedDiagonalCentre (hX : SpecializationBetweenGenericPoints) (hC : CompositeKeepsClassModLattice) (hS : DiagonalCentreClassDifference)
    (hT : TwistedDiagonalCentre) : GenericDiagonalCentreExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s V hA
  obtain ⟨hsO, hs1, hs2, hsx⟩ := hA
  obtain ⟨s₁', h1O, h11, h12⟩ := hX p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF
  obtain ⟨s'', h2O, h21, h22, h2x⟩ :=
    hC p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x s₁' h1O h11 h12 V
  obtain ⟨σ, hσ, hσx⟩ :=
    hS p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x V s'' s h2O h21 h22 hsO hs1 hs2
  obtain ⟨s₁, h3O, h31, h32, h3x⟩ :=
    hT p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x s₁' σ h1O h11 h12 hσ
  refine ⟨s₁, h3O, ov_of_ov_ptF C _ _ s₁ h3O, h31, h32, ?_⟩
  have e : T.red s₁ (S.rep x) - x₀ =
      (T.red s₁ (S.rep x) - T.red s₁' (S.rep x) - (σ • S.rep x - S.rep x))
      - (T.red s'' (S.rep x) - T.red s₁' (S.rep x))
      - (T.red s (S.rep x) - T.red s'' (S.rep x) - (σ • S.rep x - S.rep x))
      + (T.red s (S.rep x) - x₀) := by abel
  rw [e]
  exact T.Λ.add_mem (T.Λ.sub_mem (T.Λ.sub_mem h3x h2x) hσx) hsx

theorem diagonalCentreSpecializes_of_compositeKeepsClass (hC : CompositeKeepsClassModLattice) : DiagonalCentreSpecializes := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x x₀ hx₀ s₁ hD V'
  obtain ⟨h1O, -, h11, h12, h1x⟩ := hD
  obtain ⟨s', h2O, h21, h22, h2x⟩ :=
    hC p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x s₁ h1O h11 h12 V'
  refine ⟨s', h2O, h21, h22, ?_⟩
  have e : T.red s' (S.rep x) - x₀ =
      (T.red s' (S.rep x) - T.red s₁ (S.rep x)) + (T.red s₁ (S.rep x) - x₀) := by abel
  rw [e]
  exact T.Λ.add_mem h2x h1x

end PadicSections.G
