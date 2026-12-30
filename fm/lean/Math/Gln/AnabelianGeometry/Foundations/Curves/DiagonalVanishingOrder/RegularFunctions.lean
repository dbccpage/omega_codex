import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericPoint

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

def RegularAtDiagonalCentres {K : Type} (k : Type) {Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) (x : S.X) (V : C.CurvePlace₂) (b : Ω) : Prop :=
  b ∈ S.E (k0 K k Ω) x ∧ ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → b ∈ s.w

def RegularAtDiagonalCentresUniqueValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → ∀ b : Ω, RegularAtDiagonalCentres k S x V b →
    ∀ (s s' : Sp Ω) (c : Ω), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → S.SpecializesToDiagonalPoint (k0 K k Ω) x s' V x₀ → s.SpecializesTo₂ b c → s'.SpecializesTo₂ b c

def RegularIsLocalQuotient : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → ∀ φ ∈ S.E (k0 K k Ω) x, (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) →
    ∃ b c : Ω, RegularAtDiagonalCentres k S x V b ∧ RegularAtDiagonalCentres k S x V c ∧ φ * c = b ∧
      ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → ∃ v : Ω, v ≠ 0 ∧ s.SpecializesTo₂ c v

theorem regular_unique_value_of_local_quotient (hO : RegularAtDiagonalCentresUniqueValue) (hL : RegularIsLocalQuotient) : RegularFunctionUniqueValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ V hP ψ hψ hw s s' c hs hs' hsc
  obtain ⟨b, c', hb, hc', he, hv⟩ := hL p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ V hP ψ hψ hw
  obtain ⟨v, hv0, hcv⟩ := hv s hs
  have hbw : b ∈ s.w := hb.2 s hs.1 hs.2.1 hs.2.2.1
  have hb1 : s.SpecializesTo₂ b (s.ρ ⟨b, hbw⟩) := ⟨hbw, rfl⟩
  have hc0 : c' ≠ 0 := by
    rintro rfl; exact hv0 (to_unique s hcv (ImplicitDifferentiationAtPlace.to_zero s))
  have hψe : ψ = b / c' := by rw [eq_div_iff hc0, he]
  have t1 := to_div s hb1 hcv hv0
  rw [← hψe] at t1
  have hcc := to_unique s hsc t1
  have t2 := to_div s' (hO p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ V hP b hb s s' _ hs hs' hb1)
    (hO p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ V hP c' hc' s s' _ hs hs' hcv) hv0
  rw [← hψe, ← hcc] at t2
  exact t2

def GenericCentreTwist : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) V → ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ →
    ∃ (s' : Sp Ω) (σ : Ω ≃ₐ[K] Ω), S.Dvx (k0 K k Ω) x s' x₀ ∧
      (∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ V.1 → σ (C.vl S.P₂ g) = C.vl V g) ∧ ∀ a b, s'.SpecializesTo₂ a b → s.SpecializesTo₂ a (σ b)

def GenericDiagonalPlacesAgree : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ s' : Sp Ω) (ψ c : Ω), S.Dvx (k0 K k Ω) x s₁ x₀ → S.Dvx (k0 K k Ω) x s' x₀ →
    ψ ∈ S.E (k0 K k Ω) x → s₁.SpecializesTo₂ ψ c → s'.SpecializesTo₂ ψ c

theorem diagonal_value_generic_of_twist (hT : GenericCentreTwist) (hG : GenericDiagonalPlacesAgree) : DiagonalValueAtGenericPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hV s hs
  obtain ⟨s', σ, hD', hσ, hcomp⟩ := hT p K k Ω hp hU h T hT' hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hV s hs
  have htay := taylorValueGenericDiagonal_holds p K k Ω hp hU h T hT' hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL
  have hmem : φ / S.δ τ ^ j ∈ S.E (k0 K k Ω) x := by
    have hτ : τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := hE.1
    have h1 : C.vl S.P₁ τ ∈ S.E (k0 K k Ω) x :=
      le_sup_left (a := S.E₀ (k0 K k Ω)) (le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (value_mem_pointField_of_mem_functionsOver C _ S.P₁ τ hτ))
    have h2 : C.vl S.P₂ τ ∈ S.E (k0 K k Ω) x :=
      le_sup_left (a := S.E₀ (k0 K k Ω)) (le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) (value_mem_pointField_of_mem_functionsOver C _ S.P₂ τ hτ))
    exact div_mem hφ (zpow_mem (sub_mem h1 h2) j)
  have t' := hG p K k Ω hp hU h T hT' hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ s' _ _ hD hD' hmem htay
  have hg : f / S.Δ₁.dr τ ^ j ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    div_mem hL.1 (zpow_mem (((derivationStatementTwo_holds p K k Ω hp hU C hC.1 S.Δ₁).2.2.2 (k0 K k Ω)).2 τ hE.1) j)
  have hgV := mem_place_of_genericPoint C _ V hV _ hg
  have := hcomp _ _ t'
  rwa [hσ _ hg hgV] at this

end PadicSections.G
