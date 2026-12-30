import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.Reduction

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def DiagonalQuotientRegular : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    C.IsRationalPointOver (k0 K k Ω) V → ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ / S.δ τ ^ j ∈ s.w

def RegularFunctionUniqueValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → ∀ ψ : Ω, ψ ∈ S.E (k0 K k Ω) x →
    (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → ψ ∈ s.w) →
    ∀ (s s' : Sp Ω) (c : Ω), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → S.SpecializesToDiagonalPoint (k0 K k Ω) x s' V x₀ → s.SpecializesTo₂ ψ c → s'.SpecializesTo₂ ψ c

def DiagonalQuotientValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    C.IsRationalPointOver (k0 K k Ω) V → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ / S.δ τ ^ j ∈ s.w) →
    f / S.Δ₁.dr τ ^ j ∈ V.1 ∧ ∃ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ ∧ s.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl V (f / S.Δ₁.dr τ ^ j))


theorem value_mem_pointField_of_mem_functionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) : C.vl V f ∈ C.ptF L V := by
  by_cases hfV : f ∈ V.1
  · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hf, hfV, rfl⟩)
  · have : C.vl V f = 0 := by
      unfold Cv.vl
      rw [dif_neg]
      rintro ⟨a, ha⟩
      apply hfV
      have h1 : f - algebraMap Ω C.F a ∈ V.1 := (V.1.valuation_le_one_iff _).mp (le_of_lt ha)
      have h2 : algebraMap Ω C.F a ∈ V.1 := V.2.1 a
      simpa using V.1.add_mem _ _ h1 h2
    rw [this]; exact zero_mem _

theorem diagonalValueAtRationalPoint_of_quotientValue (hR : DiagonalQuotientRegular) (hO : RegularFunctionUniqueValue) (hV : DiagonalQuotientValue) : DiagonalValueAtRationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hP
  have hreg := hR p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hP
  obtain ⟨hg, s', hs', hv⟩ := hV p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hP hreg
  refine ⟨hg, fun s hs => ?_⟩
  have hmem : φ / S.δ τ ^ j ∈ S.E (k0 K k Ω) x := by
    have hτ : τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := hE.1
    have h1 : C.vl S.P₁ τ ∈ S.E (k0 K k Ω) x :=
      le_sup_left (a := S.E₀ (k0 K k Ω)) (le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (value_mem_pointField_of_mem_functionsOver C _ S.P₁ τ hτ))
    have h2 : C.vl S.P₂ τ ∈ S.E (k0 K k Ω) x :=
      le_sup_left (a := S.E₀ (k0 K k Ω)) (le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) (value_mem_pointField_of_mem_functionsOver C _ S.P₂ τ hτ))
    exact div_mem hφ (zpow_mem (sub_mem h1 h2) j)
  exact hO p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO' hF x x₀ hx₀ V hP _ hmem hreg s' s _ hs' hs hv

end PadicSections.G
