import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.TaylorValue
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem gp_of_not_pt {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (hV : ¬ C.IsRationalPointOver (k0 K k Ω) V) : C.IsGenericPointOver (k0 K k Ω) V := by
  haveI hk0 : IsAlgClosed (k0 K k Ω) := by
    have := hU.2.1
    have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
    exact IsAlgClosed.of_ringEquiv k _
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv
  by_contra hG
  apply hV
  rw [placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) V]
  intro f hf hfV
  have hfF : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hf)
  have ha := ((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 V).2.2.1 hG _ (value_mem_pointField_of_mem_functionsOver C _ V f hfF)
  exact GreedyPointAvoidance.mem_of_alg (k0 K k Ω) _ ha

def DiagonalValueAtGenericPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ (s₁ : Sp Ω) (V : C.CurvePlace₂) (τ : C.F) (φ : Ω) (j : ℤ) (f : C.F), S.Dvx (k0 K k Ω) x s₁ x₀ → IsEtaleParameter C (k0 K k Ω) V τ →
    φ ∈ S.E (k0 K k Ω) x → (∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → φ ∈ s.w) → 0 ≤ j → S.IsLeadingCoefficient (k0 K k Ω) s₁ j φ f →
    C.IsGenericPointOver (k0 K k Ω) V → ∀ s : Sp Ω, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ →
      s.SpecializesTo₂ (φ / S.δ τ ^ j) (C.vl V (f / S.Δ₁.dr τ ^ j))

theorem diagonalValueAtNonrationalPoint_of_genericPoint (hG : DiagonalValueAtGenericPoint) : DiagonalValueAtNonrationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hV
  have hGV := gp_of_not_pt hp hU C hC.1 V hV
  refine ⟨?_, hG p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL hGV⟩
  refine mem_place_of_genericPoint C _ V hGV _ ?_
  exact div_mem hL.1 (zpow_mem (((derivationStatementTwo_holds p K k Ω hp hU C hC.1 S.Δ₁).2.2.2 (k0 K k Ω)).2 τ hE.1) j)

end PadicSections.G
