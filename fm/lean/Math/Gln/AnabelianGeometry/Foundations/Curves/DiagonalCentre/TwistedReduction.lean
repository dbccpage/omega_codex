import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TwistedPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ConstantImageZero
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ReductionAtTwistedSpecialization : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (Y : T.M), s.IsSpecializationOver (k0 K k Ω) → (∀ c ∈ (k0 K k Ω), σ c = c) →
    T.red (TwistedSpecialization s σ) Y - T.red s (σ • Y) ∈ T.Λ

def GaloisMovesByTorsionPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (σ : Ω ≃ₐ[K] Ω), (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) → σ • (S.rep x) - (S.rep x) ∈ T.TorsionPreimageSubgroup S.m

theorem FL_le_FL_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (hL : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hL))

theorem twistedDiagonalCentre_of_galoisMovesByTorsionPoint (hR : ReductionAtTwistedSpecialization) (hH : GaloisMovesByTorsionPoint) : TwistedDiagonalCentre := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x s₁ σ h1O h11 h12 hσ
  have hC0 : C.IsCurveModel := hC'.1
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hσL : ∀ c ∈ C.ptF (k0 K k Ω) S.P₂, σ c = c := fun c hc => hσ c (le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) hc)
  have hkL : (k0 K k Ω) ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hσk : ∀ c ∈ (k0 K k Ω), σ c = c := fun c hc => hσL c (hkL hc)
  have h2O : (TwistedSpecialization s₁ σ).IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) := twistedSpecialization_ov s₁ σ _ h1O hσL
  have hs0 : s₁.IsSpecializationOver (k0 K k Ω) := ov_of_ov_ptF C _ _ s₁ h1O
  have hG : C.IsGenericPointOver (C.ptF (k0 K k Ω) S.P₂) S.P₁ := hS'.2.2.2.2.2.1.2
  have hreg : ∀ f ∈ C.FunctionSubfieldOver (C.ptF (k0 K k Ω) S.P₂), f ∈ S.P₁.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂)).2 S.P₁).1.1 hG
  refine ⟨TwistedSpecialization s₁ σ, h2O, ?_, centre_self_of_over_pointField C _ _ _ h2O, ?_⟩
  · intro f hf hfV
    rw [twistedSpecialization_to_iff]
    have hv : C.vl S.P₁ f ∈ S.E₀ (k0 K k Ω) :=
      le_sup_left (b := C.ptF (k0 K k Ω) S.P₂)
        (IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hf, hreg f (FL_le_FL_of_le C hkL hf), rfl⟩))
    rw [hσ _ hv]
    exact h11 f hf hfV
  · have hm : ¬ p ∣ S.m := hS'.2.2.2.2.1
    have htor := hH p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x σ hσ
    have hfl := PadicSections.G.PointFieldGenericSum.tors_le hT' hm htor (k0 K k Ω) hk0.1
    have hfix := PadicSections.G.ReductionFixedConstant.red_fix hT' hk0 _ hfl s₁ hs0
    rw [PadicSections.G.PointFieldHomFixed.cl_eq_iff] at hfix
    have hrc := hR p K k Ω hp hU h T hT' s₁ σ (S.rep x) hs0 hσk
    have e : T.red (TwistedSpecialization s₁ σ) (S.rep x) - T.red s₁ (S.rep x) - (σ • (S.rep x) - (S.rep x)) =
        (T.red (TwistedSpecialization s₁ σ) (S.rep x) - T.red s₁ (σ • (S.rep x))) +
        (T.red s₁ (σ • (S.rep x) - (S.rep x)) - (σ • (S.rep x) - (S.rep x))) := by
      rw [map_sub]; abel
    rw [e]
    exact T.Λ.add_mem hrc hfix

end PadicSections.G
