import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.OfParts

noncomputable section

namespace PadicSections
namespace G
namespace HR

def IsDeckReduction {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b)
    (σ : MarkedLineGaloisGroup l a) (τ : MarkedLineGaloisGroup l b) : Prop :=
  ∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = τ (r ⟨x, hx⟩)

def DeckReductionProperties {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b) : Prop :=
  (∀ σ : MarkedLineGaloisGroup l a, ∃ τ, IsDeckReduction W r σ τ) ∧ (∀ τ : MarkedLineGaloisGroup l b, ∃ σ, IsDeckReduction W r σ τ) ∧
  (∀ τ : MarkedLineGaloisGroup l b, (∀ x : W, τ (r x) = r x) → τ = 1) ∧
  ∀ f : MarkedLineGaloisGroup l a ≃* MarkedLineGaloisGroup l b, (∀ σ, IsDeckReduction W r σ (f σ)) → Continuous f ∧ Continuous f.symm

def DeckReductionPropertiesHold : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)), IsGaussTowerReduction W r →
    DeckReductionProperties W r

theorem exists_continuousMulEquiv_isDeckReduction {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b)
    (hkeep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ W ↔ x ∈ W)
    (hin : ∀ σ : MarkedLineGaloisGroup l a, (∀ (x : MarkedLineTower l a) (hx : x ∈ W) (h' : σ x ∈ W), r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1)
    (hP : DeckReductionProperties W r) :
    ∃ β : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l b, (∀ σ, IsDeckReduction W r σ (β σ)) ∧
      ∀ τ : MarkedLineGaloisGroup l b, (∀ x : W, τ (r x) = r x) → τ = 1 := by
  obtain ⟨hE, hO, hI, hT⟩ := hP
  have huniq : ∀ σ τ₁ τ₂, IsDeckReduction W r σ τ₁ → IsDeckReduction W r σ τ₂ → τ₁ = τ₂ := by
    intro σ τ₁ τ₂ h1 h2
    have : τ₁⁻¹ * τ₂ = 1 := by
      apply hI
      intro x
      have hx' : σ (x : MarkedLineTower l a) ∈ W := (hkeep _ _).2 x.2
      have e1 := h1 x x.2 hx'
      have e2 := h2 x x.2 hx'
      rw [AlgEquiv.mul_apply, ← e2, e1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rw [← mul_inv_cancel_left τ₁ τ₂, this, mul_one]
  choose f hf using hE
  have hf1 : f 1 = 1 := huniq 1 _ 1 (hf 1) (fun x hx h' => rfl)
  have hmul : ∀ σ₁ σ₂, f (σ₁ * σ₂) = f σ₁ * f σ₂ := by
    intro σ₁ σ₂
    apply huniq (σ₁ * σ₂) _ _ (hf _)
    intro x hx h'
    have h2 : σ₂ x ∈ W := (hkeep _ _).2 hx
    have := hf σ₁ (σ₂ x) h2 h'
    rw [hf σ₂ x hx h2] at this
    exact this
  let fH : MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l b :=
    { toFun := f
      map_one' := hf1
      map_mul' := hmul }
  have hbij : Function.Bijective fH := by
    constructor
    · intro σ₁ σ₂ h
      have h1 : σ₂⁻¹ * σ₁ = 1 := by
        apply hin
        intro x hx h'
        have hx1 : σ₁ x ∈ W := (hkeep _ _).2 hx
        have e := hf σ₁ x hx hx1
        have e' := hf σ₂⁻¹ (σ₁ x) hx1 h'
        change r ⟨σ₂⁻¹ (σ₁ x), h'⟩ = _
        rw [e', e]
        change (f σ₂⁻¹) ((f σ₁) _) = _
        rw [← AlgEquiv.mul_apply, show f σ₁ = f σ₂ from h, ← hmul, inv_mul_cancel]
        rw [hf1]
        rfl
      rw [← mul_inv_cancel_left σ₂ σ₁, h1, mul_one]
    · intro τ
      obtain ⟨σ, hσ⟩ := hO τ
      exact ⟨σ, huniq σ _ _ (hf σ) hσ⟩
  let fE : MarkedLineGaloisGroup l a ≃* MarkedLineGaloisGroup l b := MulEquiv.ofBijective fH hbij
  obtain ⟨hc1, hc2⟩ := hT fE (fun σ => hf σ)
  exact ⟨{ toMulEquiv := fE, continuous_toFun := hc1, continuous_invFun := hc2 }, fun σ => hf σ, hI⟩

theorem deckReductionIsomorphism_of_properties (h : DeckReductionPropertiesHold) : DeckReductionIsomorphism := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL D aU t i0 al RR pi O pt hC W r h5
  obtain ⟨β, hβ, hI⟩ := exists_continuousMulEquiv_isDeckReduction W r h5.2.2.2.2.1 h5.2.2.2.2.2
    (h p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r h5)
  exact ⟨β, fun σ => hβ σ, hI⟩

end HR
end G
end PadicSections
