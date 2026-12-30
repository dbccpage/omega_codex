import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section PhDe

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def deckConj₂ (ψ : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L _ x) = algebraMap L _ y) (σ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := ψ.symm.trans (σ.toRingEquiv.trans ψ)) (fun x => by
    obtain ⟨y, hy⟩ := h x
    show ψ (σ (ψ.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply])

theorem deckConj₂_conj (ψ : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L _ x) = algebraMap L _ y) (σ : towerGaloisGroup₂ k L A l S) :
    twIsConj ψ σ (deckConj₂ ψ h σ) := fun _ => rfl

theorem comap_deck_comap_algebraMap (τ : towerGaloisGroup₂ k L A l S) (X : ValuationSubring (twT k L A l S)) :
    (X.comap (τ : twT k L A l S →+* twT k L A l S)).comap (algebraMap L _) = X.comap (algebraMap L _) := by
  ext x
  simp only [ValuationSubring.mem_comap]
  show τ (algebraMap L _ x) ∈ X ↔ _
  rw [AlgEquiv.commutes]

def ringEquivCompDeck (ph : twT k L A l S ≃+* twT k L A l S) (τ : towerGaloisGroup₂ k L A l S) :
    twT k L A l S ≃+* twT k L A l S :=
  τ.toRingEquiv.trans ph

theorem ringEquivCompDeck_apply (ph : twT k L A l S ≃+* twT k L A l S) (τ : towerGaloisGroup₂ k L A l S) (x) :
    ringEquivCompDeck ph τ x = ph (τ x) := rfl

theorem iterate_frobeniusCompDeck_algebraMap (ph : twT k L A l S ≃+* twT k L A l S) (τ : towerGaloisGroup₂ k L A l S)
    (h : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) :
    ∀ (m : ℕ) (x : L), (⇑(ringEquivCompDeck ph τ))^[m] (algebraMap L _ x) = (⇑ph)^[m] (algebraMap L _ x)
  | 0, _ => rfl
  | m + 1, x => by
    obtain ⟨y, hy⟩ := h x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ringEquivCompDeck_apply,
      AlgEquiv.commutes, hy, iterate_frobeniusCompDeck_algebraMap ph τ h m y]

theorem isFrobenius_frobeniusCompDeck {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (τ : towerGaloisGroup₂ k L A l S)
    (hF : twFrob Q ph) : twFrob Q (ringEquivCompDeck ph τ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hF
  refine ⟨h0, fun x => ?_, fun x => ?_, fun c => ?_, fun x => ?_, fun W => ?_⟩
  · rw [ringEquivCompDeck_apply, AlgEquiv.commutes]; exact h1 x
  · obtain ⟨y, hy⟩ := h2 x
    refine ⟨y, ?_⟩
    show τ.symm (ph.symm (algebraMap L _ x)) = _
    rw [hy, AlgEquiv.commutes]
  · rw [ringEquivCompDeck_apply, AlgEquiv.commutes]; exact h3 c
  · have e : {y | ∃ m : ℕ, (⇑(ringEquivCompDeck ph τ))^[m] (algebraMap L _ x) = y} =
        {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L _ x) = y} := by
      ext y
      simp only [Set.mem_ofPred_eq, iterate_frobeniusCompDeck_algebraMap ph τ h1]
    rw [e]; exact h4 x
  · have e : W.comap (ringEquivCompDeck ph τ).toRingHom =
        (W.comap ph.toRingHom).comap (τ : twT k L A l S →+* twT k L A l S) := rfl
    rw [h5 W, e]
    unfold twOverSet
    rw [comap_deck_comap_algebraMap]

theorem frobeniusCompDeck_keeps_places {n : ℕ} {S₁ : Fin n → HPlace k L}
    {ph : twT k L A l (Set.range S₁) ≃+* twT k L A l (Set.range S₁)} (τ : towerGaloisGroup₂ k L A l (Set.range S₁))
    (hK : KeepsS l S₁ ph) : KeepsS l S₁ (ringEquivCompDeck ph τ) := by
  intro i W
  have e : W.comap (ringEquivCompDeck ph τ).toRingHom =
      (W.comap ph.toRingHom).comap (τ : twT k L A l (Set.range S₁) →+* twT k L A l (Set.range S₁)) := rfl
  rw [hK i W, e]
  unfold twOverSet
  rw [comap_deck_comap_algebraMap]

theorem tower_rel_frobeniusCompDeck {n : ℕ} {S₁ : Fin n → HPlace k L} {E : Type} [Group E] [TopologicalSpace E]
    {F : Subgroup E} {ph : twT k L A l (Set.range S₁) ≃+* twT k L A l (Set.range S₁)}
    {al : towerGaloisGroup₂ k L A l (Set.range S₁) ≃ₜ* F} {e : E} (τ : towerGaloisGroup₂ k L A l (Set.range S₁))
    (hR : MarkingIntertwinesConj F l S₁ ph al e) : MarkingIntertwinesConj F l S₁ (ringEquivCompDeck ph τ) al (e * (al τ : E)) := by
  intro σ σ' hσ
  have hc : twIsConj ph (τ * σ * τ⁻¹) σ' := by
    intro x
    rw [hσ x]
    rfl
  rw [hR _ _ hc, map_mul, map_mul, map_inv]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

end PhDe

end HR
end G
end PadicSections
