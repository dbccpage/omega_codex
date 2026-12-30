import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem ht_reindex {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} (k : Fin (d + 1 + e) → ℤ)
    (C : Fin (d + 1 + e) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (e1 : Fin (d + 1) ≃ {i // k i = 1}) (e0 : Fin e ≃ {i // ¬k i = 1})
    (h1 : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (d + 1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (h2 : ∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) (h3 : ∀ i, Continuous (C i))
    (h4 : ∀ a, (∀ i, k i = 1 → C i a = 0) → a = 0)
    (h5 : ∀ σ ∈ act.G, ∀ i, k i = 1 → ∀ a, C i (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • C i a)
    (h6 : ∀ σ ∈ act.G, ∀ i, k i ≠ 1 → ∀ a, C i (act σ a) = σ • C i a)
    (h7 : ∀ l : Fin (d + 1 + e) → ℂ_[p], (∀ a, ∑ i, l i * C i a = 0) → l = 0) :
    openActionHodgeTateData p d e act (fun j => C (e1 j)) (fun l => C (e0 l)) := by
  refine ⟨h1, h2, fun j => h3 _, fun l => h3 _, fun a ha => h4 a fun i hi => ?_,
    fun σ hσ j a => h5 σ hσ _ (e1 j).2 a, fun σ hσ l a => h6 σ hσ _ (e0 l).2 a, ?_⟩
  · have := ha (e1.symm ⟨i, hi⟩)
    simpa using this
  · intro lc lu hl
    let L : Fin (d + 1 + e) → ℂ_[p] := fun i =>
      if hi : k i = 1 then lc (e1.symm ⟨i, hi⟩) else lu (e0.symm ⟨i, hi⟩)
    have hL1 : ∀ j, L (e1 j) = lc j := fun j => by
      simp only [L, dif_pos (e1 j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hL0 : ∀ l, L (e0 l) = lu l := fun l => by
      simp only [L, dif_neg (e0 l).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hL : ∀ a, ∑ i, L i * C i a = 0 := by
      intro a
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => k i = 1) (fun i => L i * C i a),
        ← e1.sum_comp, ← e0.sum_comp]
      simp only [hL1, hL0]
      exact hl a
    have hz := h7 L hL
    refine ⟨funext fun j => ?_, funext fun l => ?_⟩
    · have := congrFun hz (e1 j); rw [hL1] at this; exact this
    · have := congrFun hz (e0 l); rw [hL0] at this; exact this

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
