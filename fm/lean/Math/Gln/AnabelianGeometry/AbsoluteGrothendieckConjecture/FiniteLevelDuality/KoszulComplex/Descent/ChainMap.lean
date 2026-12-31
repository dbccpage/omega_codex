import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.NormProductElements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset

variable (p : ℕ) [Fact p.Prime] (t k : ℕ)

theorem mem_koszulSupport (α : Fin t → ℕ) (i : Fin t) : i ∈ koszulSupport t α ↔ α i = 1 := by
  simp [koszulSupport]

theorem koszulSupport_update_zero (α : Fin t → ℕ) (i : Fin t) :
    koszulSupport t (Function.update α i 0) = (koszulSupport t α).erase i := by
  ext l
  by_cases hl : l = i
  · subst hl; simp [koszulSupport]
  · simp [koszulSupport, Function.update_apply, hl]

theorem sum_eq_card_koszulSupport (α : Fin t → ℕ) (h : ∀ l, α l ≤ 1) : ∑ l, α l = (koszulSupport t α).card := by
  rw [koszulSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h l) with h0 | h0 <;> simp [h0]

theorem koszulSign_eq_sign_koszulSupport (α : Fin t → ℕ) (h : ∀ l, α l ≤ 1) (i : Fin t) :
    koszulSign t α i = koszulSign₂ t (koszulSupport t α) i := by
  unfold koszulSign koszulSign₂
  congr 1
  rw [koszulSupport, Finset.filter_filter, Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h l) with h0 | h0 <;> simp [h0]

theorem koszulDifferential_koszulScalingMap (σ j : ℕ) (x : Finset (Fin t) → KoszulGroupRing p t k) (hx : IsKoszulSubsetFamily p t k σ x)
    (u : Finset (Fin t) → KoszulGroupRing p t k) (hu : ∀ B : Finset (Fin t), B.card ≠ j → u B = 0)
    (hj : j ≤ σ) : KoszulDifferential₂ p t k (KoszulScalingMap p t k x u) = KoszulScalingMap p t k x (KdK p t k u) := by
  obtain ⟨-, hT, hN⟩ := hx
  funext α
  simp only [KoszulDifferential₂, KoszulScalingMap, KdK]
  by_cases h1 : ∀ l, α l ≤ 1
  · rw [if_pos h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : α i = 0
    · rw [if_pos hi, koszulWedgeOperator, if_neg (by rw [mem_koszulSupport]; omega), mul_zero, mul_zero]
    · have hi1 : α i = 1 := by have := h1 i; omega
      have h2 : ∀ l, Function.update α i (α i - 1) l ≤ 1 := by
        intro l; rw [Function.update_apply]; split_ifs <;> [omega; exact h1 l]
      have hS : i ∈ koszulSupport t α := (mem_koszulSupport t α i).2 hi1
      rw [if_neg hi, if_pos h2, koszulWedgeOperator, if_pos hS, koszulSign_eq_sign_koszulSupport t α h1 i]
      simp only [hi1, Nat.sub_self, koszulSupport_update_zero]
      have hk : kc p t k i 0 = KoszulGenerator p t k i := by simp [kc]
      rw [hk]
      by_cases hu0 : u ((koszulSupport t α).erase i) = 0
      · rw [hu0]; ring
      · have hc : ((koszulSupport t α).erase i).card = j := by
          by_contra hc; exact hu0 (hu _ hc)
        have hT' := hT ((koszulSupport t α).erase i) i (by omega) (Finset.notMem_erase i _)
        rw [Finset.insert_erase hS] at hT'
        linear_combination (-((koszulSign₂ t (koszulSupport t α) i : KoszulGroupRing p t k) *
          u ((koszulSupport t α).erase i))) * hT'
  · rw [if_neg h1]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : α i = 0
    · rw [if_pos hi]
    · rw [if_neg hi]
      by_cases h2 : ∀ l, Function.update α i (α i - 1) l ≤ 1
      · rw [if_pos h2]
        have hi2 : α i = 2 := by
          push Not at h1
          obtain ⟨l, hl⟩ := h1
          by_cases hli : l = i
          · subst hli; have := h2 l; simp at this; omega
          · have := h2 l; rw [Function.update_of_ne hli] at this; omega
        have hk : kc p t k i (α i - 1) = KoszulNormElement p t k i := by
          rw [hi2]; simp [kc]
        have hS : i ∈ koszulSupport t (Function.update α i (α i - 1)) := by
          rw [mem_koszulSupport]; simp; omega
        rw [hk]
        by_cases hu0 : u (koszulSupport t (Function.update α i (α i - 1))) = 0
        · rw [hu0]; ring
        · have hc : (koszulSupport t (Function.update α i (α i - 1))).card = j := by
            by_contra hc; exact hu0 (hu _ hc)
          have hN' := hN _ i (by omega) hS
          linear_combination ((koszulSign t α i : KoszulGroupRing p t k) *
            u (koszulSupport t (Function.update α i (α i - 1)))) * hN'
      · rw [if_neg h2, mul_zero]

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
