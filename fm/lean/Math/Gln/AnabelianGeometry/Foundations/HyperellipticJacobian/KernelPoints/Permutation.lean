import Mathlib

noncomputable section

namespace PadicSections
namespace J

universe u

theorem exists_eq_sum_single_of_nonneg {β : Type u} : ∀ (n : ℕ) (E : β →₀ ℤ), 0 ≤ E → E.sum (fun _ m => m) = (n : ℤ) →
    ∃ P : Fin n → β, E = ∑ i, Finsupp.single (P i) 1 := by
  intro n
  induction n with
  | zero =>
    intro E hE hs
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hz : ∀ V ∈ E.support, E V = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => (Finsupp.le_def.1 hE) V)).1
        (by simpa [Finsupp.sum] using hs)
    ext V
    by_cases hV : V ∈ E.support
    · simpa using hz V hV
    · simpa using (Finsupp.notMem_support_iff.1 hV)
  | succ n ih =>
    classical
    intro E hE hs
    have hne : E ≠ 0 := by rintro rfl; simp at hs; omega
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (Finsupp.ext hc)
    have hV1 : 1 ≤ E V := by have := (Finsupp.le_def.1 hE) V; change 0 ≤ E V at this; omega
    obtain ⟨P, hP⟩ := ih (E - Finsupp.single V 1) (by
        rw [Finsupp.le_def]; intro W
        show (0 : ℤ) ≤ E W - Finsupp.single V 1 W
        rw [Finsupp.single_apply]
        by_cases hW : V = W
        · subst hW; rw [if_pos rfl]; omega
        · rw [if_neg hW]; have := (Finsupp.le_def.1 hE) W; change 0 ≤ E W at this; omega)
      (by rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hs]; push_cast; ring)
    refine ⟨Fin.cons V P, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hP]; abel

theorem exists_perm_of_sum_single_eq {β : Type u} {n : ℕ} (X Y : Fin n → β) (hY : Function.Injective Y)
    (h : ∑ i, Finsupp.single (X i) (1 : ℤ) = ∑ i, Finsupp.single (Y i) 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, X (σ i) = Y i := by
  classical
  have hex : ∀ i, ∃ j, X j = Y i := by
    intro i
    by_contra hc
    push Not at hc
    have := congrArg (fun E : β →₀ ℤ => E (Y i)) h
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at this
    rw [Finset.sum_eq_zero (fun j _ => if_neg (hc j)),
      Finset.sum_eq_single i (fun j _ hj => if_neg (fun e => hj (hY e))) (by simp), if_pos rfl] at this
    exact zero_ne_one this
  choose τ hτ using hex
  have hinj : Function.Injective τ := fun i i' e => hY (by rw [← hτ i, ← hτ i', e])
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun i => hτ i⟩

end J
end PadicSections

end
