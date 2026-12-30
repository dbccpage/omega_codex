import Mathlib

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

def deltaDifference (e e' : E) : E → ℤ_[p] := fun k => (if k = e then 1 else 0) - (if k = e' then 1 else 0)

theorem sum_dd_eq_zero (e e' : E) : ∑ k, deltaDifference p e e' k = 0 := by
  simp [deltaDifference, Finset.sum_sub_distrib]

theorem exists_pair_mem_of_sum_eq_zero (φ : E → I) (hφ : Function.Surjective φ) (S : Set ((I → ℤ_[p]) × (E → ℤ_[p])))
    (a b : E → ℤ_[p]) (h1 : ∀ u w, (u, w) ∈ S → ∑ i, u i = 0)
    (h2 : ∀ u w, (u, w) ∈ S → ∀ e, w e = a e * u (φ e) ∧ u (φ e) = b e * w e)
    (h3 : ∀ w : E → ℤ_[p], ∑ e, w e = 0 → ∃ u, (u, w) ∈ S) :
    ∀ r : I → ℤ_[p], ∑ i, r i = 0 → ∃ w, (r, w) ∈ S := by
  intro r hr
  have hdet : ∀ u u' w, (u, w) ∈ S → (u', w) ∈ S → u = u' := by
    intro u u' w hu hu'
    funext i
    obtain ⟨e, rfl⟩ := hφ i
    rw [(h2 _ _ hu e).2, (h2 _ _ hu' e).2]
  by_cases hE : ∃ e e' : E, e ≠ e'
  ·
    have hab : ∀ e, a e * b e = 1 := by
      intro e
      obtain ⟨e1, e2, h12⟩ := hE
      obtain ⟨e', he'⟩ : ∃ e', e' ≠ e := by
        by_cases h : e1 = e
        · exact ⟨e2, fun h' => h12 (h.trans h'.symm)⟩
        · exact ⟨e1, h⟩
      obtain ⟨u, hu⟩ := h3 _ (sum_dd_eq_zero p e e')
      have ha := (h2 _ _ hu e).1
      have hb := (h2 _ _ hu e).2
      simp only [deltaDifference, ↓reduceIte, if_neg (Ne.symm he'), sub_zero] at ha hb
      rw [hb, mul_one] at ha
      exact ha.symm
    have hinj : Function.Injective φ := by
      intro e e' hee
      by_contra hne
      by_cases h3e : ∃ e'' : E, e'' ≠ e ∧ e'' ≠ e'
      · obtain ⟨e'', h1e, h2e⟩ := h3e
        obtain ⟨u, hu⟩ := h3 _ (sum_dd_eq_zero p e e'')
        have hb := (h2 _ _ hu e).2
        have hb' := (h2 _ _ hu e').2
        simp only [deltaDifference, ↓reduceIte, if_neg (Ne.symm h1e), sub_zero, mul_one] at hb
        simp only [deltaDifference, if_neg (Ne.symm hne), if_neg (Ne.symm h2e), sub_zero, mul_zero] at hb'
        rw [hee] at hb
        have := hab e
        rw [← hb, hb', mul_zero] at this
        exact zero_ne_one this
      · push Not at h3e
        obtain ⟨u, hu⟩ := h3 _ (sum_dd_eq_zero p e e')
        have hs := h1 _ _ hu
        have hall : ∀ i, i = φ e := by
          intro i
          obtain ⟨k, rfl⟩ := hφ i
          by_cases hk : k = e
          · rw [hk]
          · rw [h3e k hk, hee]
        have hs' : ∑ i, u i = u (φ e) := by
          rw [Finset.sum_eq_single (φ e)]
          · intro i _ hi; exact absurd (hall i) hi
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs'] at hs
        have hb := (h2 _ _ hu e).2
        simp only [deltaDifference, ↓reduceIte, if_neg hne, sub_zero, mul_one] at hb
        have := hab e
        rw [← hb, hs, mul_zero] at this
        exact zero_ne_one this
    have hbij : Function.Bijective φ := ⟨hinj, hφ⟩
    have hbc : ∀ e e', b e = b e' := by
      intro e e'
      by_cases hne : e = e'
      · rw [hne]
      obtain ⟨u, hu⟩ := h3 _ (sum_dd_eq_zero p e e')
      have hs := h1 _ _ hu
      rw [← hbij.sum_comp] at hs
      have hu' : ∀ k, u (φ k) = b k * deltaDifference p e e' k := fun k => (h2 _ _ hu k).2
      simp only [hu', deltaDifference, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
      exact sub_eq_zero.1 hs
    obtain ⟨e0, -, -⟩ := hE
    set w : E → ℤ_[p] := fun e => a e * r (φ e)
    have hw : ∑ e, w e = 0 := by
      have : ∀ e, w e = a e0 * r (φ e) := by
        intro e
        show a e * r (φ e) = _
        have h1' := hab e
        have h2' := hab e0
        rw [hbc e e0] at h1'
        have : a e = a e0 := by
            calc a e = a e * (a e0 * b e0) := by rw [h2', mul_one]
            _ = a e0 * (a e * b e0) := by ring
            _ = a e0 := by rw [h1', mul_one]
        rw [this]
      simp only [this, ← Finset.mul_sum]
      rw [hbij.sum_comp (fun i => r i), hr, mul_zero]
    obtain ⟨u, hu⟩ := h3 w hw
    refine ⟨w, ?_⟩
    have : u = r := by
      funext i
      obtain ⟨e, rfl⟩ := hφ i
      rw [(h2 _ _ hu e).2]
      show b e * (a e * r (φ e)) = r (φ e)
      rw [← mul_assoc, mul_comm (b e), hab e, one_mul]
    rwa [this] at hu
  · push Not at hE
    obtain ⟨u, hu⟩ := h3 0 (by simp)
    refine ⟨0, ?_⟩
    have : u = r := by
      funext i
      obtain ⟨e, rfl⟩ := hφ i
      have hall : ∀ j, j = φ e := by
        intro j
        obtain ⟨k, rfl⟩ := hφ j
        rw [hE k e]
      have hr' : r (φ e) = 0 := by
        rw [Finset.sum_eq_single (φ e)] at hr
        · exact hr
        · intro j _ hj; exact absurd (hall j) hj
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [(h2 _ _ hu e).2, hr']
      simp
    rwa [this] at hu

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
