import Mathlib

namespace GeneralLinearForms.Proofs₂.L_b15

lemma sum_count (a : Multiset ℝ) (s : Finset ℝ) (hs : a.toFinset ⊆ s) (f : ℝ → ℝ) :
    (a.map f).sum = ∑ x ∈ s, (a.count x : ℝ) * f x := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset hs
  intro x _ hx
  rw [Multiset.mem_toFinset] at hx
  rw [Multiset.count_eq_zero.2 hx]
  simp

lemma multiset_eq_of_pow_sum (a b : Multiset ℝ) (h : ∀ i : ℕ, (a.map (· ^ i)).sum = (b.map (· ^ i)).sum) :
    a = b := by
  classical
  set s := (a + b).toFinset
  have hli : LinearIndependent ℝ (fun x : ℝ => ((powersHom ℝ x : Multiplicative ℕ →* ℝ) : Multiplicative ℕ → ℝ)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℝ).comp _ (powersHom ℝ).injective
  rw [linearIndependent_iff'] at hli
  have has : a.toFinset ⊆ s := fun x hx => by
    rw [Multiset.mem_toFinset] at hx ⊢; exact Multiset.mem_add.2 (Or.inl hx)
  have hbs : b.toFinset ⊆ s := fun x hx => by
    rw [Multiset.mem_toFinset] at hx ⊢; exact Multiset.mem_add.2 (Or.inr hx)
  have key := hli s (fun x => (a.count x : ℝ) - b.count x) (by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, powersHom_apply]
    have e := h (Multiplicative.toAdd n)
    rw [sum_count a s has, sum_count b s hbs] at e
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith)
  ext x
  by_cases hx : x ∈ s
  · have := key x hx
    exact_mod_cast sub_eq_zero.1 this
  · rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at hx
    rw [Multiset.count_eq_zero.2 hx.1, Multiset.count_eq_zero.2 hx.2]

end GeneralLinearForms.Proofs₂.L_b15
