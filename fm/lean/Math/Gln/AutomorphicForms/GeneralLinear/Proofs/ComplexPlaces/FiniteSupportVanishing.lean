import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

open Polynomial

namespace GeneralLinearForms.Proofs₂.ComplexPlaceBalance

theorem card_roots (f : ℕ) (hf : 0 < f) (a : ℂ) (ha : a ≠ 0) (S : Finset ℂ) (hS : ∀ z : ℂ, z ^ f = a → z ∈ S) :
    (S.filter fun z => z ^ f = a).card = f := by
  classical
  have h1 : (S.filter fun z => z ^ f = a) = (nthRoots f a).toFinset := by
    ext z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_nthRoots hf]
    exact ⟨fun h => h.2, fun h => ⟨hS z h, h⟩⟩
  have hp := Complex.isPrimitiveRoot_exp f hf.ne'
  rw [h1, Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup ha), hp.card_nthRoots]
  rw [if_pos (IsAlgClosed.exists_pow_nat_eq a hf)]

theorem sum_count (f : ℕ) (hf : 0 < f) (S : Finset ℂ) (M : Multiset ℂ) : (0 : ℂ) ∉ M → (∀ z : ℂ, z ^ f ∈ M → z ∈ S) →
    ∑ z ∈ S, M.count (z ^ f) = f * M.card := by
  classical
  induction M using Multiset.induction_on with
  | empty => intro _ _; simp
  | cons a M ih =>
    intro h0 hS
    have ha : a ≠ 0 := fun h => h0 (by simp [h])
    have h0' : (0 : ℂ) ∉ M := fun h => h0 (Multiset.mem_cons_of_mem h)
    have := ih h0' (fun z hz => hS z (Multiset.mem_cons_of_mem hz))
    have hc := card_roots f hf a ha S (fun z hz => hS z (by simp [hz]))
    simp only [Multiset.count_cons, Finset.sum_add_distrib, this, Multiset.card_cons]
    rw [Finset.sum_boole, hc]
    simp [mul_add]

theorem esc (S : Finset ℂ) (z : ℂ) (hz : z ≠ 0) (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) : ∃ n : ℕ, z * (r : ℂ) ^ n ∉ S := by
  have hinj : Function.Injective fun n : ℕ => z * (r : ℂ) ^ n := by
    intro m n h
    have h2 : ((r ^ m : ℝ) : ℂ) = ((r ^ n : ℝ) : ℂ) := by
      push_cast; exact mul_left_cancel₀ hz h
    exact pow_right_injective₀ hr hr1 (Complex.ofReal_injective h2)
  obtain ⟨a, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset S
  exact ⟨n, hn⟩

theorem eq_zero_of_finite_support_of_div_le (G : ℂ → ℤ) (S : Finset ℂ) (hS : ∀ z, G z ≠ 0 → z ∈ S) (Q : ℝ) (hQ : 1 < Q)
    (h : ∀ z : ℂ, z ≠ 0 → G (z / Q) ≤ G z) : ∀ z : ℂ, z ≠ 0 → G z = 0 := by
  intro z hz
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  have hup : ∀ n : ℕ, G z ≤ G (z * (Q : ℂ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (z * (Q : ℂ) ^ (n + 1)) (mul_ne_zero hz (pow_ne_zero _ hQ0))
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hQ0] at this
      rw [pow_succ, ← mul_assoc]
      exact ih.trans this
  have hdn : ∀ n : ℕ, G (z * ((Q⁻¹ : ℝ) : ℂ) ^ n) ≤ G z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hq : ((Q⁻¹ : ℝ) : ℂ) ≠ 0 := by push_cast; exact inv_ne_zero hQ0
      have := h (z * ((Q⁻¹ : ℝ) : ℂ) ^ n) (mul_ne_zero hz (pow_ne_zero _ hq))
      rw [pow_succ, ← mul_assoc]
      have e : z * ((Q⁻¹ : ℝ) : ℂ) ^ n * ((Q⁻¹ : ℝ) : ℂ) = z * ((Q⁻¹ : ℝ) : ℂ) ^ n / Q := by
        push_cast; rw [div_eq_mul_inv]
      rw [e]
      exact this.trans ih
  obtain ⟨n, hn⟩ := esc S z hz Q (by linarith) hQ.ne'
  obtain ⟨m, hm⟩ := esc S z hz Q⁻¹ (inv_pos.2 (by linarith)) (by
    intro e; rw [inv_eq_one] at e; exact hQ.ne' e)
  have h1 : G (z * (Q : ℂ) ^ n) = 0 := by by_contra c; exact hn (hS _ c)
  have h2 : G (z * ((Q⁻¹ : ℝ) : ℂ) ^ m) = 0 := by by_contra c; exact hm (hS _ c)
  have := hup n; have := hdn m
  omega

end GeneralLinearForms.Proofs₂.ComplexPlaceBalance
