import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Polynomial

namespace GeneralLinearForms.Proofs₂.SatakeMultisetEvaluation

theorem ev {ι : Type} (s : Finset ι) (x a : ι → ℂ) (h : ∀ k : ℕ, ∑ i ∈ s, x i ^ k * a i = 0) (p : ℂ[X]) :
    ∑ t ∈ s, p.eval (x t) * a t = 0 := by
  simp_rw [eval_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [mul_assoc, ← Finset.mul_sum, h k, mul_zero]

theorem p1 (ι : Type) (s : Finset ι) (x a : ι → ℂ) (hx : Set.InjOn x s)
    (h : ∀ k : ℕ, ∑ i ∈ s, x i ^ k * a i = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  intro i hi
  have h0 := ev s x a h (∏ t ∈ s.erase i, (X - C (x t)))
  rw [Finset.sum_eq_single i] at h0
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · exfalso
      rw [eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨t, ht, h2⟩ := h1
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at h2
      exact (Finset.mem_erase.1 ht).1 (hx (Finset.mem_erase.1 ht).2 hi h2.symm)
    · exact h1
  · intro t ht hti
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hti, ht⟩) (by simp), zero_mul]
  · intro h1; exact absurd hi h1

theorem cnt (a : Multiset ℂ) (s : Finset ℂ) (hs : a.toFinset ⊆ s) (f : ℂ → ℂ) :
    (a.map f).sum = ∑ z ∈ s, (a.count z : ℂ) * f z := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset hs
  intro z _ hz
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hz)]
  simp

theorem p2 (a b : Multiset ℂ) (h0 : 0 ∉ a + b)
    (h : ∀ j : ℕ, 0 < j → (a.map (· ^ j)).sum = (b.map (· ^ j)).sum) : a = b := by
  have ha : a.toFinset ⊆ (a + b).toFinset := by intro z; simp; tauto
  have hb : b.toFinset ⊆ (a + b).toFinset := by intro z; simp; tauto
  have key := p1 ℂ (a + b).toFinset id (fun z => z * ((a.count z : ℂ) - (b.count z : ℂ)))
    (Set.injOn_id _) (by
      intro k
      have := h (k + 1) (Nat.succ_pos k)
      rw [cnt a _ ha, cnt b _ hb, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro z _
      simp only [id]
      ring)
  ext z
  by_cases hz : z ∈ a + b
  · have h1 := key z (by simpa using hz)
    have hz0 : z ≠ 0 := by rintro rfl; exact h0 hz
    have h2 := (mul_eq_zero.1 h1).resolve_left hz0
    exact_mod_cast sub_eq_zero.1 h2
  · rw [Multiset.mem_add, not_or] at hz
    rw [Multiset.count_eq_zero_of_notMem hz.1, Multiset.count_eq_zero_of_notMem hz.2]

theorem main : GeneralLinearForms.EisensteinSums.VandermondeMomentUniqueness := ⟨p1, p2⟩

end GeneralLinearForms.Proofs₂.SatakeMultisetEvaluation
