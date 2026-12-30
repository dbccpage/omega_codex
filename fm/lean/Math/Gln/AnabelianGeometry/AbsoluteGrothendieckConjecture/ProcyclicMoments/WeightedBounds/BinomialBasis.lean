import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sum_neg_one_pow_choose_mul_choose (a b N : ℕ) (ha : a < N) :
    ∑ k ∈ Finset.range N, ((-1 : ℤ) ^ (k - b) * (k.choose b : ℤ)) * (a.choose k : ℤ) =
      if a = b then 1 else 0 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show a + 1 ≤ N by omega))]
  swap
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]; simp
  by_cases hb : b ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le b) (by omega : b ≤ b + d + 1)]
    have h0 : ∑ k ∈ Finset.Ico 0 b, ((-1 : ℤ) ^ (k - b) * (k.choose b : ℤ)) * ((b + d).choose k : ℤ)
        = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [Nat.choose_eq_zero_of_lt hk.2]; simp
    rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, show b + d + 1 - b = d + 1 by omega]
    have h2 : ∀ i ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ (b + i - b) * ((b + i).choose b : ℤ)) * ((b + d).choose (b + i) : ℤ) =
          ((b + d).choose b : ℤ) * ((-1 : ℤ) ^ i * (d.choose i : ℤ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hc := Nat.choose_mul (n := b + d) (k := b + i) (s := b) (by omega)
      rw [show b + d - b = d by omega, show b + i - b = i by omega] at hc
      have hc' : ((b + i).choose b : ℤ) * ((b + d).choose (b + i) : ℤ) =
          ((b + d).choose b : ℤ) * (d.choose i : ℤ) := by
        rw [mul_comm]; exact_mod_cast hc
      rw [show b + i - b = i by omega]
      linear_combination ((-1 : ℤ) ^ i) * hc'
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd, if_neg (by omega)]; simp
  · push Not at hb
    rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : k < b)]; simp

theorem ap_lt (e : ℕ) (x : ℤ_[p]) : ap p e x < p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.val_lt _

theorem binomial_basis_holds : LevelBasesIntegralChange p := by
  constructor
  · intro e k x
    have ha := ap_lt p e x
    rw [Finset.sum_eq_single (ap p e x)]
    · simp [del, levelBinomialFunction]
    · intro b _ hb; simp [del, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · intro e b x
    have h2 : ((∑ k ∈ Finset.range (p ^ e),
        ((-1 : ℤ) ^ (k - b) * (k.choose b : ℤ)) * ((ap p e x).choose k : ℤ) : ℤ) : ℂ_[p]) =
        ((if ap p e x = b then 1 else 0 : ℤ) : ℂ_[p]) := by
      rw [sum_neg_one_pow_choose_mul_choose _ _ _ (ap_lt p e x)]
    push_cast at h2
    simp only [levelBinomialFunction, del]
    push_cast
    exact h2.symm

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
