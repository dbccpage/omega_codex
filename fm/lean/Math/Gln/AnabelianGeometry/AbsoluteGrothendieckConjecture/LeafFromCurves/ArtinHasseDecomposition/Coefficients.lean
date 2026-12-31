import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.LogSeries

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K]

theorem b5_L_zero {m : ℕ} (hm : m ≠ 0) : b5_L p (0 : K) m = 0 := by
  ext N
  rw [b5_L_coeff 0 hm, map_zero]
  split_ifs with h1 h2
  · rw [zero_pow (by rw [h2]; exact pow_ne_zero _ hp.out.ne_zero), zero_div]
  · rfl
  · rfl

theorem b5_exps {n m i : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hd : m ∣ n * p ^ i)
    (hk : n * p ^ i / m = p ^ Nat.log p (n * p ^ i / m)) :
    ∃ l ∈ Finset.range (i + 1), m = n * p ^ l := by
  set k := Nat.log p (n * p ^ i / m)
  have hp2 : 2 ≤ p := hp.out.two_le
  have e : m * p ^ k = n * p ^ i := by rw [← hk, Nat.mul_div_cancel' hd]
  rcases le_or_gt k i with hki | hki
  · refine ⟨i - k, Finset.mem_range.2 (by omega), ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k)
    rw [e, mul_assoc, ← pow_add, Nat.sub_add_cancel hki]
  · exfalso
    have e2 : m * p ^ (k - i) = n := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos i)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hki.le, e]
    have h3 : p ≤ p ^ (k - i) := Nat.le_self_pow (by omega) p
    have h4 : m * 2 ≤ m * p ^ (k - i) := Nat.mul_le_mul_left m (hp2.trans h3)
    omega

theorem b5_L_at {n l i : ℕ} (hn : 1 ≤ n) (hl : l ≤ i) (y : K) :
    coeff (n * p ^ i) (b5_L p y (n * p ^ l)) = y ^ (p ^ (i - l)) / (p : K) ^ (i - l) := by
  have hm : n * p ^ l ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.out.ne_zero)
  have hq : n * p ^ i / (n * p ^ l) = p ^ (i - l) := by
    rw [show n * p ^ i = n * p ^ l * p ^ (i - l) by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hl]]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)
  have hlog : Nat.log p (p ^ (i - l)) = i - l := Nat.log_pow hp.out.one_lt _
  rw [b5_L_coeff y hm, if_pos (Nat.mul_dvd_mul_left n (Nat.pow_dvd_pow p hl)),
    hq, hlog, if_pos rfl]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
