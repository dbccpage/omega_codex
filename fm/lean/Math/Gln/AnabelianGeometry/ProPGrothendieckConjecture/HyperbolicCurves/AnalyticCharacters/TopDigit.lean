import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
theorem value_at_topDigit_zero_or_one {N q s : ℕ} [NeZero N] (h3 : 3 * q ≤ N) (hs : s < q) {x : ℚ} {j : ZMod N} (hj : j * q = q)
    (h : N * x = 2 * j.val - (j * (1 + q)).val - (j * (1 - q)).val) : (j = s → x = -1) ∧ (j = s + q → x = 0) := by
  have N0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [mul_add, mul_sub, mul_one, hj] at h
  constructor
  · rintro rfl
    obtain ⟨R, hR⟩ : ∃ R, N = q + R := ⟨N - q, by omega⟩
    have e : (s : ZMod N) - q = (s + R : ℕ) := by
      have : ((q + R : ℕ) : ZMod N) = 0 := by rw [← hR, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination -this
    rw [e, ← Nat.cast_add, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h
    refine mul_left_cancel₀ N0 (h.trans ?_)
    rw [hR]
    push_cast
    ring
  · rintro rfl
    rw [add_sub_cancel_right, ← Nat.cast_add, ← Nat.cast_add, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h
    refine mul_left_cancel₀ N0 (h.trans ?_)
    push_cast
    ring
theorem topDigitManyTranslates_holds : TopDigitManyTranslates := by
  classical
  intro p d hp h2
  filter_upwards [eventually_ge_atTop (d + 2)] with k hk _ w hw
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have z : ∀ n, k + 1 ≤ n → (p : ZMod (p ^ (k + 1))) ^ n = 0 := fun n h => by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ h
  have v := fun s (hs : s < p ^ k) j hj => value_at_topDigit_zero_or_one (N := p ^ (k + 1)) (by rw [pow_succ']; exact Nat.mul_le_mul_right _ p3) hs (x := w j) (j := j) hj (by simpa using hw j)
  simp only [Nat.cast_pow] at v
  have fx : ∀ a, (1 + (p : ZMod (p ^ (k + 1))) ^ (a + 1)) * p ^ k = p ^ k := fun a => by rw [add_mul, one_mul, ← pow_add, z (a + 1 + k) (by omega), add_zero]
  choose u hu using fun a => IsNilpotent.isUnit_one_add (⟨k + 1, by rw [← pow_mul]; exact z _ (Nat.le_mul_of_pos_left _ a.succ_pos)⟩ : IsNilpotent ((p : ZMod (p ^ (k + 1))) ^ (a + 1)))
  have lt : ∀ a, a < k → 3 * p ^ a ≤ p ^ k := fun a h => (Nat.mul_le_mul_right _ p3).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right hp.pos h)
  have g3 : ∀ a, 3 ≤ p ^ (a + 1) := fun a => p3.trans (Nat.le_self_pow a.succ_ne_zero p)
  have key : ∀ a b, a + 1 < k → b + 1 < k → w (u a * u b) - w (u b) = if a + b + 2 = k then 1 else 0 := fun a b ha hb => by
    have l1 := lt _ ha
    have l2 := lt _ hb
    have l3 := g3 a
    have l4 := g3 b
    have f2 : (u a * u b : ZMod (p ^ (k + 1))) * p ^ k = p ^ k := by rw [hu, hu, mul_assoc, fx, fx]
    have e : (u a * u b : ZMod (p ^ (k + 1))) = (1 + p ^ (a + 1) + p ^ (b + 1) : ℕ) + p ^ (a + b + 2) := by rw [hu, hu]; push_cast; ring
    rw [(v (1 + p ^ (b + 1)) (by omega) (u b) (hu b ▸ fx b)).1 (by simp [hu])]
    rcases lt_trichotomy (a + b + 2) k with c | c | c
    · have l5 := lt _ c
      have : p ^ (a + b + 2) = p ^ (a + 1) * p ^ (b + 1) := by ring
      rw [if_neg c.ne, (v (1 + p ^ (a + 1) + p ^ (b + 1) + p ^ (a + b + 2)) (by nlinarith) _ f2).1 (by rw [e]; push_cast; rfl), sub_self]
    · rw [if_pos c, (v (1 + p ^ (a + 1) + p ^ (b + 1)) (by omega) _ f2).2 (by rw [e, c])]
      norm_num
    · rw [if_neg c.ne', (v (1 + p ^ (a + 1) + p ^ (b + 1)) (by omega) _ f2).1 (by rw [e, z _ c, add_zero]), sub_self]
  have e : (Matrix.of fun (a : Fin (d + 1)) (i : (ZMod (p ^ (k + 1)))ˣ) => (if i = u a then (1 : ℚ) else 0) - if i = 1 then 1 else 0) * (Matrix.of fun i j : (ZMod (p ^ (k + 1)))ˣ => w (i.1 * j.1)) *
      (Matrix.of fun (j : (ZMod (p ^ (k + 1)))ˣ) (b : Fin (d + 1)) => if j = u (k - 2 - b) then (1 : ℚ) else 0) = (1 : Matrix _ _ ℚ) := by
    ext a b
    have := key a (k - 2 - b) (by omega) (by omega)
    simp only [Matrix.mul_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Units.val_one, Matrix.one_apply]
    exact this.trans (if_congr (by rw [Fin.ext_iff]; omega) rfl rfl)
  have := congrArg Matrix.rank e
  rw [Matrix.rank_one, Fintype.card_fin] at this
  exact Nat.lt_of_succ_le (this.ge.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
end ProPGrothendieck.HyperbolicCurves
