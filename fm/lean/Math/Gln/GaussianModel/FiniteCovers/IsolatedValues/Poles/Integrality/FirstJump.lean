import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Sweeps

namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E]

theorem Integers.long_or_low (C : ℕ) {N : ℕ} (pos : 0 < N) {c₁ : ℝ} (h : 0 ≤ c₁) : ∃ c₂ ≥ c₁, ∀ s ≥ (1 : ℝ), ∀ t : ℕ,
    ∃ c ∈ Icc c₁ c₂, (N * t : ℕ) ≤ exp (c * s) ∨ exp (c * s) ^ C * log (N * t : ℕ) ≤ t := by
  have le : c₁ ≤ c₁ + (4 * N + 2 * C * c₁) := le_add_of_nonneg_right (by positivity)
  refine ⟨_, le, fun s one t => ?_⟩
  obtain l | l := le_or_gt ((N * t : ℕ) : ℝ) (exp ((c₁ + (4 * N + 2 * C * c₁)) * s))
  · exact ⟨_, ⟨le, le_rfl⟩, .inl l⟩
  have p := (exp_pos _).trans l
  have big := (lt_log_iff_exp_lt p).2 l
  have y0 := log_natCast_nonneg (N * t)
  set y := log (N * t : ℕ)
  refine ⟨c₁, ⟨le_rfl, le⟩, .inr (le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (by positivity))⟩
  calc _ = 2 * N * (y / 2) * exp (c₁ * s) ^ C := by ring
    _ ≤ exp (2 * N) * exp (y / 2) * exp (c₁ * s) ^ C := by gcongr ?_ * ?_ * _ <;> exact le_trans (by simp) (add_one_le_exp _)
    _ ≤ exp y := by rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; nlinarith [N.cast_nonneg (α := ℝ)]
    _ = _ := by rw [exp_log p, Nat.cast_mul]

open Integers

theorem Setting.Over.firstJumpProperty_height (h : S.Over E) : FirstJumpProperty S.values (height E) := by
  obtain ⟨C, jump⟩ := exists_jump E
  have two : (2 : ℝ) ≤ S.C := mod_cast S.rules.two_le
  obtain ⟨b, Cb, big⟩ := exists_ge_ge S.C (2 * S.C ^ 2 * (C + 12))
  have hb := S.rules.two_le.trans Cb
  have b2 : (2 : ℝ) ≤ b := mod_cast hb
  have b8 : (b : ℝ) ≤ b ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨c₂, c12, alt⟩ := long_or_low S.C (N := C + 12) (by omega) (c₁ := 2 * b ^ 8) (by positivity)
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ : ∃ K : ℝ, C ≤ K ∧ 8 * S.C ≤ K ∧ b ^ S.C ≤ K ∧ S.C * S.a * (9 * c₂) ≤ K ∧ S.C * S.a ≤ K ∧ 6 * b ^ 8 ≤ K := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨10 * (K + 1), by linarith, S.C * c₂, fun H HK s ⟨s1, sH⟩ T all => ?_⟩
  have K0 : 16 ≤ K := by linarith
  have H1 := s1.trans sH
  obtain ⟨t, t1, t2⟩ : ∃ t : ℕ, t ≤ (K + 1) * H ∧ K * H ≤ t :=
    ⟨⌊(K + 1) * H⌋₊, Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one ((K + 1) * H)]⟩
  have Kt : K ≤ t := (le_mul_of_one_le_right (by positivity) H1).trans t2
  have t0 : 16 ≤ t := by exact_mod_cast K0.trans Kt
  obtain ⟨c, ⟨c1, c2⟩, alt⟩ := alt s s1 t
  have tn : 12 * t ≤ (C + 12) * t := by gcongr; omega
  have Cn : C * t ≤ (C + 12) * t := by gcongr; omega
  have bn : 2 * S.C ^ 2 * ((C + 12) * t) ≤ b * t := by rw [← mul_assoc]; gcongr
  generalize (C + 12) * t = n at *
  have tn' : (12 : ℝ) * t ≤ n := mod_cast tn
  obtain ⟨u1, u2⟩ := log_two_pow t
  have hs : 0 < 2 * s := by linarith
  have bounds {c : ℝ} (l : 2 * b ^ 8 ≤ c) : b ≤ exp (c * s) ∧ (2 * s)⁻¹ ≤ exp (c * s) ∧ exp (b ^ 8 * (2 * s)) ≤ exp (c * s) := by
    have : b ≤ exp (c * s) := by nlinarith only [add_one_le_exp (c * s), l, b8, b2, s1]
    exact ⟨this, (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith), exp_le_exp.2 (by nlinarith only [l, s1])⟩
  have level {c} (l : c ≤ 9 * c₂) : S.C * S.a * (c * s) ≤ n := calc
    _ ≤ S.C * S.a * (9 * c₂ * s) := by gcongr
    _ ≤ K * H := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by linarith
  obtain ⟨q1, q2, q3⟩ := bounds le_rfl
  have strong := S.rules.lemma71 (k := .lead (2 ^ t)) (n := n) (c := .regular hb hs) Cb (by rify; linarith) (Comb.regular_bounded_pow hb hs q1 q2 q3)
    (by rw [log_pow, log_exp, ← mul_assoc _ _ s]; exact level (by push_cast; linarith)) (by rw [ReadingData.cap_word]; linarith)
    (full_lead (by linarith) (by linarith))
  have eta : toleranceBound b * (ReadingData.lead (2 ^ t)).cap ∈ Icc (2 + H) t := by
    rw [ReadingData.cap_word]; constructor
    · rw [toleranceBound, le_inv_mul_iff₀ (by positivity)]; nlinarith only [u1, t2, k6, H1, b8, b2]
    · exact (mul_le_of_le_one_left (by linarith) (by linarith [tolerance_le_half hb])).trans u2
  obtain ⟨q1, q2, q3⟩ := bounds c1
  refine (S.isolated_one hb hs ?_ (tame_lead (by linarith)) (le_trans ?_ strong) Cb (le_trans (by rify; linarith) n.lt_two_pow_self.le) q1 q2 q3
    (by rw [log_exp]; exact level (by linarith))
    (.inr (alt.imp_right fun l => ReadingData.isLong_lead (one_le_pow₀ (by linarith)) l (by omega))) T fun p m => ?_).trans ?_
  · rw [ReadingData.cap_word]; constructor <;> linarith
  · rw [ReadingData.cap_word, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
    rify at bn; nlinarith only [bn, u1, b2]
  · obtain ⟨low, ⟨g, v, g1, g2⟩, few⟩ := all p m
    obtain ⟨u, size, small, audible, silent⟩ := jump t (by rify; linarith) g (h.mem v) ⟨by linarith, by nlinarith only [g2, t2, K0, H1]⟩ n Cn
    obtain ⟨good, z, conj, rfl⟩ := S.mem_values.1 v
    have fin : {q : Nat.Primes | log q ≤ log p - s ∧ ∃ g ∈ S.values q, H < height E g}.Finite := (finite_log_le _).subset fun _ m => m.1
    refine ⟨good, z, Local.isPower_of_isConj conj, ?_⟩
    rw [pos_of_isConj conj]
    refine ⟨by linarith [mul_le_mul k5 low (log_prime_pos p).le (by linarith)], .times (2 ^ t) u, by simp, small,
      .inr (alt.imp_right fun l => Push.isLong_times l (by omega) size), audible _ (by linarith [eta.1]), fin.toFinset, .inr ?_,
      fun q out r g v => silent g (h.mem v) _ ⟨le_trans ?_ eta.1, eta.2⟩⟩
    · rw [← ncard_eq_toFinset_card _ fin]; linarith [exp_pos (log p / 2)]
    · by_contra! l
      exact out (fin.mem_toFinset.2 ⟨by linarith [r.1], g, v, by linarith⟩)
  · rw [← exp_nat_mul, mul_assoc]; gcongr

end FiniteCoverTheory.Isolation
