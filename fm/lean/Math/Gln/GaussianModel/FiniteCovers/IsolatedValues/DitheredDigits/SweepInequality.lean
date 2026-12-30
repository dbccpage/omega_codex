import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.RangeInequality
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.LongSweepGate

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Set Real Filter Blocks

theorem isSweptSet_long {t m n : ℕ} {a e : ℝ} {s : Fin m → ℝ} (p : 0 < a) (h : ∀ l, |s l - a * (2 ^ t) ^ l.1| ≤ e) (top : 2 ^ (n + 1) ≤ a * (2 ^ t) ^ m) :
    IsSweptSet (range (Push.long t s).u) (m * (2 ^ t * e) + a) n := fun x mem => by
  have lt : ⌈x / a⌉₊ - 1 < (2 ^ t) ^ m := by
    have : ⌈x / a⌉₊ ≤ (2 ^ t) ^ m := Nat.ceil_le.2 (by rw [div_le_iff₀' p]; push_cast; exact mem.2.trans top)
    have : 0 < (2 ^ t) ^ m := by positivity
    omega
  have near : |(⌈x / a⌉₊ - 1 : ℕ) - x / a| ≤ 1 := by
    have x0 := div_nonneg mem.1 p.le
    have : (⌈x / a⌉₊ : ℝ) ≤ (⌈x / a⌉₊ - 1 : ℕ) + 1 ∧ ((⌈x / a⌉₊ - 1 : ℕ) : ℝ) ≤ ⌈x / a⌉₊ := by norm_cast; omega
    rw [abs_le]; constructor <;> linarith [Nat.le_ceil (x / a), Nat.ceil_lt_add_one x0]
  obtain ⟨y, hy⟩ := finFunctionFinEquiv.surjective ⟨_, lt⟩
  rw [show ⌈x / a⌉₊ - 1 = _ from (congrArg Fin.val hy).symm.trans (finFunctionFinEquiv_apply y)] at near
  refine ⟨∑ l, (y l : ℕ) * s l, ⟨y, rfl⟩, (abs_sub_le _ (∑ l, (y l : ℕ) * (a * (2 ^ t) ^ l.1)) _).trans (add_le_add ?_ ?_)⟩
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ t * e) fun l _ => ?_).trans (by simp))
    rw [← mul_sub, abs_mul, Nat.abs_cast]; gcongr; exacts [by exact_mod_cast (y l).2.le, h l]
  · rw [← div_le_one p, ← abs_of_pos p, ← abs_div, abs_of_pos p, sub_div, Finset.sum_div]
    convert near using 3; push_cast; congr! 1; field_simp

theorem entropy_long {ι : Type} [Fintype ι] (t : ℕ) (s : ι → ℝ) : (Push.long t s).entropy = Fintype.card ι * t * log 2 := by
  rw [Push.entropy, ← Nat.card_eq_fintype_card, show Nat.card (Push.long t s).κ = Nat.card (ι → Fin (2 ^ t)) from rfl, Nat.card_fun]; simp [mul_assoc]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

set_option maxHeartbeats 600000 in
theorem exists_slides_long : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n n₀ t r₁ r₂ : ℕ⦄ ⦃B : Blocks n⦄ (M : Model S.G (Box S.D n)) ⦃Q δ : ℝ⦄
    ⦃s : Fin ((n - n₀) / t + 2) → ℝ⦄, 100 ≤ c.b → c.Bounded Q → C ≤ Q → k.cap ∈ Ioc 0 (n₀ : ℝ) → k.Tame n → k.IsLong n (Q ^ C) → n ≤ Q * k.cap → 1 ≤ log n →
    Q ^ C * log n ≤ t → Q ^ C * t ≤ k.cap → B.IsRange Q Q r₁ r₂ n₀ n → (∀ l, |s l - 2 ^ (n₀ + l * t) / 2 ^ t| ≤ 2 ^ (n₀ / 2 : ℝ)) →
    FewDeviatingPrimes P.toLocal S.f k (δ * k.cap) (range (Push.long t s).u) Q C → Slides S M c k B r₁ r₂ (C * (√δ + c.b / Q)) := by
  obtain ⟨C, marks, tests⟩ := (S.representation_mark_bound.and S.isBoundedTestFunction_test).exists
  obtain ⟨K, falls⟩ := (eventually_fall S C).exists
  obtain ⟨A, big⟩ : ∃ A, K * C + C * S.a * K + K + 10 * S.D + 420 ≤ A := ⟨_, le_rfl⟩
  use A
  intro c k n n₀ t r₁ r₂ B M₀ Q δ
  obtain ⟨m, hm⟩ : ∃ m, (n - n₀) / t + 2 = m := ⟨_, rfl⟩
  rw [hm]
  rintro s hb bounded AQ cap tame long short ln words many R near quiet M₁ F Λ i rfl Λ1
  obtain ⟨M, rfl⟩ := M₁.exists_extend (A := B.State S.D × (Push.long t s).κ) .fst
  have const (j : ℕ) (l : j ≤ A := by omega) : j ≤ Q := (Nat.cast_le.2 l).trans AQ
  have q : 8 ≤ Q := const 8
  have q1 : 1 ≤ Q := by linarith
  have pw {i j : ℕ} (l : i ≤ j) : Q ^ i ≤ Q ^ j := pow_le_pow_right₀ q1 l
  have self {j} (m : j ∈ Icc 2 K) : Q ≤ Q ^ j := le_self_pow₀ q1 (by have := m.1; omega)
  have power {j} (m : j ∈ Icc 2 K) : (Q ^ j) ^ C ≤ Q ^ A := by rw [← pow_mul]; exact pw ((Nat.mul_le_mul_right C m.2).trans (by omega))
  have QA : Q ≤ Q ^ A := le_self_pow₀ q1 (by omega)
  have At : Q ^ A ≤ t := (le_mul_of_one_le_right (by positivity) ln).trans words
  have t1 : 1 ≤ t := Nat.one_le_cast.1 (q1.trans (QA.trans At))
  have t8 : 8 * t ≤ n₀ := by rify; exact le_trans (by gcongr; linarith) (many.trans cap.2)
  have le := R.le.1
  obtain ⟨lo, hi⟩ : n + t < n₀ + m * t ∧ n₀ + m * t ≤ n + 2 * t := by
    have := Nat.div_add_mod' (n - n₀) t; have := Nat.mod_lt (n - n₀) t1
    rw [← hm, add_mul]; omega
  have mt : m ≤ m * t := Nat.le_mul_of_pos_right m t1
  have m0 : 0 < m := hm ▸ Nat.succ_pos _
  have cap0 := cap.1
  have U := cap0.trans_le (cap_le_bits cap0)
  have An : Q ^ A ≤ 2 ^ t := At.trans (by exact_mod_cast t.lt_two_pow_self.le)
  have level := An.trans (pow_le_pow_right₀ one_le_two (show t ≤ n by omega))
  have bits : (Push.long t s).entropy / log 2 = m * t := by rw [entropy_long, mul_div_cancel_right₀ _ (by positivity), Fintype.card_fin]
  have total : m * t ≤ Q * k.cap := le_trans (by norm_cast; omega) short
  have sweep := isSweptSet_long (n := n) (t := t) (s := s) (a := 2 ^ n₀ / 2 ^ t) (by positivity) (fun l => le_of_eq_of_le (by congr 2; ring) (near l))
    (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← pow_mul', ← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  have fine : ((m * (2 ^ t * 2 ^ (n₀ / 2 : ℝ)) + 2 ^ n₀ / 2 ^ t) * Q ^ K + 1) * Q ^ 11 ≤ 2 ^ n₀ := by
    have nt : (n : ℝ) ≤ 2 ^ t := le_pow_of_log_le two_pos (by nlinarith only [log_two_gt_d9, words, QA, q, ln, t.cast_nonneg (α := ℝ)])
    have a : m * (2 ^ t * 2 ^ (n₀ / 2 : ℝ)) ≤ (2 ^ n₀ / 2 ^ t : ℝ) :=
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (show m ≤ n by omega)).trans nt) (by positivity)).trans (by
        simp only [← rpow_natCast, ← rpow_add two_pos, ← rpow_sub two_pos]; rify at t8; gcongr <;> linarith only [t8, t.cast_nonneg (α := ℝ)])
    have b : 1 ≤ 2 ^ n₀ / 2 ^ t * Q ^ K := one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two (by omega))) (one_le_pow₀ q1)
    calc _ ≤ ((2 ^ n₀ / 2 ^ t + 2 ^ n₀ / 2 ^ t) * Q ^ K + 2 ^ n₀ / 2 ^ t * Q ^ K) * Q ^ 11 := by gcongr
      _ = 2 ^ n₀ / 2 ^ t * (Q ^ (K + 11) * 3) := by ring
      _ ≤ 2 ^ n₀ / 2 ^ t * 2 ^ t := by gcongr; exact le_trans (by rw [pow_succ _ (K + 11)]; gcongr; linarith) ((pw (i := K + 11 + 1) (by omega)).trans An)
      _ = _ := by field_simp
  have tQ : t ≤ k.cap / Q ^ 2 := by rw [le_div_iff₀' (by positivity)]; exact le_trans (by gcongr; omega) many
  filter_upwards [falls F (τ := fun y => (√k.bits)⁻¹ • (M.restrict (.prod .fst .id)).neg ((Push.long t s).var (S.dir y))) (ε := 5 / Q) (i := i) Λ1 hb bounded
    (const K) (const K) ((pw (by omega)).trans level) cap0 tame short R quiet (by omega) (by positivity)
    (fun j l => marks _ (by omega) (by linarith [self l]) le_rfl (cap.2.trans (Nat.cast_le.2 le)) tame (.inr (.inr (long_mono long cap0 (by positivity) (power l)))))
    (fun y => normal_neg S _ U (by linarith) (by
      rw [Push.given_id, bits, mul_comm k.bits]; exact total.trans (mul_le_mul (le_self_pow₀ q1 two_ne_zero) (cap_le_bits cap0) cap0.le (by positivity))))
    (fun j l ξ h => tests _ (by omega) (by linarith [self l]) (bits.trans_le (total.trans (mul_le_mul (self l) (cap_le_bits cap0) cap0.le (by positivity))))
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (log_nonneg q1)) (mul_log_le (by linarith) level).2))
      (.inr (.inr ⟨_, _, t, s, rfl, le_trans (mul_le_mul_of_nonneg_right (power l) (by positivity)) words, by omega, by rw [Fintype.card_fin]; omega, fun l => by
        have a : (2 : ℝ) ^ (n₀ + l * t) / 2 ^ t ≤ 2 ^ n := by
          have := Nat.mul_le_mul_right t l.2
          rw [div_le_iff₀ (by positivity), ← pow_add]; rw [Nat.succ_mul] at this; exact pow_le_pow_right₀ one_le_two (by omega)
        have b : (2 : ℝ) ^ (n₀ / 2 : ℝ) ≤ 2 ^ n := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two ((half_le_self n₀.cast_nonneg).trans (Nat.cast_le.2 le))
        have d : (2 : ℝ) ^ (n + 1) ≤ 4 ^ n := (pow_le_pow_right₀ one_le_two (show _ ≤ 2 * n by omega)).trans_eq (by norm_num [pow_mul])
        have := (abs_sub_abs_le_abs_sub ..).trans (near l)
        rw [abs_of_pos (a := _ / _) (by positivity)] at this; rw [pow_succ] at d; linarith only [this, a, b, d]⟩)))
    fun y along => by
      obtain ⟨u, mem, accurate⟩ := R.exists_slide (by linarith) along sweep fine
      have DQ : 10 * S.D ≤ Q := by exact_mod_cast const (10 * S.D)
      have D1 : (1 : ℝ) ≤ S.D := by exact_mod_cast i.pos
      obtain ⟨γ, keep, g⟩ := exists_perm (fun a => (mem a).1) (by positivity) (R.decodes DQ DQ accurate)
      refine ⟨u, mem, accurate, M.gate γ.symm, on_compl_sites_of_on S (M.on_sites_graph_gate₂ _), fun z => ?_, ?_⟩
      · simp only [Scene.mark, Flag.smul_def, Aut.smul_comp, Model.flag_restrict, M.gate_smul_flag_eq_flag_comp_symm]; simp [keep]
      have d := l2Dist_gate_le M γ (g.trans <| calc
        _ ≤ Q * k.cap / Q ^ 3 + 3 * (1 + 1) + ((Q ^ 2)⁻¹ + (Q ^ 2)⁻¹) ^ 2 * (Q / 8 * (2 * (Q * k.cap))) + (Q * k.cap / Q ^ 3 + 2 * S.D) := by
          have : (Q ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ q1)
          have : (Q ^ 4)⁻¹ ≤ (Q ^ 2)⁻¹ := inv_anti₀ (by positivity) (pw (by omega))
          gcongr ?_ / _ + _ * (?_ + ?_) + (?_ + ?_) ^ 2 * (?_ * (_ * ?_)) + (?_ + _)
          · linarith only [DQ, D1]
          · rw [le_div_iff₀ (by positivity), Fintype.card_fin]; exact le_trans (by gcongr; exact (pw (by omega)).trans At) total
        _ = 3 * (k.cap / Q ^ 2) + (6 + 2 * S.D) := by field_simp; ring
        _ ≤ 4 * (k.cap / Q ^ 2) := by linarith only [tQ, At, QA, DQ, D1])
      rw [Flag.smul_def ((M.restrict (.prod .fst .id)).neg _), Aut.smul_comp, ← Flag.smul_def, Flag.d2_smul _ _ (by positivity), inv_mul_le_iff₀ (by positivity)]
      refine d.trans ((sqrt_le_left (by positivity)).2 ?_)
      rw [Push.given_id, bits, given_slide S R, mul_pow, sq_sqrt U.le, show k.bits * (5 / Q) ^ 2 = 25 * (k.bits / Q ^ 2) by ring]
      rify at hi
      linarith only [hi, tQ, div_le_div_of_nonneg_right (cap_le_bits cap0) (sq_nonneg Q), t.cast_nonneg (α := ℝ)]] with y h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  calc _ = 200 * √δ + (400 + K + 20 * c.b : ℕ) / Q := by push_cast; ring
    _ ≤ A * √δ + (A * c.b : ℕ) / Q := by gcongr ?_ * _ + ((?_ : ℕ) : ℝ) / _; exacts [by norm_cast; omega, by nlinarith only [show K + 420 ≤ A by omega, hb]]
    _ = _ := by push_cast; ring

end FiniteCoverTheory.Isolation.Dither
