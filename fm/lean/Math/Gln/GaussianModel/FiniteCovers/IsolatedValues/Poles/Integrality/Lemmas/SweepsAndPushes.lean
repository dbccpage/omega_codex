import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas.ReadingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas.Heights

namespace FiniteCoverTheory.Isolation
open Set Real Filter Chars

theorem exists_character {g : ℝ} (h : 0 < den g) : ∃ χ : ℝ →ₗ[ℚ] ℝ, (∀ x, IsIntegral ℤ x → NearInt 0 (χ x)) ∧ NearInt 0 (χ g - (den g : ℝ)⁻¹) := by
  obtain ⟨χ, kills, k, e⟩ := exists_form h
  refine ⟨χ, fun x i => near_zero.2 (kills x i), near_zero.2 ⟨k, ?_⟩⟩
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at e
  field_simp; linarith

namespace Chars

theorem two_pow_le (k : ℕ) : 2 ^ k ≤ exp k := by rw [← exp_one_pow]; gcongr; exact exp_one_gt_two.le

theorem map_int_mul (χ : ℝ →ₗ[ℚ] ℝ) (m : ℤ) (x) : χ (m * x) = m * χ x := by simpa using map_zsmul χ m x

theorem map_nat_mul (χ : ℝ →ₗ[ℚ] ℝ) (m : ℕ) (x) : χ (m * x) = m * χ x := map_int_mul χ m x

end Chars

variable (E : Subfield ℝ) [NumberField E]

theorem exists_represent : ∃ C : ℕ, ∀ H ≥ (1 : ℝ), ∀ V, Low E H V → ∀ (χ : ℝ →ₗ[ℚ] ℝ) (y : ℝ),
    ∃ u, |u - y| ≤ exp (C * H) ∧ ∀ g ∈ V, NearInt (exp (-H)) (u * g - χ g) := by
  obtain ⟨C, far⟩ := liouville E
  obtain ⟨T, k⟩ := eventually_atTop.1 (kronecker.and (eventually_ge_atTop (Fintype.card (Index E))))
  refine ⟨1 + (11 * Fintype.card (Index E) + 10 * C) * (T + 4), fun H one V ⟨D, p, l, low⟩ χ y => ?_⟩
  obtain ⟨t, big, a, b⟩ : ∃ t ≥ T, 3 * H ≤ t ∧ t ≤ (T + 4) * H := by
    refine ⟨T + ⌈3 * H⌉₊, by simp, ?_, ?_⟩ <;> push_cast <;>
      nlinarith [Nat.le_ceil (3 * H), Nat.ceil_lt_add_one (a := 3 * H) (by linarith), T.cast_nonneg (α := ℝ)]
  obtain ⟨k, r⟩ := k t big
  obtain ⟨v, close, near⟩ := k _ (base E) (exp (-(C * (10 * t : ℕ)))) (exp_pos _) (r.trans Nat.lt_two_pow_self.le)
    (fun c z s => far _ (by push_cast; linarith) c z fun i => le_trans (mod_cast s i) (two_pow_le _)) (y / D) fun i => χ (base E i) / D
  refine ⟨D * v, ?_, fun g m => ?_⟩
  · grw [show D * v - y = (v - y / D) * D by field_simp, abs_mul, close, Nat.abs_cast, two_pow_le, le_exp_of_log_le l, ← exp_sub, ← exp_add, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 11 * Fintype.card (Index E) + 10 * C by positivity)]
  obtain ⟨mem, ⟨d, hd⟩, ht⟩ := low g m
  obtain ⟨c, e, small⟩ := exists_coords mem
  have e : D * g = ∑ i, (d * c i : ℤ) * base E i := by push_cast [hd]; simp only [mul_assoc, ← Finset.mul_sum, ← e]; ring
  have e' := congrArg χ e
  simp only [map_sum, map_int_mul, map_nat_mul] at e'
  have dl : d ≤ exp H := le_trans (mod_cast Nat.le_of_dvd p (hd ▸ dvd_mul_left ..)) (le_exp_of_log_le l)
  refine near_mono (near_sum (c := fun i => d * c i) (M := exp H * exp H) near fun i => by push_cast; grw [abs_mul, small, ht, Nat.abs_cast, dl]) ?_ ?_
  · have x : exp (2 * t : ℕ) ≤ 2 ^ (4 * t) := by
      rw [← exp_one_pow, show 4 * t = 2 * (2 * t) by ring, pow_mul 2 2]; gcongr; linarith [exp_one_lt_three]
    have y : Fintype.card (Index E) ≤ exp t := le_trans (mod_cast r.trans Nat.lt_two_pow_self.le) (two_pow_le t)
    grw [← x, y, ← exp_neg]
    simp only [← exp_add, exp_le_exp]; push_cast; linarith
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ v, ← mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, ← e, ← e']
    field_simp

theorem exists_sweep : ∃ C : ℕ, ∀ H ≥ (1 : ℝ), ∀ n D : ℕ, C * H ≤ n → 0 < D → log D ≤ H → ∃ A, (∀ n', IsRangeCovering A n n') ∧
    ∀ (B : ℕ) [NeZero B], log B ≤ H → ∀ g ∈ E, height E g ≤ H → ∀ η,
      (2 + log (den (D * g)) ≤ η ∨ den g ∣ D ∧ exp (-H) ≤ η) → (ReadingData.lead B).Silent η A g := by
  obtain ⟨C, k⟩ := exists_represent E
  refine ⟨12 * C, fun H one n D big p l => ?_⟩
  let V := {g | g ∈ E ∧ den g ∣ D ∧ height E g ≤ 3 * H}
  refine ⟨{u | ∀ g ∈ V, NearInt (exp (-(3 * H))) (u * g)}, fun _ x _ => ?_, fun B _ b g mem ht η c => ?_⟩
  · obtain ⟨u, close, near⟩ := k (3 * H) (by linarith) V ⟨D, p, by linarith, fun _ => id⟩ 0 x
    refine ⟨u, fun g m => by simpa using near g m, close.trans ?_⟩
    rw [rpow_def_of_pos two_pos, exp_le_exp]
    push_cast at big
    nlinarith [one_sub_inv_le_log_of_pos two_pos, n.cast_nonneg (α := ℝ)]
  rcases c with c | ⟨dvd, c⟩
  · have d0 := den_pos (E.mul_mem (natCast_mem E D) mem)
    have dvd : den (D * g) ∣ den g := den_dvd_iff.2 (by rw [mul_left_comm]; exact (isIntegral_int D).mul (isIntegral_den g))
    have le : log (den (D * g)) ≤ log (den g) := log_le_log (mod_cast d0) (mod_cast Nat.le_of_dvd (den_pos mem) dvd)
    refine silent_of_fraction d0 (fun u m => near_mono (m _ ⟨E.mul_mem (natCast_mem E _) mem, ?_, ?_⟩) ?_ rfl) c
    · rw [den_dvd_iff, mul_left_comm]; exact isIntegral_den _
    · linarith [height_mul_le mem d0, log_den_le mem]
    · rw [exp_neg]
      exact inv_anti₀ (mod_cast NeZero.pos B) (le_exp_of_log_le (by linarith))
  · have e : B * exp (-(3 * H)) ≤ exp (-H) ^ 2 := by grw [le_exp_of_log_le b, sq, ← exp_add, ← exp_add, exp_le_exp]; linarith
    refine silent_of_near (fun u m => m g ⟨mem, dvd, by linarith⟩) (exp_pos _).le ?_ ((sqrt_le_iff.2 ⟨(exp_pos _).le, e⟩).trans c)
    grw [e, one, exp_neg_one_lt_half.le]; norm_num

theorem exists_push : ∃ C : ℕ, ∀ H ≥ (1 : ℝ), ∀ V, Low E H V → ∀ (B n : ℕ) [NeZero B], 2 ≤ B → log B ≤ H → C * H ≤ n → ∀ χ : ℝ →ₗ[ℚ] ℝ,
    ∃ s, |s| ≤ 4 ^ n ∧ (∀ x, |(Push.times B s).u x| ≤ 2 ^ (n / 2 : ℝ)) ∧ ∀ g ∈ V, ∀ ε η, (ε ≤ (B : ℝ)⁻¹ ^ 4 ∧ 1 ≤ η ∨ ε = 0 ∧ exp (-H) ≤ η) →
      (NearInt ε (χ g - (B : ℝ)⁻¹) → (ReadingData.lead B).Audible η (.times B s) g) ∧
      (NearInt ε (χ g) → (ReadingData.lead B).Silent η (range (Push.times B s).u) g) := by
  obtain ⟨C, k⟩ := exists_represent E
  refine ⟨16 * C + 4, fun H one V ⟨D, p, l, low⟩ B n _ two b big χ => ?_⟩
  obtain ⟨s, close, near⟩ := k (4 * H) (by linarith) V ⟨D, p, by linarith, fun g m => (low g m).imp_right (.imp_right fun _ => by linarith)⟩ χ 0
  rw [sub_zero] at close
  have small := times_small (B := B) (n := n) close (by push_cast at big; linarith)
  refine ⟨s, small.1, small.2, fun g m ε η c => ?_⟩
  have e : B * (B * exp (-(4 * H))) ≤ exp (-H) ^ 2 := by grw [le_exp_of_log_le b, le_exp_of_log_le b]; simp only [sq, ← exp_add, exp_le_exp]; linarith
  have q : exp (-H) ^ 2 < (1 / 2) ^ 2 := by gcongr; grw [one]; exact exp_neg_one_lt_half
  have : B * (B * (exp (-(4 * H)) + ε)) < 1 / 2 ∧ √(B * (B * (exp (-(4 * H)) + ε))) ≤ η := by
    rcases c with ⟨a, c⟩ | ⟨rfl, c⟩
    · have : B * (B * ε) ≤ 2⁻¹ ^ 2 := calc
        _ ≤ (B : ℝ)⁻¹ ^ 2 := by grw [a]; apply le_of_eq; field_simp
        _ ≤ _ := by gcongr; exact_mod_cast two
      exact ⟨by linarith, (sqrt_le_one.2 (by linarith)).trans c⟩
    · exact ⟨by linarith, (sqrt_le_iff.2 ⟨(exp_pos _).le, by linarith⟩).trans c⟩
  exact ⟨fun h => audible_times (near_mono (near_add (near g m) h) le_rfl (by ring)) this.1 this.2,
    fun h => silent_times (near_mono (near_add (near g m) h) le_rfl (by ring)) this.1 this.2⟩

theorem Chars.exists_spread : ∃ C : ℕ, ∀ t ≥ 1, ∀ g ∈ E, height E g ∈ Icc (10 * (t : ℕ) : ℝ) (30 * t) →
    Spread t (exp (-(C * t))) fun i : Option (Index E) => i.elim g (base E) := by
  obtain ⟨C, far⟩ := liouville E
  refine ⟨41 * C + 30, fun t one g mem ⟨lo, hi⟩ c z s => ?_⟩
  obtain ⟨a, e, small⟩ := exists_coords mem
  have t1 : (1 : ℝ) ≤ t := mod_cast one
  have s (i) : |(c i : ℝ)| ≤ 2 ^ (10 * t) := mod_cast s i
  have p := den_pos mem
  let c' (i) := c none * a i + c (some i) * den g
  have q : ∑ i, c' i * base E i = den g * (c none * g + ∑ i, c (some i) * base E i) := by
    rw [mul_add, mul_left_comm, e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast [c']; ring
  have k := far (41 * t) (by linarith) c' (fun n => ?_) fun i => ?_
  · grw [q, abs_mul, Nat.abs_cast, den_le mem, hi, ← div_le_iff₀' (exp_pos _), ← exp_sub] at k
    rw [Fintype.sum_option]
    exact le_trans (exp_le_exp.2 (by push_cast; linarith)) k
  · by_cases o : c none = 0
    · exact z (funext fun i => i.rec o fun i => by simpa [c', o, p.ne'] using congrFun n i)
    have r : c none * g + ∑ i, c (some i) * base E i = 0 := by simpa [n, p.ne'] using q.symm
    refine (height_le_of_relation mem (neg_ne_zero.2 o) (c := fun i => c (some i)) (by push_cast; linarith) (by simpa using s none) fun i => s _).not_gt ?_
    exact (pow_lt_pow_left₀ exp_one_gt_two two_pos.le (by omega)).trans_le (by simpa using lo)
  · push_cast [c']
    grw [abs_add_le, abs_mul, abs_mul, s, s, small, Nat.abs_cast, den_le mem, ← two_mul, two_pow_le, exp_one_gt_two.le, ← exp_add, ← exp_add, exp_le_exp]
    push_cast; linarith

theorem exists_jump : ∃ C : ℕ, ∀ t ≥ C, ∀ g ∈ E, height E g ∈ Icc (10 * t : ℝ) (30 * t) → ∀ n ≥ C * t,
    ∃ s, |s| ≤ 4 ^ n ∧ (∀ x, |(Push.times (2 ^ t) s).u x| ≤ 2 ^ (n / 2 : ℝ)) ∧ (∀ η ≥ 1, (ReadingData.lead (2 ^ t)).Audible η (.times (2 ^ t) s) g) ∧
      ∀ g' ∈ E, ∀ η ∈ Icc (2 + height E g') t, (ReadingData.lead (2 ^ t)).Silent η (range (Push.times (2 ^ t) s).u) g' := by
  obtain ⟨C, spread⟩ := exists_spread E
  have grow := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (exp_pos 1)).2 (show exp 1 < 2 * 2 by linarith [exp_one_lt_three]))
  obtain ⟨T, k⟩ := eventually_atTop.1 (kronecker.and ((eventually_gt_atTop (Fintype.card (Index E))).and (grow.eventually_ge_atTop (Fintype.card (Index E) : ℝ))))
  refine ⟨T + 4 * (1 + 11 * (Fintype.card (Index E) + 1) + C), fun t big g mem ht n high => ?_⟩
  obtain ⟨k, r, many⟩ := k t (by omega)
  obtain ⟨s, close, near⟩ := k _ _ _ (exp_pos _) (by simpa using r.trans Nat.lt_two_pow_self) (spread t (by omega) g mem ht) 0 fun i => i.elim (2 ^ t)⁻¹ 0
  grw [sub_zero, two_pow_le, ← exp_sub] at close
  have small := times_small (B := 2 ^ t) (n := n) close (by
    have := (log_le_iff_le_exp (by positivity)).2 (two_pow_le t)
    rify at high
    push_cast [Fintype.card_option]
    linarith [show (0 : ℝ) ≤ T * t by positivity])
  have two : (2 : ℝ) ≤ 2 ^ t := le_self_pow₀ one_le_two (by omega)
  rw [pow_mul'] at near
  refine ⟨s, small.1, small.2, fun η one => ?_, fun g' m η ⟨lo, hi⟩ => ?_⟩
  · have : (2 ^ t : ℕ) * ((2 ^ t : ℕ) * ((2 ^ t) ^ 4 : ℝ)⁻¹) ≤ 2⁻¹ ^ 2 := calc
      _ = (2 ^ t : ℝ)⁻¹ ^ 2 := by push_cast; field_simp
      _ ≤ _ := by gcongr
    exact audible_times (ε := ((2 ^ t) ^ 4)⁻¹) (by simpa using near none) (by linarith) ((sqrt_le_one.2 (by linarith)).trans one)
  obtain ⟨c, e, l⟩ := exists_coords m
  refine silent_of_fraction (den_pos m) ?_ (by linarith [log_den_le m])
  rintro _ ⟨x, rfl⟩
  refine near_mono (near_times (near_sum (c := c) (M := exp t) (fun i => near (some i)) fun i => (l i).trans (exp_le_exp.2 (by linarith))) (x ())) ?_ ?_
  · grw [many, div_pow, exp_one_pow, mul_pow]
    apply le_of_eq; push_cast; field_simp
  · refine Eq.trans ?_ (mul_assoc ..).symm
    simp [e, Finset.mul_sum, mul_left_comm s]

theorem exists_part : ∃ C : ℕ, ∀ H ≥ (1 : ℝ), ∀ V, Low E H V → ∀ (D P j : ℕ), 0 < D → 2 ≤ P → ∀ g ∈ V, PartDvd P (den g) (D * P) → PartDvd P (D * P) (den g) →
    ∃ s, |s| ≤ exp (C * H) ∧ NearInt (exp (-H)) (s * g - ((P : ℝ) ^ (j + 1))⁻¹) ∧
      ∀ i, ∀ g' ∈ V, PartDvd P (den g') (D * P ^ i) → ∃ m : ℤ, |s * g' - m / (P : ℝ) ^ (j + i)| ≤ exp (-H) := by
  obtain ⟨C, k⟩ := exists_represent E
  refine ⟨C, fun H one V low D P j d0 two g mem part ⟨e, prime, w', hw'⟩ => ?_⟩
  have ⟨N, n0, _, all⟩ := low
  obtain ⟨R, coprime, rest⟩ : ∃ R : ℕ, R.Coprime P ∧ ∀ g ∈ V, ∀ A, PartDvd P (den g) A → den g ∣ A * R := by
    refine ⟨∏ d ∈ N.divisors with d.Coprime P, d, .prod_left fun _ m => (Finset.mem_filter.1 m).2, fun g m A ⟨e, c, dvd⟩ => ?_⟩
    refine (Nat.dvd_gcd dvd ((all g m).2.1.mul_left A)).trans ?_
    rw [Nat.gcd_mul_left]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem id (Finset.mem_filter.2
      ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right .., n0.ne'⟩, (Nat.coprime_iff_isRelPrime.2 c).coprime_dvd_left (Nat.gcd_dvd_left ..)⟩))
  rw [← Nat.coprime_iff_isRelPrime] at prime
  have p := den_pos (all g mem).1
  obtain ⟨χ, kills, a, value⟩ := exists_form p
  obtain ⟨w, hw⟩ := rest g mem _ part
  have unit : w.Coprime P := (prime.mul_left coprime).coprime_dvd_left ⟨w', mul_left_cancel₀ p.ne' (by rw [← mul_assoc, ← mul_assoc, hw', ← hw]; ring)⟩
  obtain ⟨d, hd⟩ : P ∣ den g := prime.symm.dvd_of_dvd_mul_right ⟨D * w', by rw [hw']; ring⟩
  obtain ⟨x, y, inv⟩ : IsCoprime (w * (1 + den g * a) : ℤ) (P ^ (j + 1)) :=
    .pow_right (.mul_left unit.isCoprime ⟨1, -d * a, by push_cast [hd]; ring⟩)
  obtain ⟨s, close, near⟩ := k H one V low ((x * (D * R) / P ^ j : ℝ) • χ) 0
  refine ⟨s, by simpa using close, ?_, fun i g' m part => ?_⟩
  · obtain ⟨n, h⟩ := near g mem
    refine ⟨n - y, le_of_eq_of_le (congrArg _ ?_) h⟩
    rw [map_nat_mul] at value
    rify at inv hw
    rw [← value] at inv
    rw [LinearMap.smul_apply, smul_eq_mul, Int.cast_sub, pow_succ]
    field_simp
    linear_combination inv + x * χ g * hw
  · obtain ⟨n, h⟩ := near g' m
    obtain ⟨r, e⟩ := kills _ (den_dvd_iff.1 (rest g' m _ part))
    refine ⟨x * r + n * P ^ (j + i), le_of_eq_of_le (congrArg _ ?_) h⟩
    rw [map_nat_mul] at e
    push_cast [← e, LinearMap.smul_apply, smul_eq_mul]
    field_simp; ring

end FiniteCoverTheory.Isolation
