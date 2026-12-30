import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Sweeps

namespace FiniteCoverTheory.Isolation.Integers
open GaussianFoundations Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes}

theorem log_pow_le_root (C : ℝ) (A M : ℕ) : ∀ᶠ X in atTop, ∀ H ≥ (0 : ℝ), X ≤ H ^ M → C * log X ^ A ≤ H := by
  filter_upwards [log_pow_le (2 * C ^ M) (A * M), eventually_gt_atTop 0] with X h pos H H0 l
  by_contra! n
  have := pow_le_pow_left₀ H0 n.le M
  rw [mul_pow, ← pow_mul] at this; linarith

variable (h : S.Over E) (a : S.a = 0) (o : Ordinary S.values (height E) O)
include h a o

theorem two_ranges : ∃ K ≥ (1 : ℝ), ∃ ς > 0, ∀ M N : ℕ, ∀ᶠ X in atTop, ∀ (H : ℝ) (B : ℕ) [NeZero B] (c : Comb), 1 ≤ H → X ≤ H ^ M →
    log B ∈ Icc (K * H) (X ^ N) → c.Bounded (X ^ N) → S.C ≤ c.b → (∀ q ∈ O, log q ∈ Icc X (2 * S.C * X) → ∀ g ∈ S.values q, log (den g) ≤ H) →
    ς ≤ S.strength c (.lead B) ⌊exp (2 * X)⌋₊ := by
  obtain ⟨C, A, C8, sweep⟩ := exists_fewDeviatingPrimes h o one_pos
  simp only [Nat.cast_one, one_mul] at sweep
  replace C8 : (8 : ℝ) ≤ C := mod_cast C8
  have two : (2 : ℝ) ≤ S.C := mod_cast S.rules.two_le
  have K4 : 4 * S.C ≤ 3 * (4 * S.C : ℝ) ^ 2 := by nlinarith
  refine ⟨3 * (4 * S.C) ^ 2, by linarith, (S.C * (C + 1))⁻¹, by positivity, fun M N => ?_⟩
  obtain ⟨W, w1, w2⟩ := exists_ge_ge N (2 * A + 1)
  obtain ⟨A', ht⟩ := height_le_pow o (S.C * W)
  filter_upwards [(tendsto_pow_atTop (n := W) (by omega)).eventually sweep,
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).eventually sweep, tendsto_log_atTop.eventually ht, log_pow_le_root 1 A' M,
    log_pow_le_root (W ^ A) A M, pow_le_exp 2 (W + N), eventually_ge_atTop (4 * S.C : ℝ), eventually_ge_atTop (2 * C + 4 : ℝ)]
    with X lower upper ht r1 r2 top x1 x2 H B _ c H1 root ⟨u1, u2⟩ bounded Cb degs
  simp only [Function.comp, id, log_exp] at upper
  have X1 : 1 ≤ X := by linarith
  have uC : 4 * S.C ≤ log B := (K4.trans (le_mul_of_one_le_right (by positivity) H1)).trans u1
  have uH : H ≤ log B := (le_mul_of_one_le_left (by positivity) (by linarith)).trans u1
  have U1 := H1.trans uH
  have eta : 2 + H ≤ (4 * S.C : ℝ)⁻¹ ^ 2 * (ReadingData.lead B).cap := by
    rw [ReadingData.cap_word, inv_pow, le_inv_mul_iff₀ (by positivity)]; nlinarith only [u1, H1, sq_nonneg (4 * S.C : ℝ)]
  obtain ⟨n₀, a1, a2⟩ : ∃ n : ℕ, C * log B ≤ n ∧ n ≤ (C + 1) * log B :=
    ⟨⌈C * log B⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := C * log B) (by positivity)]⟩
  have a8 : 8 * log B ≤ n₀ := le_trans (by gcongr) a1
  obtain ⟨n₁, b1, b2, b3⟩ : ∃ n : ℕ, 2 * n₀ ≤ n ∧ (2 * X) ^ A ≤ n ∧ n ≤ X ^ W * log B := by
    have l : (2 * X) ^ A ≤ X ^ (2 * A) := by rw [pow_mul]; gcongr; nlinarith only [x1, two]
    have one : 1 ≤ X ^ (2 * A) := one_le_pow₀ X1
    have : 2 * C + 3 + X ^ (2 * A) ≤ X ^ W := le_trans (by rw [pow_succ]; nlinarith only [one, x2, C8]) (pow_le_pow_right₀ X1 w2)
    refine ⟨2 * n₀ + ⌈X ^ (2 * A)⌉₊, by omega, ?_, ?_⟩ <;> push_cast
    · linarith [Nat.le_ceil (X ^ (2 * A))]
    · nlinarith only [Nat.ceil_lt_add_one (zero_le_one.trans one), this, one, U1, a2]
  have b1' : (2 : ℝ) * n₀ ≤ n₁ := mod_cast b1
  replace top : 2 * (X ^ W * log B) ≤ exp (2 * X) := le_trans (by rw [pow_add]; gcongr) (top.trans (exp_le_exp.2 (by linarith)))
  have XW : X ≤ X ^ W := le_self_pow₀ X1 (by omega)
  have QQ : X ^ W ≤ exp (2 * X) := by nlinarith only [top, U1, XW, X1]
  have c1 : 2 * n₁ ≤ ⌊exp (2 * X)⌋₊ := Nat.le_floor (by push_cast; linarith)
  replace bounded := bounded.weaken (pow_le_pow_right₀ X1 w1)
  replace lower := lower n₀ B _ a1 (by rw [log_pow, mul_pow]; linarith [r2 H (by linarith) root]) fun q m l g v => .inl <| le_trans (by
    have := ht q m (by simpa only [log_pow, mul_assoc] using l.2) g v
    linarith [log_den_le (h.mem v), r1 H (by linarith) root]) eta
  replace upper := upper n₁ B _ (by linarith) b2 fun q m l g v => .inl <| le_trans (by
    linarith [degs q m ⟨by linarith [l.1], by linarith [l.2]⟩ g v]) eta
  refine le_trans ?_ (S.rules.proposition81 (I := 2) ([n₀, n₁].getD · ⌊exp (2 * X)⌋₊) ([X ^ W].getD · (exp (2 * X)))
    (fun _ => (4 * S.C : ℝ)⁻¹ ^ 2) Cb two_pos ?_ (tame_lead a8) (full_lead (a8.trans (Nat.cast_le.2 (show n₀ ≤ ⌊exp (2 * X)⌋₊ by omega))) uC) ?_ ?_)
    <;> try simp only [List.getD_cons_zero]
  · rw [ReadingData.cap_word, inv_eq_one_div, div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
    nlinarith only [a2, two]
  · rw [ReadingData.cap_word]; constructor <;> linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    rw [sqrt_sq (by positivity)]
    have i1 := inv_anti₀ (by positivity) (x1.trans XW)
    have i2 := inv_anti₀ (by positivity) QQ
    rw [mul_inv] at i1 ⊢; linarith only [i1, i2]
  · rintro (_ | _ | i) l
    · exact ⟨b1, bounded, by rwa [ReadingData.cap_word], lower.1, .inl a, lower.2 _⟩
    · refine ⟨c1, bounded.weaken QQ, ?_, upper.1, .inl a, upper.2 _⟩
      rw [ReadingData.cap_word]; exact (Nat.floor_le (exp_pos _).le).trans (le_mul_of_one_le_right (exp_pos _).le U1)
    · omega

theorem many_ranges {D : ℕ} (d : 0 < D) (dvd : ∀ q ∈ O, ∀ g ∈ S.values q, den g ∣ D) :
    ∃ ς > 0, ∀ c : Comb, S.C ≤ c.b → ∀ Q, c.Bounded Q → ∀ᶠ t : ℕ in atTop, ∃ᶠ n in atTop, ς ≤ S.strength c (.lead (2 ^ t)) n := by
  obtain ⟨C, A, C8, sweep⟩ := exists_fewDeviatingPrimes h o d
  replace C8 : (8 : ℝ) ≤ C := mod_cast C8
  have two : (2 : ℝ) ≤ S.C := mod_cast S.rules.two_le
  refine ⟨(2 * S.C * C)⁻¹, by positivity, fun c Cb Q bounded => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_forall_ge_atTop.2 (sweep.and ((log_pow_le 1 A).and (eventually_ge_atTop Q)))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * S.C : ℝ)] with t all big
  obtain ⟨u1, u2⟩ := log_two_pow t
  have t0 : (0 : ℝ) < t := by linarith
  let N (i : ℕ) := 2 ^ i * (C * t)
  have lC (i) : (C * t : ℝ) ≤ N i := mod_cast Nat.le_mul_of_pos_left _ i.two_pow_pos
  have l8 (i) : (8 * t : ℝ) ≤ N i := le_trans (by gcongr) (lC i)
  refine frequently_atTop.2 fun I => ⟨N (I + 1), ?_, le_trans ?_ (S.rules.proposition81 N (fun i => N i) (fun i => (N i : ℝ)⁻¹ ^ 2) Cb I.succ_pos ?_
    (tame_lead (by linarith [l8 0])) (full_lead (by linarith [l8 (I + 1)]) (by linarith)) ?_ fun i _ => ?_)⟩
  · exact (I.le_succ.trans Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ (by rify; positivity))
  · calc _ = t / 2 / (S.C * N 0 : ℝ) := by simp only [N]; push_cast; field_simp
      _ ≤ _ := by rw [ReadingData.cap_word]; gcongr
  · rw [ReadingData.cap_word]; constructor <;> linarith [l8 0]
  · calc _ = (∑ i ∈ Finset.range (I + 1), (1 / 2 : ℝ) ^ i) * (2 / (C * t)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [sqrt_sq (by positivity)]; simp only [N, one_div, inv_pow]; push_cast; field_simp; norm_num
      _ ≤ 2 * (2 / (C * t)) := by gcongr; exact sum_geometric_two_le _
      _ ≤ _ := by field_simp; nlinarith only [big, C8, t0]
  · obtain ⟨sweep, small, le⟩ := all (N i) (by linarith [l8 i])
    replace sweep := sweep (N i) (2 ^ t) ((N i : ℝ)⁻¹ ^ 2 * log (2 ^ t : ℕ)) (le_trans (by gcongr) (lC i)) (by linarith)
      fun q m _ g v => .inr ⟨dvd q m g v, le_mul_of_one_le_right (by positivity) (by linarith)⟩
    rw [ReadingData.cap_word]
    have e : N (i + 1) = 2 * N i := by simp only [N]; ring
    exact ⟨e.ge, bounded.weaken le, by rw [e, Nat.cast_mul, mul_comm]; gcongr; push_cast at u1 ⊢; linarith, sweep.1, .inl a, sweep.2 _⟩

end FiniteCoverTheory.Isolation.Integers
