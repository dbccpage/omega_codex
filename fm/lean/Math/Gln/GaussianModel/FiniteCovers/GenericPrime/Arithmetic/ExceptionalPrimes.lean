import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Sweeps
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.DigitChain
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Heights

namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes}

theorem near_add {x y z ε ε' δ : ℝ} (a : NearInt ε x) (b : NearInt ε' y) (h : ε + ε' + |z - (x + y)| ≤ δ) : NearInt δ z := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  refine ⟨m + n, le_trans (le_of_eq_of_le (congrArg _ ?_) (abs_add_three (x - m) (y - n) (z - (x + y)))) (by linarith)⟩
  push_cast; ring

theorem near_mono {x ε δ : ℝ} (a : NearInt ε x) (h : ε ≤ δ) : NearInt δ x := a.imp fun _ l => l.trans h

theorem low_insert {g H : ℝ} {D : ℕ} (m : g ∈ E) (l : height E g ≤ H) (pos : 0 < D) (lD : log D ≤ H) :
    Low E (2 * H) (insert g {g | g ∈ E ∧ height E g ≤ H ∧ den g ∣ D}) := by
  have g0 := den_pos m
  have := log_natCast_nonneg D
  refine ⟨den g * D, by positivity, ?_, forall_mem_insert.2 ⟨⟨m, dvd_mul_right .., by linarith⟩, fun g ⟨a, b, c⟩ => ⟨a, c.mul_left _, by linarith⟩⟩⟩
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]; linarith [log_den_le m]

theorem exists_fraction {g : ℝ} (h : g ∈ E) (D m : ℕ) : ∃ χ : ℝ →ₗ[ℚ] ℝ, NearInt 0 (χ g - m / den (D * g)) ∧ ∀ g, den g ∣ D → NearInt 0 (χ g) := by
  obtain ⟨χ, kill, own⟩ := exists_character (den_pos (mul_mem (natCast_mem E D) h))
  have mul {x} : NearInt 0 x → NearInt 0 (m * x) := fun ⟨k, l⟩ => ⟨m * k, by simp [sub_eq_zero.1 (abs_nonpos_iff.1 l)]⟩
  exact ⟨.mulLeft ℚ (m : ℝ) ∘ₗ χ ∘ₗ .mulLeft ℚ (D : ℝ), by simpa [mul_sub, div_eq_mul_inv] using mul own, fun g d => mul (kill _ (den_dvd_iff.1 d))⟩

theorem exists_base {d N : ℕ} (two : 2 ≤ d) (l : 2 ≤ N) : ∃ B ∈ Finset.Icc 2 N, ∃ m : ℕ, B ^ 2 * |m / d - (B : ℝ)⁻¹| ≤ 2 / N := by
  obtain a | a := le_total d N
  · exact ⟨d, Finset.mem_Icc.2 ⟨two, a⟩, 1, by simp; positivity⟩
  refine ⟨2, Finset.mem_Icc.2 ⟨le_rfl, l⟩, d / 2, ?_⟩
  have e : (d % 2 : ℕ) + 2 * (d / 2 : ℕ) = (d : ℝ) := mod_cast d.mod_add_div 2
  rw [abs_sub_comm, show ((2 : ℕ) : ℝ)⁻¹ - (d / 2 : ℕ) / d = (d % 2 : ℕ) / (2 * d) by field_simp; push_cast; linarith, abs_of_nonneg (by positivity)]
  calc _ ≤ ((2 : ℕ) : ℝ) ^ 2 * (1 / (2 * N)) := by gcongr; exact_mod_cast (by omega : d % 2 ≤ 1)
    _ = _ := by push_cast; ring

variable (S) in
theorem one_digit : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 2 ≤ B → 8 * log B ≤ n → ∀ T : Finset Nat.Primes,
    (∀ p ∈ T, S.C * S.a * log p ≤ n ∧ ∃ g ∈ S.values p, ∃ s ε : ℝ, |s| ≤ exp (n / 8) ∧ B ^ 2 * ε ≤ ((n : ℝ) ^ 34)⁻¹ ∧ NearInt ε (s * g - (B : ℝ)⁻¹) ∧
      {q : Nat.Primes | log q < log p ∧ ∃ g ∈ S.values q, ¬NearInt ε (s * g)}.ncard ≤ 2 * exp (log p / 2)) → ∑ p ∈ T, log p ≤ (n ^ 16) ^ S.C := by
  have C2 := S.rules.two_le
  have nat {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [eventually_ge_atTop (2 * S.C * S.C), nat (log_pow_le (S.C * S.a * 144) 1), nat (log_pow_le (4 * S.C) 1),
    nat (pow_lt_exp (8 * S.C) 0 four_pos)] with n big l₁ l₂ l₃ B two lB T h
  have : NeZero B := ⟨by omega⟩
  have Cn : S.C ≤ n := by nlinarith
  have n8 : (8 : ℝ) ≤ n := mod_cast by nlinarith
  have n0 : (0 : ℝ) < n := by linarith
  have Cb : S.C ≤ n ^ 2 := by nlinarith
  have hb := C2.trans Cb
  have s0 : 0 < ((n : ℝ) ^ 16)⁻¹ := by positivity
  have e : ((n ^ 2 : ℕ) : ℝ) ^ 8 = n ^ 16 := by push_cast; ring
  have half : 1 / 2 ≤ (ReadingData.lead B).cap := by rw [ReadingData.cap_word]; exact half_le_log_two.trans (log_le_log two_pos (mod_cast two))
  have bQ : ((n ^ 2 : ℕ) : ℝ) ≤ n ^ 16 := by push_cast; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have eQ : exp ((n ^ 2 : ℕ) ^ 8 * ((n : ℝ) ^ 16)⁻¹) ≤ n ^ 16 := by
    rw [e, mul_inv_cancel₀ (by positivity), ← le_log_iff_exp_le (by positivity), log_pow]
    push_cast; linarith [half_le_log_two, log_le_log two_pos (y := n) (by linarith)]
  have pow {x : ℝ} (l : 0 ≤ x) : exp (x / 2) ≤ 2 ^ x := by rw [rpow_def_of_pos two_pos]; gcongr; nlinarith [half_le_log_two]
  have strong := S.rules.lemma71 (k := .lead B) Cb Cn (Comb.regular_bounded_pow hb s0 bQ (inv_inv _).le eQ)
    (by simp only [log_pow]; push_cast; linarith) (by linarith) <| ReadingData.full_word ⟨le_rfl, lead_le lB⟩ <| by
      have := pow (x := n / 2) (by positivity)
      rw [show (n : ℝ) / 2 / 2 = n / 4 by ring] at this
      rw [rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [exp_pos (n / 4)]
  refine S.isolated_one hb s0 ⟨by linarith, by rw [ReadingData.cap_word]; linarith⟩ (tame_lead lB) (le_trans ?_ strong) Cb ?_ bQ (inv_inv _).le eQ ?_
    (.inr (.inl (le_self_pow₀ (by linarith) (by norm_num)))) T fun p m => ?_
  · have big : 2 * S.C * S.C ≤ (n : ℝ) := mod_cast big
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [← Nat.cast_le (α := ℝ)]; push_cast
    rw [← log_le_log_iff (by positivity) (by positivity)]; simp only [log_pow]; push_cast; nlinarith [half_le_log_two]
  · rw [log_pow]; push_cast; linarith
  obtain ⟨l, g, v, s, ε, small, fine, own, few⟩ := h p m
  obtain ⟨good, z, c, rfl⟩ := S.mem_values.1 v
  have lead : Integers.digits B 1 0 = .lead B := by simp [Integers.digits]
  have tiny : ((n : ℝ) ^ 17)⁻¹ ≤ toleranceBound (n ^ 2) * (ReadingData.lead B).cap := by
    rw [toleranceBound, e, pow_succ, mul_inv]; gcongr; exact (inv_anti₀ (by norm_num) n8).trans (by linarith)
  have η0 := le_trans (by positivity : (0 : ℝ) ≤ _) tiny
  have fine : B ^ (1 + 1) * ε ≤ min (1 / 4) ((toleranceBound (n ^ 2) * (ReadingData.lead B).cap) ^ 2) := fine.trans <|
    le_min ((inv_anti₀ (by norm_num) (n8.trans (le_self_pow₀ (by linarith) (by norm_num)))).trans (by norm_num))
      (le_of_eq_of_le (by ring) (pow_le_pow_left₀ (by positivity) tiny 2))
  have fin : {q : Nat.Primes | log q < log p ∧ ∃ g ∈ S.values q, ¬NearInt ε (s * g)}.Finite := Jumps.finite _ fun _ m => m.1.le
  refine ⟨good, z, Local.isPower_of_isConj c, ?_⟩
  rw [pos_of_isConj c]
  refine ⟨l, .times B s, by simp, fun x => ?_, .inr (.inl (le_self_pow₀ (by linarith) (by norm_num))), ?_, fin.toFinset,
    .inr (by rwa [← ncard_eq_toFinset_card _ fin]), fun q no l g v => ?_⟩
  · calc |(x () : ℕ) * s| ≤ 2 ^ (n / 4 : ℝ) * 2 ^ (n / 4 : ℝ) := by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (le_trans (mod_cast (x ()).2.le) (lead_le lB)) (small.trans (le_of_eq_of_le (by ring_nf) (pow (by positivity))))
            (by positivity) (by positivity)
      _ = _ := by rw [← rpow_add two_pos]; ring_nf
  · simpa only [lead] using audible_digits (s := s) (g := S.f z) one_pos (by simpa using own) η0 fine
  · have : NearInt ε (s * g) := by_contra fun k => no (fin.mem_toFinset.2 ⟨by linarith [l.1], g, v, k⟩)
    simpa only [lead] using silent_digits (s := s) (g := g) zero_le_one (by simpa [NearInt] using this) η0 fine

theorem sum_log_exceptional_primes_le (h : S.Over E) : ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → log D ≤ n → ∀ T : Finset Nat.Primes,
    (∀ p ∈ T, log p ≤ n ∧ (∃ g ∈ S.values p, height E g ≤ n ∧ ¬den g ∣ D) ∧
      {q : Nat.Primes | log q < log p ∧ ∃ g ∈ S.values q, ¬(height E g ≤ n ∧ den g ∣ D)}.ncard ≤ 2 * exp (log p / 2)) → ∑ p ∈ T, log p ≤ n ^ M := by
  obtain ⟨C, rep⟩ := exists_represent E
  have nat {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n := tendsto_natCast_atTop_atTop.eventually h
  refine ⟨69 + 32 * S.C, ?_⟩
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (one_digit S), nat (eventually_ge_atTop 552), nat (eventually_ge_atTop (16 * C : ℝ)),
    nat (eventually_ge_atTop (S.C * S.a : ℝ)), nat (pow_le_exp 1 207)] with n digit big lC la le D D0 lD T k
  have n0 : (0 : ℝ) < n := by linarith
  have N2 : 2 ≤ n ^ 69 := le_trans (mod_cast (by linarith : (2 : ℝ) ≤ n)) (Nat.le_self_pow (by norm_num) n)
  choose! g v ht no using fun p m => (k p m).2.1
  have two (p) (m : p ∈ T) : 2 ≤ den (D * g p) := Nat.lt_of_le_of_ne (den_pos (mul_mem (natCast_mem E D) (h.mem (v p m)))) fun e =>
    no p m (den_dvd_iff.2 (by simpa using den_dvd_iff.1 e.symm.dvd))
  choose! B mem j near using fun p m => exists_base (two p m) N2
  rw [← Finset.sum_fiberwise_of_maps_to mem, pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun b m => digit b (Finset.mem_Icc.1 m).1 ?_ _ fun p m' => ?_).trans ?_
  · have : log b ≤ log (n ^ 69) := log_le_log (mod_cast two_pos.trans_le (Finset.mem_Icc.1 m).1) (mod_cast (Finset.mem_Icc.1 m).2)
    rw [log_pow] at this; push_cast at this ⊢; nlinarith [log_le_self n0.le]
  swap
  · rw [nsmul_eq_mul]; exact mul_le_mul (mod_cast by simp) (le_of_eq (by push_cast; ring)) (by positivity) (by positivity)
  obtain ⟨m, e⟩ := Finset.mem_filter.1 m'
  rw [← e]
  obtain ⟨χ, own, kill⟩ := exists_fraction (h.mem (v p m)) D (j p)
  obtain ⟨s, small, rep⟩ := rep _ (by linarith) _ (low_insert (h.mem (v p m)) (ht p m) D0 lD) χ 0
  refine ⟨?_, g p, v p m, s, exp (-(2 * n)) + |j p / den (D * g p) - (B p : ℝ)⁻¹|, ?_, ?_,
    near_add (rep _ (mem_insert ..)) own (le_of_eq (by ring_nf)), (count_mono _ (fun _ m => m.1.le) ?_).trans (k p m).2.2⟩
  · push_cast; rw [sq]; exact mul_le_mul la (k p m).1 (by positivity) n0.le
  · exact (sub_zero s ▸ small).trans (by gcongr 1; push_cast; nlinarith)
  · calc _ ≤ (n ^ 69) ^ 2 * ((n : ℝ) ^ 207)⁻¹ + 2 / (n ^ 69 : ℕ) := by
          rw [mul_add, exp_neg]; gcongr ?_ ^ 2 * ?_⁻¹ + ?_
          exacts [mod_cast (Finset.mem_Icc.1 (mem p m)).2, (one_mul (_ ^ 207 : ℝ) ▸ le).trans (by gcongr; linarith), near p m]
      _ = 3 / n * (((n ^ 2 : ℕ) : ℝ) ^ 34)⁻¹ := by push_cast; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one n0).2 (by linarith))
  · rintro q ⟨l, g, v, far⟩
    exact ⟨l, g, v, fun a => far (near_add (rep g (.inr ⟨h.mem v, a⟩)) (kill g a.2) (by simp))⟩

theorem lemma61 (h : S.Over E) (o : Ordinary S.values (height E) O)
    (short : ∀ η > 0, ∀ᶠ X in atTop, ∃ D : ℕ, 0 < D ∧ log D ≤ exp (η * X) ∧ ∀ q ∈ O, log q ≤ X → ∀ g ∈ S.values q, den g ∣ D) :
    ∃ D > 0, ∀ X, {p ∈ {p ∈ O | ∃ g ∈ S.values p, ¬den g ∣ D} | log p ≤ X}.ncard ≤ exp (X / 8) := by
  obtain ⟨M, few⟩ := sum_log_exceptional_primes_le h
  obtain ⟨A, ht⟩ := height_le_pow o 1
  obtain ⟨c, e⟩ : ∃ c : ℝ, c = 16 * (M + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [e]; positivity
  have lim := tendsto_nat_ceil_atTop.comp (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const c0))
  obtain ⟨X₀, ⟨D, D0, lD, dvd⟩, all⟩ := ((short c⁻¹ (by positivity)).and <| eventually_forall_ge_atTop.2 <| (sparse_le o.sparse).and <| (lim.eventually few).and <|
    ht.and <| (pow_lt_exp 1 A c0).and <| (pow_lt_exp 1 1 c0).and (pow_lt_exp (2 * 2 ^ M) 0 (c := 16) (by norm_num))).exists
  refine ⟨D, D0, ?_⟩
  set U := {p ∈ O | ∃ g ∈ S.values p, ¬den g ∣ D}
  have far {p} : p ∈ U → X₀ ≤ log p := fun ⟨m, g, v, no⟩ => le_of_not_ge fun l => no (dvd p m l g v)
  have key (k : ℕ) (X) : {p ∈ U | log p ≤ X ∧ p.1 < k}.ncard ≤ exp (X / 8) := by
    induction k generalizing X with
    | zero => simp [exp_nonneg]
    | succ k ih =>
    by_cases ex : ∃ p ∈ U, log p ≤ X ∧ p.1 = k
    swap; exact (count_mono X (fun _ m => m.2.1) (by rintro p ⟨a, b, c⟩; exact ⟨a, b, (Nat.le_of_lt_succ c).lt_of_ne fun e => ex ⟨p, a, b, e⟩⟩)).trans (ih X)
    obtain ⟨p, m, l, rfl⟩ := ex
    obtain ⟨-, few, ht, l₁, l₂, l₃⟩ := all _ (far m)
    simp only [one_mul, pow_one, pow_zero, mul_one, Function.comp_apply, id] at few l₁ l₂ l₃
    have P0 := log_prime_pos p
    have ceil := Nat.le_ceil (exp (log p / c))
    replace ht (q m l g v) := (ht q m l g v).trans (l₁.le.trans ceil)
    refine (ncard_le_of_sum (Jumps.finite X fun _ m => m.2.1) fun T sub =>
      few D D0 (lD.trans (le_trans (by rw [inv_mul_eq_div]; gcongr; exact far m) ceil)) T fun q k => ?_).trans ?_
    · obtain ⟨u, -, lt⟩ := sub q k
      have le : log q ≤ log p := log_le_log (mod_cast q.2.pos) (mod_cast Nat.le_of_lt_succ lt)
      have Q0 := log_prime_pos q
      refine ⟨by linarith, u.2.imp fun g ⟨v, no⟩ => ⟨v, ht q u.1 (by linarith) g v, no⟩, ?_⟩
      refine (ncard_le_add (Jumps.finite _ fun _ m => m.2.1) (Jumps.finite _ fun _ m => m.2) ?_).trans
        ((add_le_add (ih (log q)) (all _ (far u)).1).trans (by rw [two_mul]; gcongr; norm_num))
      rintro r ⟨lt, g, v, no⟩
      refine (em (r ∈ O)).imp (fun m => ⟨⟨m, g, v, fun d => no ⟨ht r m (by linarith) g v, d⟩⟩, lt.le, ?_⟩) fun m => ⟨m, by linarith⟩
      exact Nat.cast_lt.1 ((log_lt_log_iff (mod_cast r.2.pos) (mod_cast p.2.pos)).1 (lt.trans_le le))
    calc _ ≤ 2 * (2 * exp (log p / c)) ^ M := by gcongr; exact Nat.ceil_le_two_mul (by linarith [one_le_exp (x := log p / c) (by positivity)])
      _ = 2 * 2 ^ M * exp (M * log p / c) := by rw [mul_pow, ← exp_nat_mul]; ring_nf
      _ ≤ exp (log p / 16) * exp (log p / 16) :=
        mul_le_mul l₃.le (exp_le_exp.2 ((div_le_iff₀ c0).2 (by rw [e]; linarith))) (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add]; gcongr; linarith
  refine fun X => (count_mono X (fun _ m => m.2.1) ?_).trans (key (⌊exp X⌋₊ + 1) X)
  exact fun p ⟨a, b⟩ => ⟨a, b, Nat.lt_succ_of_le (Nat.le_floor ((log_le_iff_le_exp (mod_cast p.2.pos)).1 b))⟩

end FiniteCoverTheory.Generic.PrimeWeightArithmetic
