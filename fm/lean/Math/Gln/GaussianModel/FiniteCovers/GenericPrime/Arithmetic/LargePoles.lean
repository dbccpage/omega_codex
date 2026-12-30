import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.StrengthBounds
import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.CommonPrimePowers

namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes} {D : ℝ → ℕ}

theorem of_prime {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ p : Nat.Primes in cofinite, P (log p) := tendsto_log_prime.eventually h

theorem den_mul_dvd_den (D : ℕ) (g : ℝ) : den (D * g) ∣ den g := den_mul_dvd.2 (dvd_mul_right ..)

theorem den_mul_pos (D : ℕ) {g : ℝ} (h : g ∈ E) : 0 < den (D * g) := den_pos (mul_mem (natCast_mem E D) h)

theorem log_le_of_dvd {a b : ℕ} (pos : 0 < b) (h : a ∣ b) : log a ≤ log b :=
  log_le_log (mod_cast Nat.pos_of_dvd_of_pos h pos) (mod_cast Nat.le_of_dvd pos h)

theorem partDvd_rare {D : ℕ} (pos : 0 < D) (g : ℝ) : PartDvd (den (D * g)) (D * den (D * g)) (den g) := by
  obtain ⟨e, f, co, a, b⟩ := Nat.exists_coprime (den g) D
  generalize (den g).gcd D = c at a b
  have : den (D * g) = e := Nat.dvd_right_iff_eq.1 fun k => by
    rw [den_mul_dvd, a, b, ← mul_assoc, Nat.mul_dvd_mul_iff_right (Nat.pos_of_mul_pos_left (b ▸ pos)), co.dvd_mul_right]
  rw [this]
  exact ⟨f, Nat.coprime_iff_isRelPrime.1 co.symm, 1, by rw [a, b]; ring⟩

variable (S O) in
structure IsCommon (D : ℝ → ℕ) : Prop where
  pos (X) : 0 < D X
  dvd {X Y} : 0 ≤ X → X ≤ Y → D X ∣ D Y
  small : ∃ A : ℕ, ∀ᶠ X in atTop, log (D X) ≤ X ^ A
  deeper : ∀ᶠ p in cofinite, p ∈ O → ∀ g ∈ S.values p, ∀ d, d ∣ den g → ∃ T, weight T ≤ (log p)⁻¹ ∧
    ∀ q ∈ O, q ∉ T → log q ≤ 2 * log p → ∀ g' ∈ S.values q, PartDvd d (den g') (D (log p))

variable (h : S.Over E) (o : Ordinary S.values (height E) O)
include h o

theorem exists_common : ∃ D, IsCommon S O D := by
  classical
  obtain ⟨A, ht⟩ := o.le
  obtain ⟨B, ht'⟩ := height_le_pow o 2
  let N (q) := ∏ g ∈ S.values q with q ∈ O, den g
  have nz (q g) (m : g ∈ {g ∈ S.values q | q ∈ O}) : 0 < den g := den_pos (h.mem (Finset.mem_filter.1 m).1)
  have pos (q) : 0 < N q := Finset.prod_pos (nz q)
  refine ⟨common N (A + 2), common_pos _ _, common_dvd pos, ⟨_, log_common_le pos (A := B + 1) ?_⟩, ?_⟩
  · filter_upwards [ht', eventually_ge_atTop (S.V : ℝ), eventually_ge_atTop 0] with X ht big _ q l
    rw [Nat.cast_prod, log_prod fun g m => mod_cast (nz q g m).ne', pow_succ']
    refine (Finset.sum_le_card_nsmul _ _ (X ^ B) fun g m => ?_).trans ?_
    · rw [Finset.mem_filter] at m; exact (log_den_le (h.mem m.1)).trans (ht q m.2 l g m.1)
    · rw [nsmul_eq_mul]; gcongr; exact le_trans (mod_cast (Finset.card_filter_le ..).trans (S.card_values q)) big
  filter_upwards [of_prime (eventually_ge_atTop 2)] with p two m g v d dvd
  have g0 := den_pos (h.mem v)
  obtain ⟨T, w, k⟩ := exists_small_set_partDvd_common (B := A + 2) pos (log_prime_pos p).le (Nat.pos_of_dvd_of_pos dvd g0)
  refine ⟨T, le_of_mul_le_mul_left (w.trans ?_) (by positivity), fun q m no l g v => ?_⟩
  · calc _ ≤ log p * log p ^ A := by gcongr; exact (log_le_of_dvd g0 dvd).trans ((log_den_le (h.mem v)).trans (ht p m g v))
      _ = _ := by field_simp; ring
  obtain ⟨e, a, b⟩ := k q no l
  exact ⟨e, a, (Finset.dvd_prod_of_mem den (Finset.mem_filter.2 ⟨v, m⟩)).trans b⟩

theorem IsCommon.push (c : IsCommon S O D) {r r' : ℝ} (r0 : 0 ≤ r) (r1 : r' ≤ r) :
    ∀ᶠ p in cofinite, p ∈ O → ∀ g ∈ S.values p, 2 ≤ den (D (log p) * g) → ∀ j, ∃ s, IsPush S p g (den (D (log p) * g)) j r' s := by
  classical
  obtain ⟨C, part⟩ := exists_part E
  obtain ⟨A, ht⟩ := height_le_pow o 2
  filter_upwards [c.deeper, of_prime ht, of_prime (weight_sparse o.sparse r), of_prime (eventually_ge_atTop r),
    of_prime (pow_le_exp (16 * (C + 1)) 0), of_prime (pow_le_exp (16 * (C + 1) * (exp r * S.V)) A)] with p deep ht ⟨U, u, odd⟩ big l₁ l₂ m g v two j
  have p1 : (1 : ℝ) ≤ p := mod_cast p.2.pos
  have p0 := one_pos.trans_le p1
  obtain ⟨y, e⟩ : ∃ y : ℝ, p = 16 * (C + 1) * y := ⟨p / (16 * (C + 1)), by field_simp⟩
  rw [exp_log p0] at l₁ l₂
  replace l₁ : 1 ≤ y := le_of_mul_le_mul_left (pow_zero (log p) ▸ l₁.trans_eq e) (by positivity)
  replace l₂ : exp r * S.V * log p ^ A ≤ y := le_of_mul_le_mul_left ((mul_assoc ..).symm.trans_le (l₂.trans_eq e)) (by positivity)
  have le : p ≤ p * y := le_mul_of_one_le_right p0.le l₁
  let V := {q ∈ below (log p + r) | q ∈ O}.biUnion S.values
  have mem {g} : g ∈ V ↔ ∃ q : Nat.Primes, (log q ≤ log p + r ∧ q ∈ O) ∧ g ∈ S.values q := by simp [V]
  have low : Low E (p * y) V := by
    refine low_finset E (H := log p ^ A) (fun g k => ?_) ?_
    · obtain ⟨q, ⟨l, m⟩, v⟩ := mem.1 k
      exact ⟨h.mem v, ht q m (by linarith) g v⟩
    have a : V.card ≤ (below (log p + r)).card * S.V :=
      (Finset.card_biUnion_le_card_mul _ _ _ fun q _ => S.card_values q).trans (Nat.mul_le_mul_right _ (Finset.card_filter_le ..))
    have b := ncard_log_le (log p + r)
    rw [ncard_eq_toFinset_card _ (finite_log_le _), exp_add, exp_log p0] at b
    calc _ ≤ p * exp r * S.V * log p ^ A := by gcongr; exact (Nat.cast_le.2 a).trans (by push_cast; gcongr; exact b)
      _ ≤ _ := by nlinarith
  obtain ⟨s, small, ⟨k, own⟩, rest⟩ := part _ (p1.trans le) _ low _ _ j (c.pos (log p)) two g (mem.2 ⟨p, ⟨by linarith, m⟩, v⟩)
    ⟨1, isRelPrime_one_left, by rw [mul_one, mul_comm]; exact den_mul_dvd.1 dvd_rfl⟩ (partDvd_rare (c.pos _) g)
  obtain ⟨T, t, deep⟩ := deep m g v _ (den_mul_dvd_den (D (log p)) g)
  refine ⟨s, small.trans ?_, ⟨k, own.trans (by gcongr)⟩, T ∪ U, (weight_union T U).trans (by rw [div_eq_mul_inv]; linarith), fun q no l g v => ?_⟩
  · rw [rpow_def_of_pos two_pos, exp_le_exp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right half_le_log_two (by positivity))
    nlinarith [congrArg ((p : ℝ) * ·) e]
  rw [Finset.notMem_union] at no
  replace l := l.trans r1
  have m : q ∈ O := by_contra fun m => no.2 (odd q m l)
  have l := (abs_le.1 l).2
  obtain ⟨k, near⟩ := rest 0 g (mem.2 ⟨q, ⟨by linarith, m⟩, v⟩) (by simpa using deep q m no.1 (by linarith) g v)
  exact ⟨k, near.trans (by gcongr)⟩

variable (descends : Descends S E) (twisted : Twisted S)
include descends twisted

theorem IsCommon.rare_le (c : IsCommon S O D) : ∃ C ≥ 1, ∀ η > 0, ∀ᶠ p in cofinite, p ∈ O → ∀ R ≥ 0,
    (∀ q ∈ O, log q ≤ C * log p → ∀ g ∈ S.values q, log (den (D (log q) * g)) ≤ R) →
    ∀ g ∈ S.values p, log (den (D (log p) * g)) ≤ η * (log p + R) := by
  obtain ⟨C, two, ς, ς0, κ, κ0, strong⟩ := lemma22 h o descends
  obtain ⟨A, ht⟩ := o.le
  obtain ⟨B, small⟩ := c.small
  have C2 : (2 : ℝ) ≤ C := mod_cast two
  refine ⟨C * 2, by linarith, fun η η0 => ?_⟩
  obtain ⟨A', AA, lA⟩ := ((eventually_ge_atTop A).and (of_nat (eventually_ge_atTop η⁻¹))).exists
  obtain ⟨L, l, weak⟩ := ((of_nat (eventually_gt_atTop ((3 + κ⁻¹) / η))).and (twisted ς ς0 A')).exists
  obtain ⟨_, Cb, comb, r, rfl, weak⟩ := ((eventually_ge_atTop C).and weak).exists
  have sq : Tendsto (fun p : Nat.Primes => (p : ℕ) ^ 2) cofinite atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite)
  filter_upwards [sq.eventually (strong comb Cb (A + 1 + 2 * B)), weak, c.push h o (abs_nonneg r) (le_abs_self r),
    of_prime ((tendsto_id.const_mul_atTop (show (0 : ℝ) < C * 2 by positivity)).eventually small),
    of_prime (eventually_ge_atTop (C : ℝ)), of_prime (eventually_ge_atTop (L : ℝ))] with p strong weak push small lC lL m R R0 k g v
  by_contra! big
  have le : log (den (D (log p) * g)) ≤ log p ^ A :=
    (log_le_of_dvd (den_pos (h.mem v)) (den_mul_dvd_den ..)).trans ((log_den_le (h.mem v)).trans (ht p m g v))
  specialize push m g v
  generalize den (D (log p) * g) = d at big le push
  have P0 := log_prime_pos p
  have d0 : 0 < log d := lt_trans (by positivity) big
  have d2 : 2 ≤ d := Nat.one_lt_cast.1 ((log_pos_iff d.cast_nonneg).1 d0)
  have weak := weak g v d (le_trans ((le_inv_mul_iff₀ η0).2 (by nlinarith)) (mul_le_mul_of_nonneg_right lA d0.le))
    (le.trans (pow_le_pow_right₀ (by linarith) AA)) fun j _ => push d2 j
  have t₁ := log_le_log (by positivity) (Nat.cast_le.2 (Nat.pow_log_le_self 2 (x := d ^ L) (by positivity)))
  have t₂ := log_le_log (by positivity) (Nat.cast_le.2 (Nat.lt_pow_succ_log_self one_lt_two (d ^ L)).le)
  set t := Nat.log 2 (d ^ L)
  replace t₁ := (log_two_pow _).1.trans t₁
  replace t₂ := t₂.trans (log_two_pow _).2
  simp only [Nat.cast_pow, log_pow, Nat.cast_succ, Nat.cast_ofNat] at t₁ t₂
  rw [show log ((p : ℕ) ^ 2 : ℕ) = 2 * log p by simp] at strong
  have long : (3 + κ⁻¹) * (log p + R) ≤ t + 1 := calc
    _ ≤ L * η * (log p + R) := by gcongr; exact ((div_lt_iff₀ η0).1 l).le
    _ ≤ L * log d := by rw [mul_assoc]; gcongr
    _ ≤ _ := t₂
  have a₁ : 0 ≤ κ⁻¹ * R := by positivity
  have a₂ : 0 ≤ κ⁻¹ * log p := by positivity
  refine (strong t (D (C * 2 * log p)) (by linarith) ?_ (c.pos _) (small.trans ?_) fun q m l g v => ?_).not_gt weak
  · calc _ ≤ 2 * L * log d := by linarith
      _ ≤ 2 * log p * (2 * log p) ^ A := by gcongr; exact le.trans (by gcongr; linarith)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
  · refine le_trans ?_ (pow_le_pow_right₀ (m := 2 * B) (by linarith) (by omega))
    rw [pow_mul, id]; gcongr; nlinarith
  · rw [← mul_assoc] at l
    refine le_trans (log_le_of_dvd (den_mul_pos _ (h.mem v)) ?_) ((k q m l g v).trans ((inv_mul_le_iff₀ κ0).1 (by linarith)))
    exact den_mul_dvd.2 ((den_mul_dvd.1 dvd_rfl).trans (mul_dvd_mul_left _ (c.dvd (log_prime_pos q).le l)))

theorem IsCommon.proposition51 (c : IsCommon S O D) {ε : ℝ} (pos : 0 < ε) :
    ∃ B, ∀ p ∈ O, ∀ g ∈ S.values p, log (den (D (log p) * g)) ≤ B + ε * log p := by
  obtain ⟨C, C1, step⟩ := c.rare_le h o descends twisted
  obtain ⟨A, ht⟩ := o.le
  have le (p) (m : p ∈ O) (g) (v : g ∈ S.values p) : log (den (D (log p) * g)) ≤ log p ^ A :=
    (log_le_of_dvd (den_pos (h.mem v)) (den_mul_dvd_den ..)).trans ((log_den_le (h.mem v)).trans (ht p m g v))
  obtain ⟨K, k₁, k₂, k₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((1 + ε * C) / ε)).and (eventually_ge_atTop (2 * C ^ A)))).exists
  have step := step K⁻¹ (by positivity)
  obtain ⟨B, B0, small⟩ := ((eventually_cofinite.1 step).image fun p : Nat.Primes => log p ^ A).bddAbove.exists_ge 0
  have all (n : ℕ) : ∀ p ∈ O, ∀ g ∈ S.values p, log (den (D (log p) * g)) ≤ B + ε * log p + (1 / 2) ^ n * log p ^ A := by
    induction n with
    | zero => intro p m g v; linarith [le p m g v, mul_pos pos (log_prime_pos p)]
    | succ n ih =>
      intro p m g v
      have P0 := log_prime_pos p
      refine by_contra fun no => no ((le p m g v).trans ((small _ ⟨p, fun step => no ?_, rfl⟩).trans ?_))
      swap; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
      refine (step m (B + ε * (C * log p) + (1 / 2) ^ n * (C * log p) ^ A) (by positivity)
        (fun q m l g v => (ih q m g v).trans (by gcongr)) g v).trans ((inv_mul_le_iff₀ (by positivity)).2 ?_)
      calc _ = 1 * B + (1 + ε * C) / ε * (ε * log p) + 2 * C ^ A * ((1 / 2) ^ (n + 1) * log p ^ A) := by rw [mul_pow]; field_simp; ring
        _ ≤ _ := by rw [mul_add K, mul_add K]; gcongr
  refine ⟨B, fun p m g v => ge_of_tendsto' (x := atTop) ?_ fun n => all n p m g v⟩
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).mul_const (log p ^ A)).const_add (B + ε * log p)

theorem exists_short_den {η : ℝ} (pos : 0 < η) :
    ∀ᶠ X in atTop, ∃ D : ℕ, 0 < D ∧ log D ≤ exp (η * X) ∧ ∀ q ∈ O, log q ≤ X → ∀ g ∈ S.values q, den g ∣ D := by
  obtain ⟨D, c⟩ := exists_common h o
  obtain ⟨B, rare⟩ := c.proposition51 h o descends twisted (ε := η / 6) (by positivity)
  obtain ⟨A, small⟩ := c.small
  have lim := tendsto_id.const_mul_atTop pos
  filter_upwards [small, lim.eventually_ge_atTop (6 * B), lim.eventually_ge_atTop 3, pow_lt_exp 1 A (c := 3 / η) (by positivity)] with X small l₁ l₂ l₃
  dsimp only [id] at l₁ l₂
  rw [one_mul, show X / (3 / η) = η * X / 3 by field_simp] at l₃
  have le := Nat.floor_le (exp_pos (η * X / 3)).le
  refine ⟨⌊exp (η * X / 3)⌋₊.factorial * D X, mul_pos (Nat.factorial_pos _) (c.pos X), ?_, fun q m l g v => ?_⟩
  · generalize ⌊exp (η * X / 3)⌋₊ = n at le
    have a : log n.factorial ≤ exp (η * X / 3) * exp (η * X / 3) := (log_le_log (by positivity) (Nat.cast_le.2 n.factorial_le_pow)).trans <| by
      rw [Nat.cast_pow, log_pow]; gcongr; exact (log_le_self n.cast_nonneg).trans le
    have b : 2 ≤ exp (η * X / 3) := by linarith [add_one_le_exp (η * X / 3)]
    rw [Nat.cast_mul, log_mul (by positivity) (mod_cast (c.pos X).ne'), show exp (η * X) = exp (η * X / 3) ^ 3 by rw [← exp_nat_mul]; ring_nf]
    nlinarith
  refine (den_mul_dvd.1 dvd_rfl).trans (mul_dvd_mul ?_ (c.dvd (log_prime_pos q).le l))
  have d0 := den_mul_pos (D (log q)) (h.mem v)
  exact Nat.dvd_factorial d0 (Nat.le_floor ((log_le_iff_le_exp (mod_cast d0)).1 ((rare q m g v).trans (by nlinarith))))

end FiniteCoverTheory.Generic.PrimeWeightArithmetic
