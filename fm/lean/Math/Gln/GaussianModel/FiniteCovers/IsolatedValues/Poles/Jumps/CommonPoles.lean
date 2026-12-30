import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Heights

namespace FiniteCoverTheory.Isolation.Jumps
open Real Set Filter

theorem levels {Q : ℕ → Set Nat.Primes} (fin : ∀ p, ∃ n, ∀ l, p ∈ Q l → l ≤ n)
    (step : ∀ l, ∀ p ∈ Q l, (∀ (k : ℕ) (Y : ℝ) (S : Set Nat.Primes), (∀ q ∈ S, q ∈ Q k ∧ log q ≤ Y ∧ log q + 1 / (k + 1) < log p + 1 / (l + 1)) →
      S.ncard ≤ exp (Y / 4) / (k + 1)) → {q ∈ Q l | log q ≤ log p}.ncard ≤ exp (log p / 4) / (l + 1)) (l X) :
    {q ∈ Q l | log q ≤ X}.ncard ≤ exp (X / 4) / (l + 1) := by
  let Good (p : Nat.Primes) (l : ℕ) := {q ∈ Q l | log q ≤ log p}.ncard ≤ exp (log p / 4) / (l + 1)
  have red (k Y) (S : Set Nat.Primes) (h : ∀ q ∈ S, q ∈ Q k ∧ log q ≤ Y ∧ Good q k) : S.ncard ≤ exp (Y / 4) / (k + 1) := by
    rcases S.eq_empty_or_nonempty with rfl | n
    · simp; positivity
    obtain ⟨p, m, top⟩ := S.exists_max_image (fun p => log p) (finite Y fun q m => (h q m).2.1) n
    grw [← (h p m).2.1]
    exact le_trans (count_mono (T := {q ∈ Q k | log q ≤ log p}) _ (fun _ m => m.2) fun q m => ⟨(h q m).1, top q m⟩) (h p m).2.2
  refine red _ _ _ fun p m => ⟨m.1, m.2, by_contra fun n => ?_⟩
  let Φ (x : Nat.Primes × ℕ) := log x.1 + 1 / (x.2 + 1)
  have f : {x : Nat.Primes × ℕ | x.1 ∈ Q x.2 ∧ ¬Good x.1 x.2 ∧ Φ x ≤ Φ (p, l)}.Finite := by
    choose N hN using fin
    refine ((finite_log_le (Φ (p, l))).biUnion fun q _ => (finite_Iic (N q)).image (q, ·)).subset fun x m => ?_
    exact mem_biUnion (x := x.1) (le_trans (le_add_of_nonneg_right (by positivity)) m.2.2) ⟨x.2, hN _ _ m.1, rfl⟩
  obtain ⟨x, ⟨a, b, c⟩, least⟩ := exists_min_image _ Φ f ⟨(p, l), m.1, n, le_rfl⟩
  refine b (step _ _ a fun k Y S h => red _ _ _ fun q m => ?_)
  obtain ⟨d, e, g⟩ := h q m
  exact ⟨d, e, by_contra fun n => (least (q, k) ⟨d, n, g.le.trans c⟩).not_gt g⟩

variable {α A : Type*} [CommMonoidWithZero A] {v : Nat.Primes → Finset α} {O : Set Nat.Primes} {den : α → A} {deg : A → ℝ} {a b : A}

structure IsDegree (deg : A → ℝ) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a * b) = deg a + deg b
  unit : ∀ a, IsUnit a → deg a = 0
  prime : ∀ a, Prime a → 1 / 2 ≤ deg a

theorem partDvd_of_dvd (P : A) (h : a ∣ b) : PartDvd P a b := ⟨1, isRelPrime_one_left, by rwa [mul_one]⟩

variable [UniqueFactorizationMonoid A]

theorem IsDegree.nonneg (d : IsDegree deg) (h : a ≠ 0) : 0 ≤ deg a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ a u => exact (d.unit a u).ge
  | h₃ a p n hp ih => linarith [d.mul p a hp.ne_zero n, d.prime p hp, ih n]

theorem IsDegree.mono (d : IsDegree deg) (n : b ≠ 0) (h : a ∣ b) : deg a ≤ deg b := by
  obtain ⟨c, rfl⟩ := h
  linarith [d.mul a c (left_ne_zero_of_mul n) (right_ne_zero_of_mul n), d.nonneg (right_ne_zero_of_mul n)]

theorem IsDegree.pow (d : IsDegree deg) (h : Prime a) (n : ℕ) : n ≤ 2 * deg (a ^ n) := by
  induction n with
  | zero => simp [d.unit]
  | succ n ih => rw [pow_succ, d.mul _ _ (pow_ne_zero _ h.ne_zero) h.ne_zero]; push_cast; linarith [d.prime a h]

theorem partDvd_pow {P : A} (p : Prime P) {k : ℕ} (h : ¬P ^ (k + 1) ∣ a) : PartDvd P a (P ^ k) := by
  obtain ⟨n, e, c, rfl⟩ := WfDvdMonoid.max_power_factor (show a ≠ 0 by rintro rfl; simp at h) p.irreducible
  exact ⟨e, (p.irreducible.isRelPrime_iff_not_dvd.2 c).symm, mul_dvd_mul_right (pow_dvd_pow _ (not_lt.1 fun l => h ((pow_dvd_pow _ l).mul_right _))) _⟩

theorem not_common (h : SecondJumpProperty v O den deg) (d : IsDegree deg) {N : ℕ} (le : ∀ p ∈ O, ∀ g ∈ v p, den g ≠ 0 ∧ deg (den g) ≤ log p ^ N) :
    ∃ X₀ : ℝ, ∀ (P : A) (m : ℕ), Prime P → (∀ p ∈ O, log p ≤ X₀ → ∀ g ∈ v p, ¬P ^ (m + 1) ∣ den g) →
      ∀ X, {p | (p ∈ O ∧ ∃ g ∈ v p, P ^ (m + 1) ∣ den g) ∧ log p ≤ X}.ncard ≤ exp (X / 4) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨M, hM⟩ : ∃ M, M = N + N + 1 := ⟨_, rfl⟩
  obtain ⟨X₀, big⟩ := eventually_atTop.1 <| (h M).and <| (eventually_ge_atTop 100).and <| (eventually_ge_atTop (C : ℝ)).and <|
    (pow_lt_exp 2 M (c := 8) (by simp)).and (pow_lt_exp (2 * 4 ^ C) ((M + M) * C) (c := 8) (by simp))
  refine ⟨X₀, fun P m hP start X => ?_⟩
  let Q (l : ℕ) := {p | p ∈ O ∧ ∃ g ∈ v p, P ^ (m + l + 1) ∣ den g}
  have level {l p} : p ∈ Q l → l + 1 ≤ 2 * log p ^ N := fun ⟨o, g, hg, e⟩ => by
    have := d.pow hP (m + l + 1)
    push_cast at this
    linarith [d.mono (le p o g hg).1 e, (le p o g hg).2, m.cast_nonneg (α := ℝ)]
  refine (levels (Q := Q) (fun p => ⟨⌊2 * log p ^ N⌋₊, fun l m => Nat.le_floor (by linarith [level m])⟩) (fun l p hp ih => ?_) 0 X).trans (by simp)
  have hl := level hp
  obtain ⟨o, g, hg, e⟩ := hp
  obtain ⟨J, x1, xC, e1, e2⟩ := big (log p) (le_of_not_ge fun l => start p o l g hg ((pow_dvd_pow _ (by omega)).trans e))
  have dP := (d.mono (le p o g hg).1 ((dvd_pow_self P (by simp)).trans e)).trans (le p o g hg).2
  clear h big X
  generalize log p = X at *
  have X1 : 1 ≤ X := by linarith
  have XM : X ≤ X ^ M := le_self_pow₀ X1 (by omega)
  have s1 : (X ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have gap : (X ^ M)⁻¹ < 1 / (l + 1) - 1 / (l + 1 + 1) := by
    rw [show (1 / (l + 1) - 1 / (l + 1 + 1) : ℝ) = ((l + 1) * (l + 1 + 1) : ℝ)⁻¹ by field_simp; ring]
    gcongr
    calc ((l + 1) * (l + 1 + 1) : ℝ) ≤ (2 * X ^ N) * (2 * X ^ N + X ^ N) := by gcongr; exact one_le_pow₀ X1
      _ = X ^ (N + N) * 6 := by ring
      _ < _ := by rw [hM, pow_succ]; gcongr; linarith
  let T := {q | q ∈ Q l ∧ q ∉ Q (l + 1) ∧ log q ∈ Icc (X / 8) X}
  have fT : T.Finite := finite X fun _ m => m.2.2.2
  have hT : T.ncard ≤ 2 * (2 * X ^ M / ((X ^ M)⁻¹ * deg P)) ^ C := by
    refine ncard_le_of_sum fT fun S hS => J (P ^ (m + l)) P _ _ (pow_ne_zero _ hP.ne_zero) hP.ne_zero hP.irreducible.not_isUnit
      (XM.trans (by gcongr)) (dP.trans (pow_le_pow_right₀ X1 (by omega))) le_rfl ⟨le_rfl, s1⟩ (fun q o i g hg => ?_) S fun q hq => ?_
    · grw [(le q o g hg).2, pow_le_pow_left₀ (log_prime_pos q).le (show log q ≤ X * X by nlinarith [i.2]), mul_pow, ← pow_add]
      exact pow_le_pow_right₀ X1 (by omega)
    obtain ⟨⟨o, g, hg, e⟩, n, i⟩ := hS q hq
    rw [← pow_succ]
    refine ⟨o, i, ⟨g, hg, partDvd_pow hP fun e => n ⟨o, g, hg, e⟩, partDvd_of_dvd _ e⟩, ?_⟩
    refine (ncard_le_add (T := {r ∈ Q l | log r < log q}) (U := {r ∈ Q (l + 1) | log r ≤ log q + (X ^ M)⁻¹})
      (finite _ fun _ m => m.2.le) (finite _ fun _ m => m.2) ?_).trans ?_
    · rintro r ⟨o, a, g, hg, n⟩
      split_ifs at n with c
      exacts [.inl ⟨⟨o, g, hg, by_contra fun e => n (partDvd_pow hP e)⟩, c⟩, .inr ⟨⟨o, g, hg, by_contra fun e => n (partDvd_pow hP e)⟩, a⟩]
    have ih' (k) (S) (h) := (ih k (log q + 1) S h).trans (div_le_self (exp_pos _).le (by simp))
    refine (add_le_add (ih' l {r ∈ Q l | log r < log q} fun r ⟨a, b⟩ => ⟨a, by linarith, by linarith [i.2]⟩)
      (ih' (l + 1) {r ∈ Q (l + 1) | log r ≤ log q + (X ^ M)⁻¹} fun r ⟨a, b⟩ => ⟨a, by linarith, by push_cast; linarith [i.2]⟩)).trans ?_
    grw [← show (log q + 1) / 4 + 1 ≤ log q / 2 by linarith [i.1], exp_add, ← add_one_le_exp 1]
    linarith
  have small : T.ncard ≤ exp (X / 8) := by
    have := one_half_pos.trans_le (d.prime P hP)
    grw [hT, ← d.prime P hP, ← e2.le, pow_mul, mul_assoc, ← mul_pow]
    apply le_of_eq; congr 2; field_simp; ring
  have a := ih (l + 1) X {q ∈ Q (l + 1) | log q ≤ X} fun q ⟨a, b⟩ => ⟨a, b, by push_cast; linarith [show 0 < (X ^ M)⁻¹ by positivity]⟩
  have b := ncard_le_add (S := {q ∈ Q l | log q ≤ X}) (T := {q ∈ Q (l + 1) | log q ≤ X}) (finite _ fun _ m => m.2) (fT.union (finite_log_le (X / 8)))
    fun q ⟨a, b⟩ => (em (q ∈ Q (l + 1))).imp (⟨·, b⟩) fun n => (le_total (X / 8) (log q)).imp (⟨a, n, ·, b⟩) id
  have c := ncard_le_add fT (finite_log_le (X / 8)) subset_rfl
  have e : 2 * exp (X / 8) ≤ exp (X / 4) / (l + 1) - exp (X / 4) / (l + 1 + 1) := calc
    _ = exp (X / 8) * (2 * X ^ M) * (X ^ M)⁻¹ := by field_simp
    _ ≤ exp (X / 8) * exp (X / 8) * (1 / (l + 1) - 1 / (l + 1 + 1)) := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf
  push_cast at a
  linarith [ncard_log_le (X / 8)]

end FiniteCoverTheory.Isolation.Jumps
