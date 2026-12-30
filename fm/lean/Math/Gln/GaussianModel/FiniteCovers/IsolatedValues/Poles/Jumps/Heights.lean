import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Defs

namespace FiniteCoverTheory.Isolation
open Real Set Filter
variable {α : Type*} {v : Nat.Primes → Finset α} {ht : α → ℝ}

namespace Jumps

theorem finite {S : Set Nat.Primes} (X : ℝ) (h : ∀ p ∈ S, log p ≤ X) : S.Finite := (finite_log_le X).subset h

theorem count_mono {S T : Set Nat.Primes} (X : ℝ) (f : ∀ p ∈ T, log p ≤ X) (h : S ⊆ T) : (S.ncard : ℝ) ≤ T.ncard :=
  mod_cast ncard_le_ncard h (finite X f)

theorem count_none {S : Set Nat.Primes} {B : ℝ} (b : 0 ≤ B) (h : ∀ p, p ∉ S) : S.ncard ≤ B := by simpa [eq_empty_of_forall_notMem h]

theorem ncard_le_add {S T U : Set Nat.Primes} (t : T.Finite) (u : U.Finite) (h : S ⊆ T ∪ U) : (S.ncard : ℝ) ≤ T.ncard + U.ncard :=
  mod_cast (ncard_le_ncard h (t.union u)).trans (ncard_union_le ..)

theorem ncard_le_of_sum {S : Set Nat.Primes} {B : ℝ} (f : S.Finite) (h : ∀ T : Finset Nat.Primes, (∀ p ∈ T, p ∈ S) → ∑ p ∈ T, log p ≤ B) :
    S.ncard ≤ 2 * B := by
  lift S to Finset Nat.Primes using f
  have := (S.card_nsmul_le_sum _ _ fun p _ => log_prime_ge p).trans (h S fun _ => id)
  rw [nsmul_eq_mul] at this
  rw [ncard_coe_finset]; linarith

theorem pow_lt_exp (B : ℝ) (n : ℕ) {c : ℝ} (h : 0 < c) : ∀ᶠ X in atTop, B * X ^ n < exp (X / c) := by
  filter_upwards [((isLittleO_pow_exp_pos_mul_atTop n (inv_pos.2 h)).const_mul_left B).def one_half_pos] with X l
  rw [inv_mul_eq_div, norm_of_nonneg (exp_pos _).le] at l
  linarith [le_norm_self (B * X ^ n), exp_pos (X / c)]

theorem exists_bound (v : Nat.Primes → Finset α) (ht : α → ℝ) (X : ℝ) : ∀ᶠ B in atTop, ∀ p : Nat.Primes, log p ≤ X → ∀ g ∈ v p, ht g ≤ B :=
  (finite_log_le X).eventually_all.2 fun p _ => (v p).eventually_all.2 fun _ _ => eventually_ge_atTop _

end Jumps
open Jumps

theorem FirstJumpProperty.height_le_two_pow (h : FirstJumpProperty v ht) : ∃ L : ℕ, ∀ (n : ℕ) (p : Nat.Primes), log p ≤ n + 1 → ∀ g ∈ v p, ht g ≤ 2 ^ (L * (n + 1)) := by
  obtain ⟨K, k, C, h⟩ := h
  obtain ⟨L, b, l, l2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    ((exists_bound v ht (max 1 (exp C))).and ((eventually_ge_atTop K).and (eventually_ge_atTop 2)))).exists
  use L
  simp only [pow_mul]
  generalize (2 : ℝ) ^ L = B at *
  have le (n : ℕ) : B ≤ B ^ (n + 1) := le_self_pow₀ (by linarith) (by simp)
  intro n
  induction n with
  | zero => simpa using fun p l => b p (le_max_of_le_left l)
  | succ n ih =>
    intro p hp g hg
    by_contra! c
    have n2 : (n : ℝ) + 1 + 1 ≤ B ^ (n + 1) :=
      le_trans (mod_cast (n + 1).lt_two_pow_self) (pow_le_pow_left₀ zero_le_two l2 _)
    have k0 : 0 < K := by linarith
    have m := le_max_left (B ^ (n + 1)) (ht g / (2 * K))
    have := le n
    push_cast at hp
    refine c.not_ge ((b p (le_max_of_le_right ?_) g hg).trans (le _))
    refine le_trans (by simp) ((h (max (B ^ (n + 1)) (ht g / (2 * K))) (by linarith) 1 ⟨le_rfl, by linarith⟩ {p} ?_).trans (by simp))
    simp only [Finset.mem_singleton, forall_eq]
    rw [pow_succ] at c
    refine ⟨by linarith, ⟨g, hg, ?_, (div_le_iff₀' (by positivity)).1 (le_max_right ..)⟩, ?_⟩
    · rw [mul_max_of_nonneg _ _ k0.le, show K * (ht g / (2 * K)) = ht g / 2 by field_simp]
      exact max_lt (by nlinarith) (by nlinarith)
    · refine count_none (exp_pos _).le fun q ⟨a, g, hg, l⟩ => ?_
      linarith [ih q (by linarith) g hg]

theorem FirstJumpProperty.dyadic (h : FirstJumpProperty v ht) : ∃ K ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ H ≥ K, ∀ s ∈ Icc 1 H, ∀ (j : ℕ) (S : Set Nat.Primes),
    (∀ p ∈ S, log p ≤ H ∧ (∃ g ∈ v p, ht g ∈ Ioc (K * H) (K * (2 ^ j * H))) ∧
      {q : Nat.Primes | log q ≤ log p - s ∧ ∃ g ∈ v q, H < ht g}.ncard ≤ exp (log p / 2)) → S.ncard ≤ j * (2 * exp (C * s)) := by
  obtain ⟨K, k, C, h⟩ := h
  refine ⟨K, k, max C 1, le_max_right .., fun H hH s hs j => ?_⟩
  induction j with intro S hS
  | zero => simp [eq_empty_of_forall_notMem (s := S) fun p m => by simpa using (hS p m).2.1]
  | succ j ih =>
    have l : H ≤ 2 ^ j * H := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    have f := finite H fun p m => (hS p m).1
    let U := {p | ∃ g ∈ v p, ht g ∈ Ioc (K * H) (K * (2 ^ j * H))}
    have a := ih (S ∩ U) fun p m => ⟨(hS p m.1).1, m.2, (hS p m.1).2.2⟩
    have b : (S \ U).ncard ≤ 2 * exp (C * s) := by
      refine ncard_le_of_sum (f.subset fun _ m => m.1) fun T t => h _ (le_trans hH l) s ⟨hs.1, hs.2.trans l⟩ T fun p m => ?_
      obtain ⟨a, ⟨g, hg, b, c⟩, d⟩ := hS p (t p m).1
      exact ⟨a.trans l, ⟨g, hg, not_le.1 fun n => (t p m).2 ⟨g, hg, b, n⟩, c.trans_eq (by ring)⟩,
        le_trans (count_mono (T := {q | log q ≤ log p - s ∧ ∃ g ∈ v q, H < ht g}) _ (fun _ m => m.1) fun q ⟨a, g, hg, b⟩ => ⟨a, g, hg, l.trans_lt b⟩) d⟩
    have c := exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left C 1) (zero_le_one.trans hs.1))
    rw [← ncard_inter_add_ncard_sdiff_eq_ncard S U f]
    push_cast; linarith

theorem FirstJumpProperty.exists_ordinary {ht : α → ℝ} (h : FirstJumpProperty v ht) : ∃ O, Ordinary v ht O := by
  obtain ⟨L, crude⟩ := h.height_le_two_pow
  obtain ⟨K, k, C, hC, h⟩ := h.dyadic
  obtain ⟨c, c0, c1, cC⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ C * c = 1 / 16 :=
    ⟨1 / (16 * C), by positivity, by gcongr; linarith, by field_simp⟩
  obtain ⟨n₀, big⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (16 * K)).and (pow_lt_exp (32 * L * exp C) 1 (c := 16) (by simp))))
  obtain ⟨N, N2, start, hN⟩ := ((eventually_ge_atTop 2).and (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (exists_bound v ht n₀)).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - c) (by linarith) (by linarith)).const_mul K).eventually_le_const (u := 1) (by simp)))).exists
  let Bad (X : ℝ) := {p : Nat.Primes | log p ≤ X ∧ ∃ g ∈ v p, log p ^ N < ht g}
  have key (n : ℕ) (l : n₀ ≤ n) : (Bad n).ncard ≤ exp (n / 8) := by
    induction n, l using Nat.le_induction with
    | base =>
      refine le_trans (count_mono 2 (fun _ => id) ?_) ((ncard_log_le 2).trans (exp_le_exp.2 (by linarith [(big _ le_rfl).1])))
      rintro p ⟨a, g, hg, b⟩
      exact (lt_of_pow_lt_pow_left₀ N zero_le_two (b.trans_le (start p a g hg))).le
    | succ n l ih =>
      obtain ⟨n1, n2⟩ := big n l
      have n3 : n / 2 ≤ (1 - c) * n := by nlinarith
      have H1 : n + 1 ≤ ((1 - c) * n) ^ N := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) N2)
      have := h (((1 - c) * n) ^ N) (by linarith) (1 + c * n) ⟨by nlinarith, by linarith⟩ (L * (n + 1)) {p ∈ Bad (n + 1) | n < log p} <| by
        rintro p ⟨⟨a, g, hg, b⟩, d⟩
        refine ⟨a.trans H1, ⟨g, hg, lt_of_le_of_lt ?_ b, (crude n p a g hg).trans ?_⟩, ?_⟩
        · grw [mul_pow, ← mul_assoc, hN, one_mul]; gcongr
        · rw [mul_left_comm]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le k (by linarith))
        · refine le_trans (count_mono n (fun _ m => m.1) fun q ⟨e, g, hg, f⟩ => ?_) (ih.trans (exp_le_exp.2 (by linarith)))
          exact ⟨by nlinarith, g, hg, lt_of_le_of_lt (pow_le_pow_left₀ (log_prime_pos q).le (by linarith) _) f⟩
      have a := ncard_le_add (S := Bad (n + 1)) (T := Bad n) (U := {p ∈ Bad (n + 1) | n < log p}) (finite _ fun _ m => m.1) (finite _ fun _ m => m.1.1)
        fun p m => (le_or_gt (log p) n).imp (⟨·, m.2⟩) (⟨m, ·⟩)
      rw [show C * (1 + c * n) = C + n / 16 by linear_combination n * cC, exp_add] at this
      have e : exp (n / 8) = exp (n / 16) * exp (n / 16) := by rw [← exp_add]; ring_nf
      push_cast at this ⊢
      grw [add_div, exp_add, ← add_one_le_exp (1 / 8)]
      have b := mul_le_mul_of_nonneg_right n2.le (exp_pos (n / 16)).le
      have d := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (show 0 ≤ L * exp C * exp (n / 16) by positivity)
      linarith
  refine ⟨{p | ∀ g ∈ v p, ht g ≤ log p ^ N}, ⟨exp ((n₀ + 1) / 8), fun X => ?_⟩, N, fun _ => id⟩
  rcases le_total X 0 with l | l
  · refine count_none (by positivity) fun p m => ?_
    linarith [m.2, log_prime_pos p]
  refine le_trans (count_mono (T := Bad (n₀ + ⌈X⌉₊ : ℕ)) _ (fun _ m => m.1) fun p m => ⟨?_, by simpa using m.1⟩) ((key (n₀ + ⌈X⌉₊) (by simp)).trans ?_)
  · exact m.2.trans ((Nat.le_ceil X).trans (by simp))
  · rw [← exp_add, exp_le_exp]; push_cast; linarith [Nat.ceil_lt_add_one l]

end FiniteCoverTheory.Isolation
