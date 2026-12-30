import Gln.GaussianModel.FiniteCovers.GenericPrime.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Sweeps
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Heights

namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes}

theorem den_mul_dvd {g : ℝ} {D k : ℕ} : den (D * g) ∣ k ↔ den g ∣ k * D := by rw [den_dvd_iff, den_dvd_iff, Nat.cast_mul, mul_assoc]

theorem of_nat {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n := tendsto_natCast_atTop_atTop.eventually h

theorem of_log {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P (log n) := of_nat (tendsto_log_atTop.eventually h)

variable (S E) in
inductive Reach (C t : ℕ) : ℕ → ℝ → Prop
  | base : Reach C t (C * t) 0
  | step {n' n d s} : Reach C t n' s → IsStage S E C n' n d → Reach C t n (s + (d / t) ^ (1 / 4 : ℝ))

theorem descend (h : Descends S E) : ∃ C ≥ (2 : ℕ), ∃ ς > 0, ∀ c : Comb, C ≤ c.b → ∀ᶠ t : ℕ in atTop, ∀ n s,
    Reach S E C t n s → s ≤ ς → ς ≤ S.strength c (.lead (2 ^ t)) n := by
  obtain ⟨C, two, ς, pos, h⟩ := h
  refine ⟨C, two, ς, pos, fun c l => (h c l).mono fun t h n s r => ?_⟩
  obtain ⟨k, N, d, a, b, rfl, rfl⟩ : ∃ (k : ℕ) (N : ℕ → ℕ) (d : ℕ → ℝ), N 0 = C * t ∧ (∀ j < k, IsStage S E C (N j) (N (j + 1)) (d j)) ∧
      N k = n ∧ ∑ j ∈ Finset.range k, (d j / t) ^ (1 / 4 : ℝ) = s := by
    induction r with
    | base => exact ⟨0, fun _ => C * t, 0, by simp⟩
    | @step n' n e s _ st ih =>
      obtain ⟨k, N, d, a, b, rfl, rfl⟩ := ih
      refine ⟨k + 1, fun j => if j ≤ k then N j else n, fun j => if j < k then d j else e, by simpa, fun j l => ?_, by simp, ?_⟩
      · obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 l
        · simpa [l, l.le] using b j l
        · simpa
      · simp only [Finset.sum_range_succ, lt_irrefl, ite_false, add_left_inj]
        exact Finset.sum_congr rfl fun j m => by rw [ite_eq_left (Finset.mem_range.1 m)]
  exact h k N d a b

variable (h : S.Over E) (o : Ordinary S.values (height E) O)
include h o

theorem stage (C : ℕ) : ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (n' D : ℕ) (d : ℝ), 2 * n' ≤ n → log n ^ A ≤ n' → 0 < D → log D ^ 2 ≤ n' → 0 ≤ d →
    (∀ q ∈ O, log q ≤ C * log n → ∀ g ∈ S.values q, log (den (D * g)) ≤ d) → IsStage S E C n' n d := by
  obtain ⟨A, ht⟩ := height_le_pow o C
  obtain ⟨K, few⟩ := o.sparse
  refine ⟨A * 2 + C, ?_⟩
  filter_upwards [of_log ht, of_log (eventually_ge_atTop 1), of_nat (eventually_ge_atTop K)] with n ht one big n' D d two l pos lD d0 k
  refine ⟨two, (pow_le_pow_right₀ one (by omega)).trans l, d0, D, pos, le_sqrt_of_sq_le lD, fun x ⟨x1, x2⟩ => ?_⟩
  refine (count_mono (log x) (fun _ m => m.2) ?_).trans ((few (log x)).trans ?_)
  · rintro q ⟨le, g, v, no⟩
    have le := log_le_log (mod_cast q.2.pos) le
    have le' : log q ≤ C * log n := le.trans (log_pow .. ▸ log_le_log (by linarith) x2)
    refine ⟨fun m => no ⟨h.mem v, (ht q m le' g v).trans (le_sqrt_of_sq_le ?_), k q m le' g v⟩, le⟩
    rw [← pow_mul]; exact (pow_le_pow_right₀ one (by omega)).trans l
  · rw [rpow_def_of_pos (by linarith)]; gcongr; linarith [log_nonneg x1]

variable (descends : Descends S E)
include descends

theorem lemma22 : ∃ C ≥ (2 : ℕ), ∃ ς > 0, ∃ κ > (0 : ℝ), ∀ c : Comb, C ≤ c.b → ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t D : ℕ, log n ≤ t → t ≤ log n ^ M →
    0 < D → log D ≤ log n ^ M → (∀ q ∈ O, log q ≤ C * log n → ∀ g ∈ S.values q, log (den (D * g)) ≤ κ * t) →
    ς ≤ S.strength c (.lead (2 ^ t)) n := by
  obtain ⟨C, two, ς, pos, down⟩ := descend descends
  obtain ⟨A, st⟩ := stage h o C
  obtain ⟨B, ht⟩ := o.le
  refine ⟨C, two, ς, pos, (ς / 2) ^ 4, by positivity, fun c l M => ?_⟩
  obtain ⟨N, e⟩ : ∃ N, N = M * 2 + A + 2 := ⟨_, rfl⟩
  have C1 : (1 : ℝ) ≤ C := mod_cast by omega
  have low : ∀ᶠ t : ℕ in atTop, IsStage S E C (C * t) (t ^ N) ((ς / 2) ^ 4 * t) := by
    filter_upwards [(tendsto_pow_atTop (n := N) (by omega)).eventually st, eventually_ge_atTop (2 * C), of_nat (log_pow_le (N ^ A) A),
      of_nat (log_pow_le ((C * N) ^ B / (ς / 2) ^ 4) B)] with t st big l₁ l₂
    refine st _ 1 _ (le_trans (b := t ^ 2) (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega))) ?_ one_pos (by simp; positivity)
      (by positivity) fun q m le g v => ?_
    · push_cast; rw [log_pow, mul_pow]; exact l₁.trans (le_mul_of_one_le_left t.cast_nonneg C1)
    rw [Nat.cast_pow, log_pow, ← mul_assoc] at le
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), ← mul_pow] at l₂
    rw [Nat.cast_one, one_mul]
    exact (log_den_le (h.mem v)).trans ((ht q m g v).trans ((pow_le_pow_left₀ (log_prime_pos q).le le _).trans l₂))
  obtain ⟨t₀, low⟩ := eventually_atTop.1 (low.and (down c l))
  filter_upwards [st, of_log (eventually_ge_atTop (t₀ : ℝ)), of_log (eventually_ge_atTop 1), of_nat (log_pow_le 2 (M * N))]
    with n st big one small t D ge le D0 lD k
  obtain ⟨low, down⟩ := low t (mod_cast big.trans ge)
  have t1 := one.trans ge
  have key (j) (l : j ≤ N) : log n ^ j ≤ (t ^ N : ℕ) := by push_cast; exact (pow_le_pow_right₀ one l).trans (by gcongr)
  refine down n _ ((Reach.base.step low).step (st _ D _ ?_ (key _ (by omega)) D0 ?_ (by positivity) k)) ?_
  · rw [← Nat.cast_le (α := ℝ)]; push_cast; exact le_trans (by rw [pow_mul]; gcongr) small
  · exact le_trans (by rw [pow_mul]; gcongr) (key (M * 2) (by omega))
  · rw [mul_div_cancel_right₀ _ (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem lemma63 {D : ℕ} (D0 : 0 < D) (dvd : ∀ q ∈ O, ∀ g ∈ S.values q, den g ∣ D) :
    ∃ C : ℕ, ∃ ς > 0, ∀ c : Comb, C ≤ c.b → ∀ᶠ t : ℕ in atTop, ∀ n ≥ C * t, ς ≤ S.strength c (.lead (2 ^ t)) n := by
  obtain ⟨C, two, ς, pos, down⟩ := descend descends
  obtain ⟨A, st⟩ := stage h o C
  have st : ∀ᶠ n : ℕ in atTop, ∀ n', 2 * n' ≤ n → n ≤ 4 * n' → IsStage S E C n' n 0 := by
    filter_upwards [st, of_nat (log_pow_le 4 A), of_nat (eventually_ge_atTop (4 * log D ^ 2))] with n st a b n' l g
    have g : (n : ℝ) ≤ 4 * n' := mod_cast g
    refine st n' D 0 l (by linarith) D0 (by linarith) le_rfl fun q m _ g v => ?_
    simp [Nat.dvd_one.1 (den_mul_dvd.2 ((dvd q m g v).mul_left 1))]
  refine ⟨2 * C, ς, pos, fun c l => ?_⟩
  filter_upwards [down c (by omega), eventually_forall_ge_atTop.2 st, eventually_gt_atTop 0] with t down st t0 n l
  refine down n 0 ?_ pos.le
  rw [mul_assoc] at l
  have : t ≤ C * t := by nlinarith
  induction n using Nat.strong_induction_on with | _ n ih =>
  obtain a | a := le_total n (4 * (C * t))
  · simpa using Reach.base.step (st n (by omega) _ l a)
  · simpa using (ih (n / 2) (by omega) (by omega)).step (st n (by omega) _ (by omega) (by omega))

end FiniteCoverTheory.Generic.PrimeWeightArithmetic
