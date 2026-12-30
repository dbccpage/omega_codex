import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RegularComb
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas

namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes}

def Setting.Over (S : Setting Z) (E : Subfield ℝ) : Prop := ∀ p ∈ S.Λ.good, ∀ z, S.Λ.IsPower p z → S.f z ∈ E

omit [NumberField E] in
theorem Setting.Over.mem (h : S.Over E) {q g} (m : g ∈ S.values q) : g ∈ E := by
  obtain ⟨good, y, c, rfl⟩ := S.mem_values.1 m
  exact h q good y (Local.isPower_of_isConj c)

namespace Integers

theorem half_le_log_two : 1 / 2 ≤ log 2 := log_prime_ge ⟨2, Nat.prime_two⟩

theorem log_two_pow (t : ℕ) : log (2 ^ t : ℕ) ∈ Icc (t / 2 : ℝ) t := by
  rw [Nat.cast_pow, log_pow]; push_cast
  constructor <;> nlinarith [half_le_log_two, log_le_sub_one_of_pos two_pos, t.cast_nonneg (α := ℝ)]

theorem pow_le_exp (C : ℝ) (A : ℕ) : ∀ᶠ x in atTop, C * x ^ A ≤ exp x :=
  ((isLittleO_pow_exp_atTop (n := A)).const_mul_left C).eventuallyLE.mono fun _ h => (le_abs_self _).trans (by simpa using h)

theorem log_pow_le (C : ℝ) (A : ℕ) : ∀ᶠ x in atTop, C * log x ^ A ≤ x := by
  filter_upwards [tendsto_log_atTop.eventually (pow_le_exp C A), eventually_gt_atTop 0] with x h p
  rwa [exp_log p] at h

theorem sparse_le {A} (h : Sparse A) : ∀ᶠ X in atTop, {p ∈ A | log p ≤ 2 * X}.ncard ≤ exp (X / 2) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [eventually_ge_atTop (4 * C)] with X l
  calc _ ≤ _ := h _
    _ ≤ exp (X / 4) * exp (2 * X / 8) := by gcongr; linarith [add_one_le_exp (X / 4)]
    _ = _ := by rw [← exp_add]; ring_nf

theorem quiet (h : Sparse Oᶜ) : ∀ᶠ Q in atTop, ∀ k η A,
    (∀ q ∈ O, log q ∈ Icc (log Q - 1) (S.C * log Q) → ∀ g ∈ S.values q, k.Silent η A g) → FewDeviatingPrimes S.Λ S.f k η A Q S.C := by
  obtain ⟨C, h⟩ := h
  filter_upwards [eventually_ge_atTop (2 * C), eventually_gt_atTop 0] with Q l pos k η A silent x ⟨x1, x2⟩
  have sub : {q ∈ deviatingPrimes S.Λ S.f k η A | (q : ℝ) ≤ x} ⊆ {q | log q ≤ log Q - 1} ∪ {q ∈ Oᶜ | log q ≤ log x} := by
    rintro q ⟨m, le⟩
    obtain ⟨g, m, n⟩ := S.mem_loud_iff_exists_not_silent.1 m
    have le := log_le_log (mod_cast q.2.pos) le
    refine (le_total (log q) (log Q - 1)).imp_right fun ge => ⟨fun o => n (silent q o ⟨ge, le.trans ?_⟩ g m), le⟩
    rw [← log_pow]; exact log_le_log (by linarith) x2
  have all := (Nat.cast_le (α := ℝ)).2 <|
    (ncard_le_ncard sub ((finite_log_le _).union ((finite_log_le _).subset fun _ m => m.2))).trans (ncard_union_le ..)
  have one : 1 ≤ x ^ (1 / 4 : ℝ) := one_le_rpow x1 (by norm_num)
  have low : exp (log Q - 1) ≤ Q / 2 := by rw [exp_sub, exp_log pos]; gcongr; linarith [add_one_le_exp 1]
  have high : C * exp (log x / 8) ≤ Q / 2 * x ^ (1 / 4 : ℝ) := by
    rw [rpow_def_of_pos (by linarith)]; gcongr <;> linarith [log_nonneg x1]
  push_cast at all
  nlinarith [h (log x), ncard_log_le (log Q - 1)]

theorem height_le_pow (o : Ordinary S.values (height E) O) (C : ℝ) :
    ∃ A : ℕ, ∀ᶠ X in atTop, ∀ q ∈ O, log q ≤ C * X → ∀ g ∈ S.values q, height E g ≤ X ^ A := by
  obtain ⟨A, h⟩ := o.le
  refine ⟨2 * A, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 0] with X l pos q m le g v
  rw [pow_mul]; exact (h q m g v).trans (pow_le_pow_left₀ (log_prime_pos q).le (by nlinarith) _)

theorem exists_fewDeviatingPrimes (h : S.Over E) (o : Ordinary S.values (height E) O) {D : ℕ} (d : 0 < D) :
    ∃ C A : ℕ, 8 ≤ C ∧ ∀ᶠ Q in atTop, ∀ (n B : ℕ) [NeZero B] (η : ℝ), C * log B ≤ n → log Q ^ A ≤ n →
      (∀ q ∈ O, log q ∈ Icc (log Q - 1) (S.C * log Q) → ∀ g ∈ S.values q, 2 + log (den (D * g)) ≤ η ∨ den g ∣ D ∧ Q⁻¹ ^ 2 ≤ η) →
      Q ^ S.C ≤ 2 ^ n ∧ ∀ n', ∃ U, IsRangeCovering U n n' ∧ FewDeviatingPrimes S.Λ S.f (.lead B) η U Q S.C := by
  obtain ⟨C, sweep⟩ := exists_sweep E
  obtain ⟨A, ht⟩ := height_le_pow o S.C
  refine ⟨C + 8, A + 2, by omega, ?_⟩
  have two : (2 : ℝ) ≤ S.C := mod_cast S.rules.two_le
  filter_upwards [quiet (S := S) o.sparse, tendsto_log_atTop.eventually ht, eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (log D), tendsto_log_atTop.eventually_ge_atTop ((C + 8) * S.C)] with Q quiet ht pos one lD big n B _ η lB ln vals
  have c : (0 : ℝ) ≤ C := C.cast_nonneg
  obtain ⟨H, e⟩ : ∃ H : ℝ, n = (C + 8) * H := ⟨n / (C + 8), by field_simp⟩
  have key : S.C * log Q * log Q ^ A ≤ H := le_of_mul_le_mul_left (a := (C + 8 : ℝ)) (calc
    _ = (C + 8) * S.C * log Q ^ (A + 1) := by ring
    _ ≤ log Q * log Q ^ (A + 1) := by gcongr
    _ ≤ _ := by rwa [← pow_succ', ← e]) (by positivity)
  have l1 : S.C * log Q ≤ H := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)).trans key
  have l2 : log Q ^ A ≤ H := (le_mul_of_one_le_left (by positivity) (by nlinarith)).trans key
  have l3 : 2 * log Q ≤ H := by nlinarith
  obtain ⟨U, sw, silent⟩ := sweep H (by linarith) n D (by linarith) d (by linarith)
  refine ⟨?_, fun n' => ⟨U, sw n', quiet _ _ _ fun q m l g v => silent B ?_ g (h.mem v) ((ht q m l.2 g v).trans l2) η ?_⟩⟩
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    nlinarith [mul_le_mul_of_nonneg_left half_le_log_two n.cast_nonneg]
  · exact le_of_mul_le_mul_left (a := (C + 8 : ℝ)) (by rw [← e]; exact_mod_cast lB) (by positivity)
  · refine (vals q m l g v).imp_right (.imp_right (le_trans ?_))
    rw [← le_log_iff_exp_le (by positivity), log_pow, log_inv]; push_cast; linarith

theorem lead_le {B n : ℕ} [NeZero B] (h : 8 * log B ≤ n) : (B : ℝ) ≤ 2 ^ (n / 4 : ℝ) := by
  rw [le_rpow_iff_log_le (mod_cast NeZero.pos B) two_pos]
  nlinarith [mul_le_mul_of_nonneg_left half_le_log_two n.cast_nonneg]

theorem tame_lead {B n : ℕ} [NeZero B] (h : 8 * log B ≤ n) : (ReadingData.lead B).Tame n := ReadingData.tame_word ⟨mod_cast NeZero.pos B, lead_le h⟩

theorem full_lead {B n : ℕ} [NeZero B] (h : 8 * log B ≤ n) (l : 4 * S.C ≤ log B) : (ReadingData.lead B).Full n ((ReadingData.lead B).cap / S.C) := by
  have two : (2 : ℝ) ≤ S.C := mod_cast S.rules.two_le
  refine ReadingData.full_word ⟨le_rfl, lead_le h⟩ (le_trans (b := 4) ?_ (by rwa [ReadingData.cap_word, le_div_iff₀ (by linarith)]))
  exact mul_le_of_le_one_right (by norm_num) (rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity)))

end Integers
end FiniteCoverTheory.Isolation
