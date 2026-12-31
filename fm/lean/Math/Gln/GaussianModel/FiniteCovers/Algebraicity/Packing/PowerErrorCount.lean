import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.FixedIndex
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.DitheredCells
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Packing
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags Real Filter Topology

section
variable {f : ℝ → ℝ} (h : Antitone f) {a b : ℝ}
include h

theorem le_integral (le : a ≤ b) : (b - a) * f b ≤ ∫ t in a..b, f t := by
  simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le intervalIntegrable_const
    h.intervalIntegrable fun t k => h k.2

theorem integral_le (le : a ≤ b) : ∫ t in a..b, f t ≤ (b - a) * f a := by
  simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) le h.intervalIntegrable
    intervalIntegrable_const fun t k => h k.1

theorem integral_add (a b c : ℝ) : (∫ t in a..b, f t) + ∫ t in b..c, f t = ∫ t in a..c, f t :=
  intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable

theorem sum_le_integral (pos : 0 ≤ f 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i + 1) / (n + 2))) / (n + 2) ≤ ∫ t in 0..1, f t := by
  have key (k : ℕ) : (∑ i ∈ Finset.range k, f ((i + 1) / (n + 2))) / (n + 2) ≤ ∫ t in 0..k / (n + 2), f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← integral_add h 0 (k / (n + 2)), Nat.cast_succ]
      linear_combination ih + le_integral h (a := k / (n + 2)) (b := (k + 1) / (n + 2)) (by gcongr; simp)
  have le : (n / (n + 2) : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  linarith [key n, integral_add h 0 (n / (n + 2)) 1, le_integral h le, mul_nonneg (sub_nonneg.2 le) pos]

end

variable {X : Type} [AddCommGroup X] {S : System} {B : ℕ} {Z : S.Flag X} {ρ : ℝ}

def miss (S : System) (B : ℕ) (Z : S.Flag X) (t : ℝ) (x : X) : ℝ :=
  moved S (slide fun b : Fin B => b.1 • x) (S.oplus (S.whole _ (-t)) Z)

def logCount (S : System) (B : ℕ) (Z : S.Flag X) (ρ t : ℝ) : ℝ := log {x | miss S B Z t x ≤ ρ}.ncard

variable [Finite X] [NeZero B]

theorem miss_zero (t : ℝ) : miss S B Z t 0 = 0 := by
  rw [miss, moved, show (slide fun b : Fin B => b.1 • (0 : X)) = .refl _ by ext <;> simp, S.move_refl, dist_self]

theorem miss_mono (hS : S.Exact) (x : X) : Monotone (miss S B Z · x) := fun t t' le => by
  have fix : S.move (slide fun b : Fin B => b.1 • x) (S.oplus (S.whole _ 1) 0) = S.oplus (S.whole _ 1) 0 := by
    rw [← S.read_bot, ← S.read_top, S.oplus_read isReading_bot isReading_top, S.move_read _ (isReading_bot.prod isReading_top)]
    rfl
  have e : S.oplus (S.whole (Fin B) (-t)) Z = (S.oplus (S.whole _ (-t')) Z + ((t' - t : ℝ) • S.oplus (S.whole _ 1) 0)) := by
    rw [S.dil_oplus, S.oplus_add_oplus₂ _ _ _ _ hS, S.dil_whole _ (sub_nonneg.2 le), S.whole_add_whole]
    simp [sub_eq_add_neg]
  simp only [miss, moved]
  rw [e, S.move_add₂, S.move_dil, fix]
  exact (dist_coneAdd_le₂ ..).trans (by simp)

theorem ncard_pos (h : 0 ≤ ρ) (t : ℝ) : (0 : ℝ) < {x | miss S B Z t x ≤ ρ}.ncard :=
  Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨0, (miss_zero t).trans_le h⟩)

theorem logCount_anti (hS : S.Exact) (h : 0 ≤ ρ) : Antitone (logCount S B Z ρ) := fun _ _ le =>
  log_le_log (ncard_pos h _) (Nat.cast_le.2 (Set.ncard_le_ncard fun x => (miss_mono hS x le).trans))

theorem logCount_le (h : 0 ≤ ρ) (t : ℝ) : |logCount S B Z ρ t| ≤ log (Nat.card X) :=
  (abs_of_nonneg (log_natCast_nonneg _)).trans_le (log_le_log (ncard_pos h _) (Nat.cast_le.2 (Set.ncard_le_card _)))

theorem slack {C : ℕ} (hC : C ≠ 0) : ∀ᶠ u : ℝ in atTop, ∃ δ > 0, δ * u ^ 10 ≤ 1 ∧ δ * (4 * u ^ 10) ^ C ≤ 1 ∧
    4 * exp (2 * u ^ 8 / 2 - u ^ 10) ≤ (δ / 8) ^ 2 ∧ u / exp u ≤ δ ^ 8 ∧
    ∀ l, 1 ≤ l → 10000 * √(2 * (δ ^ 8 * (2 * u ^ 8 * l) + 3 * √(δ ^ 8))) ≤ √l * δ / 8 := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (10 * C)).comp
    (tendsto_id.atTop_div_const (r := (9 : ℝ)) (by norm_num))).const_mul ((4 * 9 ^ 10) ^ C)
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const one_pos, eventually_ge_atTop (10 ^ 12)] with u a big
  have u1 : 1 ≤ u := by linarith
  replace a : exp (-(u / 9)) * (4 * u ^ 10) ^ C ≤ 1 := le_of_eq_of_le (by
    simp only [Function.comp, id]
    rw [pow_mul, ← mul_assoc, ← mul_pow, mul_comm]; congr 2; ring) a
  have p : exp (-u) = exp (-(u / 9)) ^ 9 := by rw [← exp_nat_mul]; ring_nf
  have δ0 := exp_pos (-(u / 9))
  generalize exp (-(u / 9)) = δ at *
  have ten : δ * u ^ 10 ≤ 1 := le_trans (by
    gcongr
    exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (le_self_pow₀ (by linarith [one_le_pow₀ u1 (n := 10)]) hC)) a
  have one : δ * u ≤ 1 := le_trans (by gcongr; exact le_self_pow₀ u1 (by norm_num)) ten
  have sm : δ * 10 ^ 12 ≤ 1 := le_trans (by gcongr) one
  have δ1 : δ ≤ 1 := by linarith
  refine ⟨δ, δ0, ten, a, ?_, ?_, fun l hl => le_of_sq_le_sq ?_ (by positivity)⟩
  · have : 2 * u ^ 8 / 2 - u ^ 10 ≤ -u := by
      linarith [le_self_pow₀ u1 (n := 8) (by norm_num), mul_le_mul_of_nonneg_right (show 2 ≤ u ^ 2 by nlinarith) (pow_pos (one_pos.trans_le u1) 8).le]
    grw [this, p, pow_le_pow_of_le_one δ0.le δ1 (show 3 ≤ 9 by norm_num)]
    linarith [mul_le_mul_of_nonneg_right sm (sq_nonneg δ), sq_nonneg δ]
  · rw [div_eq_mul_inv, ← exp_neg, p]
    linear_combination δ ^ 8 * one
  · have l0 : 0 ≤ l := by linarith
    have eight : δ * (u ^ 8 * (10 ^ 12) ^ 2) ≤ 1 := le_trans (by rw [show u ^ 10 = u ^ 8 * u ^ 2 by ring]; gcongr) ten
    rw [mul_pow, sq_sqrt (by positivity), div_pow, mul_pow, sq_sqrt l0, show √(δ ^ 8) = δ ^ 4 by
      rw [← sqrt_sq (pow_pos δ0 4).le]; ring_nf]
    grw [pow_le_pow_of_le_one δ0.le δ1 (show 3 ≤ 8 by norm_num),
      (pow_le_pow_of_le_one δ0.le δ1 (show 3 ≤ 4 by norm_num)).trans (le_mul_of_one_le_right (by positivity) hl)]
    have k := mul_nonneg l0 (sq_nonneg δ)
    linarith [mul_le_mul_of_nonneg_right eight k, mul_le_mul_of_nonneg_right sm k]

abbrev cellFlag (N : System) (q : Setoid X) : N.Flag X := (N.read q + N.whole X (-1))

theorem eventually_count : ∀ᶠ u : ℝ in atTop, ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ} {Λ : ℝ → Rule N S α}
    {X : Type} [AddCommGroup X] [Finite X] {q : α → Setoid X} {B r : ℕ} [NeZero B], N.Exact → S.Exact → IsFlow μ Λ →
    (∀ a, IsCell (q a) r) → r ≤ u → log (Nat.card X) ≤ u ^ 9 → u ≤ log B → log B ≤ u ^ 9 →
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧
      log (Nat.card X) - ∑ a, μ a * ent (q a) - 2 * r * log B - 5 * u ^ 7 ≤
        ∫ t in 0..1, logCount S B (blend Λ s X fun a => cellFlag N (q a)) (3 * u ^ 3) t := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 421 ≤ C := ⟨_, le_rfl⟩
  filter_upwards [slack (C := C) (by omega), eventually_ge_atTop (10 ^ 6)]
  rintro u ⟨δ, δ0, ten, δ1, tail, hη, fano⟩ big N S α _ μ Λ X _ _ q B r _ hN hS f cell ru hX lo hi
  have u1 : 1 ≤ u := by linarith
  have := Fintype.ofFinite X
  have Φ := f.mean one_pos
  have pw {a b : ℕ} (h : a < b) : 10 ^ 6 * u ^ a ≤ u ^ b := by grw [big, ← pow_succ']; exact pow_le_pow_right₀ u1 h
  obtain ⟨n, n0, n1⟩ : ∃ n : ℕ, n ≤ u ^ 2 ∧ u ^ 2 ≤ n + 2 :=
    ⟨_, Nat.floor_le (sq_nonneg u), by linarith [Nat.lt_floor_add_one (u ^ 2)]⟩
  rw [Nat.card_eq_fintype_card] at hX ⊢
  obtain ⟨m, s, one, hs⟩ := fixed_index n (ε := (u ^ 2)⁻¹) (by positivity) hC X B (2 * u ^ 8) (u ^ 10) δ (δ ^ 8) (by linarith only [lo, u1])
    (by rw [inv_inv]; exact pow_le_pow_right₀ u1 (by norm_num)) (one_le_pow₀ u1)
    (hX.trans (pow_le_pow_right₀ u1 (by norm_num))) δ0 δ1 tail (by positivity)
    (by linear_combination hX + hi + 2 * u ^ 8 * lo) (fano _ (u1.trans lo))
  obtain ⟨Ξ, ne, mv, sum⟩ := hs (.refl X) (fun a => weaken (cell a B).some.toDither
    (le_trans (by gcongr; exact (le_log_iff_exp_le (Nat.cast_pos.2 (NeZero.pos B))).1 lo) hη) le_rfl le_rfl) hN hS f
  refine ⟨m, s, one, le_trans ?_ (sum_le_integral (logCount_anti hS (by positivity)) (log_natCast_nonneg _) n)⟩
  have pos (i) : (0 : ℝ) < (Ξ i).card := Nat.cast_pos.2 (ne i).card_pos
  refine le_trans (b := (∑ i ∈ Finset.range n, log (Ξ i).card) / (n + 2)) ?_ ?_
  · simp only [fun i => log_div (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := X))) (pos i).ne', Finset.sum_sub_distrib,
      mul_add, Finset.sum_add_distrib, Φ.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
    have a : (u ^ 2)⁻¹ * log (Fintype.card X) ≤ u ^ 7 := by grw [hX]; exact le_of_eq (by field_simp)
    have b : (n + 2 : ℝ)⁻¹ * log (Fintype.card X) ≤ u ^ 7 := le_trans (by gcongr) a
    have e : (n + 2 : ℝ)⁻¹ * (n + 2) = 1 := inv_mul_cancel₀ (by positivity)
    have d : 2 * n ≤ 3 * u ^ 7 := by linarith only [n0, @pw 2 7 (by simp), sq_nonneg u]
    linear_combination sum + 2 * b + d - log (Fintype.card X) * e
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i lt => log_le_log (pos i) ?_) (by positivity)
  rw [← Set.ncard_coe_finset]
  refine Nat.cast_le.2 (Set.ncard_le_ncard fun x hx => ?_)
  have k := mv i (Finset.mem_range.1 lt) x hx Unit fun _ => 0
  simp only [zero_add] at k
  rw [moved_slide_snd hS fun b : Fin B => b.1 • x] at k
  refine k.trans ?_
  have a : √(log B) ≤ u ^ 5 := sqrt_le_iff.2 ⟨by positivity, hi.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ u1 (by norm_num))⟩
  have b : √(2 * log (5 ^ r : ℕ)) ≤ u := sqrt_le_iff.2 ⟨by positivity, by
    rw [Nat.cast_pow, log_pow]
    grw [log_le_self (Nat.cast_nonneg 5), ru]
    push_cast
    nlinarith only [big]⟩
  have c : δ * u ^ 5 ≤ 1 := le_trans (by gcongr; norm_num) ten
  have e : u ^ 5 * (u ^ 2)⁻¹ = u ^ 3 := by field_simp
  grw [a, b]
  linarith only [c, e, big, @pw 1 3 (by simp)]

end FiniteCoverTheory.DivisibilityMarkings.Packing
