import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.SweepInequality
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.StrengthBounds
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.Blocks

noncomputable section
namespace FiniteCoverTheory.Isolation.Scene
open GaussianFoundations Entropy Set Real Filter Dither

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

theorem proposition81 : ∀ᶠ C in atTop, ∀ M : ∀ n, Model S.G (Box S.D n),
    Proposition81 P.toLocal S.f S.a (fun c k n => c.strength (S.mark (M n) k k.bits)) C := by
  obtain ⟨K, slides⟩ := exists_slides S
  obtain ⟨A, strong⟩ := le_strength S
  filter_upwards [eventually_ge_atTop (K + A + 100 + 20 * (S.D * K))] with C big M c k I N Q δ hb pos cap tame full sum h
  have C0 : (0 : ℝ) < C := by norm_cast; omega
  have two (i) (l : i < I) : 2 ≤ Q i := le_trans (by simp) (h i l).2.1.b
  have large (i) (l : i < I) : C ≤ Q i := (inv_le_inv₀ (by linarith [two i l]) C0).1 <| (le_add_of_nonneg_left (sqrt_nonneg (δ i))).trans <|
    (Finset.single_le_sum (f := fun i => √(δ i) + (Q i)⁻¹) (fun j m => by have := two j (Finset.mem_range.1 m); positivity) (Finset.mem_range.2 l)).trans sum
  obtain ⟨B, ρ, e₁, e₂, zero, top, R⟩ := exists_blocks N (fun i => Q (i % I)) pos fun i l => by
    rw [Nat.mod_eq_of_lt l]; exact ⟨(h i l).1, two i l, (pow_le_pow_right₀ (by linarith [two i l]) (by omega)).trans (h i l).2.2.2.1⟩
  obtain ⟨l1, far⟩ := mul_log_le (le_trans (by norm_cast; omega) (large 0 pos)) (h 0 pos).2.2.2.1
  have cap0 := cap.1
  have := c.strength_nonneg (S.mark (M (N I)) k k.bits)
  refine div_le_of_le_mul₀ (by positivity) this ((strong (M := M (N I)) (κ := fun i => K * (√(δ i) + (Q i)⁻¹ + (Q ((i + 1) % I))⁻¹)) (by omega) (h 0 pos).2.1
    (le_trans (by gcongr; omega) far) cap0 tame (full_mono full (by gcongr; norm_cast; omega)) e₁ e₂ zero top (fun i l => ⟨(R i l).lt.le, ?_⟩) ?_).trans
      (by rw [mul_comm]; gcongr; omega))
  · obtain ⟨-, bounded, short, level, low, T, sweep, quiet⟩ := h i l
    exact slides C (by omega) _ (by omega) bounded (large i l) (large _ (Nat.mod_lt _ pos)) level ⟨cap0, cap.2.trans (by norm_cast; omega)⟩
      (tame_mono tame (by omega)) short (by simpa only [Nat.mod_eq_of_lt l] using R i l) low sweep quiet
  have turn : ∑ i ∈ Finset.range I, (Q ((i + 1) % I))⁻¹ ≤ (C : ℝ)⁻¹ := by
    have e := Finset.sum_range_sub (fun i => (Q (i % I))⁻¹) I
    rw [Nat.mod_self, Nat.zero_mod, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at e
    exact e.trans_le ((Finset.sum_le_sum fun i m => by simp [Nat.mod_eq_of_lt (Finset.mem_range.1 m)]).trans sum)
  calc _ ≤ S.D * (K * ((C : ℝ)⁻¹ + (C : ℝ)⁻¹)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; gcongr
    _ = (20 * (S.D * K) : ℕ) / C * 10⁻¹ := by push_cast; ring
    _ ≤ _ := mul_le_of_le_one_left (by norm_num) ((div_le_one C0).2 (Nat.cast_le.2 (by omega)))

theorem proposition81Long : ∀ᶠ C in atTop, ∀ M : ∀ n, Model S.G (Box S.D n),
    Proposition81Long P.toLocal S.f (fun c k n => c.strength (S.mark (M n) k k.bits)) C := by
  obtain ⟨K, slides⟩ := exists_slides_long S
  obtain ⟨A, strong⟩ := le_strength S
  have lim := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.add tendsto_inv_atTop_nhds_zero_nat).const_mul (S.D * K : ℝ)
  filter_upwards [eventually_ge_atTop (2 * K + A + 100), lim.eventually_le_const (u := 10⁻¹) (by simp)]
    with C big small M c k n₀ n t Q s hb cap tame long double bounded short words many near quiet
  have bQ : c.b ≤ Q := le_trans (by norm_cast; omega) bounded.b
  have CQ : C ≤ Q := (Nat.cast_le.2 hb).trans bQ
  have q : 10 ≤ Q := le_trans (by norm_cast; omega) CQ
  have q1 : 1 ≤ Q := by linarith
  have cap0 := cap.1
  have n1 : 0 < n₀ := Nat.cast_pos.1 (cap0.trans_le cap.2)
  have t1 : 1 ≤ t := Nat.cast_pos.1 ((mul_pos (by positivity) (log_pos (by norm_cast; omega))).trans_le words)
  have QC : Q ≤ Q ^ C := le_self_pow₀ q1 (by omega)
  have QQ : Q ≤ Q ^ 2 := le_self_pow₀ q1 two_ne_zero
  have low : Q ^ C ≤ n₀ := (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 t1)).trans (many.trans cap.2)
  have level : Q ^ C ≤ 2 ^ n₀ := low.trans (by exact_mod_cast n₀.lt_two_pow_self.le)
  have pw (j : ℕ) (l : 2 * j ≤ C) : (Q ^ 2) ^ j ≤ Q ^ C := by rw [← pow_mul]; exact pow_le_pow_right₀ q1 l
  have KC := pw K (by omega)
  obtain ⟨l1, far⟩ := mul_log_le (by linarith) level
  obtain ⟨B, ρ, e₁, e₂, zero, top, R⟩ : ∃ (B : Blocks n) (ρ : ℕ → ℕ), B.e 1 + n₀ = n ∧ B.e 2 = n + n₀ ∧ ρ 0 = 2 ∧ ρ 1 = B.R ∧
      B.IsRange (Q ^ 2) (Q ^ 2) (ρ 0) (ρ 1) n₀ n := by
    obtain ⟨B, ρ, a, b, c, d, e⟩ := exists_blocks (fun | 0 => n₀ | _ + 1 => n) (fun _ => Q ^ 2) one_pos fun i l => by
      obtain rfl : i = 0 := by omega
      exact ⟨double, by linarith, (pw 11 (by omega)).trans level⟩
    exact ⟨B, ρ, a, b, c, d, e 0 one_pos⟩
  have slides := slides (M n) (δ := (C : ℝ)⁻¹) (by omega) (bounded.mono QQ) (le_trans (by norm_cast; omega) (CQ.trans QQ)) cap (tame_mono tame (by omega))
    (long_mono long cap0 (by positivity) KC) (short.trans (mul_le_mul_of_nonneg_right QQ cap0.le))
    (l1.trans (log_le_log (by positivity) (QC.trans (low.trans (by norm_cast; omega))))) ((mul_le_mul_of_nonneg_right KC (by positivity)).trans words)
    ((mul_le_mul_of_nonneg_right KC t.cast_nonneg).trans many) R near fun x m =>
      inv_mul_eq_div (C : ℝ) k.cap ▸ (quiet x ⟨m.1, m.2.trans KC⟩).trans (mul_le_mul_of_nonneg_right QQ (rpow_nonneg (zero_le_one.trans m.1) _))
  obtain ⟨_, -, -, full⟩ := long.resolve_left cap0.ne'
  have := c.strength_nonneg (S.mark (M n) k k.bits)
  refine div_le_of_le_mul₀ (by positivity) this ((strong (M := M n) (κ := fun _ => K * (√(C : ℝ)⁻¹ + c.b / Q ^ 2)) (by omega) bounded
    (le_trans (by gcongr; omega) far) cap0 tame (full_mono full (by gcongr; linarith)) e₁ e₂ zero top (fun i l => ?_) (le_trans ?_ small)).trans
      (by rw [mul_comm]; gcongr; omega))
  · obtain rfl : i = 0 := by omega
    exact ⟨R.lt.le, slides⟩
  rw [Finset.sum_range_one, ← mul_assoc]; gcongr
  calc _ ≤ Q / Q ^ 2 := by gcongr
    _ = Q⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by norm_cast; omega) CQ

end FiniteCoverTheory.Isolation.Scene
