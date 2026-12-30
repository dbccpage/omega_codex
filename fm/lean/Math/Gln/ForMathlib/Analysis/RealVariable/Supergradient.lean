import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Set Filter MeasureTheory

theorem Antitone.integral_eq_sub_of_sub_mem {φ g : ℝ → ℝ} (anti : Antitone g) {a b : ℝ} (le : a ≤ b)
    (sub_mem : ∀ s ≥ a, ∀ t ≤ b, s ≤ t → φ t - φ s ∈ Icc ((t - s) * g t) ((t - s) * g s)) :
    ∫ t in a..b, g t = φ b - φ a := by
  have near (n : ℕ) : ∀ s ≥ a, ∀ t ≤ b, s ≤ t →
      |(∫ u in s..t, g u) - (φ t - φ s)| ≤ (t - s) * (g s - g t) / 2 ^ n := by
    induction n with
    | zero =>
      intro s hs t ht le
      have lower : ∫ _ in s..t, g t ≤ ∫ u in s..t, g u := intervalIntegral.integral_mono_on le
        (by simp) anti.intervalIntegrable fun _ hu => anti hu.2
      have upper : ∫ u in s..t, g u ≤ ∫ _ in s..t, g s := intervalIntegral.integral_mono_on le
        anti.intervalIntegrable (by simp) fun _ hu => anti hu.1
      simp only [intervalIntegral.integral_const, smul_eq_mul] at lower upper
      grind [sub_mem s hs t ht le]
    | succ n ih =>
      intro s hs t ht le
      let m := (s + t) / 2
      obtain ⟨left, right⟩ : s ≤ m ∧ m ≤ t := by grind
      grw [← intervalIntegral.integral_add_adjacent_intervals (b := m) anti.intervalIntegrable
        anti.intervalIntegrable, ← sub_add_sub_cancel' (φ m) (φ s), add_sub_add_comm, abs_add_le,
        ih s hs m (right.trans ht) left, ih m (hs.trans left) t ht right]
      exact le_of_eq (by simp only [m]; ring)
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  exact ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop _)
    (near · a le_rfl b le_rfl le)
