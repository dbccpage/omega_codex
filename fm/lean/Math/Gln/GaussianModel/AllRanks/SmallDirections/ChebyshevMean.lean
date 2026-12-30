import Gln.GaussianModel.AllRanks.SmallDirections.MeasureIntegrals

namespace Grand

open Real Finset Filter Topology Scalar Test 𝔸

variable {n : ℕ} {C : ℝ}

theorem IsChebyshev.of_limit {I : Type*} {l : Filter I} [l.NeBot] {h : I → Test (Fin n) ℝ → ℝ} {H : Test (Fin n) ℝ → ℝ} (c : ∀ᶠ i in l, IsChebyshev C (h i))
    (le : ∀ φ, ∀ ε > 0, ∀ᶠ i in l, H φ ≤ h i φ + ε) : IsChebyshev C H := by
  refine ⟨c.exists.choose_spec.nonneg, fun s p φ M d z q lives sp => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt e (∑ a ∈ s, p a)
  obtain ⟨i, c, le⟩ := (c.and (s.eventually_all.2 fun a _ => le (φ a) δ pos)).exists
  grw [← c.sum_le s p φ z q lives sp, ← small, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun a m => (mul_le_mul_of_nonneg_left (le a m) (q a m)).trans_eq (mul_add ..)

theorem IsChebyshev.le {h : Test (Fin n) ℝ → ℝ} (c : IsChebyshev C h) {M : ℕ} {φ : Test (Fin n) ℝ} {d : ℝ} (z : M ≠ 0) (l : Lives M φ) (s : Spread (‖hat φ ·‖) d) :
    h φ ≤ C * M ^ (n + 1) * (decay φ + d) := by simpa using c.sum_le {()} 1 (fun _ => φ) (c := d) z (by simp) (by simpa) (by simpa)

variable (n)

theorem IsChebyshev.exists_le : ∃ A > 0, ∀ {C h}, IsChebyshev C h → ∀ N : ℕ, N ≠ 0 → ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → h φ ≤ A * C * N ^ (2 * n + 1) * cheb φ := by
  obtain ⟨A, p, sp⟩ := Spread.major n
  refine ⟨1 + A, by positivity, fun c N z φ l => ?_⟩
  have := c.nonneg
  grw [c.le z (lives l z) (((sp N z).const_mul (apply_nonneg ..)).mono (lives_hat l z).norm_le le_rfl), decay_hat_le,
    (decay_le_cheb φ).trans (le_mul_of_one_le_left (apply_nonneg ..) (one_le_pow₀ (n := n) (Nat.one_le_cast.2 z.bot_lt)))]
  exact le_of_eq (by ring)

end Grand
