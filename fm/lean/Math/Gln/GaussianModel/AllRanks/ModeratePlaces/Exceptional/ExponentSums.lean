import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.SmallDirections.PoissonSums

namespace Grand.FarPlace
open Filter Topology 𝔸 Scalar Finset Test

variable {n : ℕ}

theorem exists_dom (n : ℕ) : ∃ A ≥ (0 : ℝ), ∀ N : ℕ, N ≠ 0 → ∃ (d : (Fin n → ℚ) → ℝ) (Z : ℝ), 0 ≤ d ∧ HasSum d Z ∧ Z ≤ A * N ^ (2 * n + 1) ∧
    ∀ {t a c}, 0 ≤ a → 0 ≤ c → (a ≠ 0 → t ≠ 0 ∧ ratToFinite t ∈ lattice (Fin n) (N : ℚ)⁻¹ ∧ ‖t‖ ^ (n + 1) * a ≤ c) → a ≤ c * d t := by
  obtain ⟨A, pos, le⟩ := sum_slow_le n
  obtain ⟨B, b, euc⟩ := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.bound
  refine ⟨(1 + B) ^ (n + 1) * A, by positivity, fun N z => ?_⟩
  have s := summable_major (n := n) z le_rfl
  have one : (1 : ℝ) ≤ N := mod_cast Nat.pos_of_ne_zero z
  refine ⟨_, _, fun t => ?_, s.hasSum.mul_left (((1 + B) * N) ^ (n + 1)), ?_, fun {t a c} a0 c0 h => ?_⟩
  · have := weight_pos (addr 1 t); simp only [major, Pi.zero_apply]; positivity
  · grw [s.tsum_le_of_sum_le (a₂ := A * N ^ n) (by simpa using le 1 N 1 1 z le_rfl (by simp) fun R r _ _ => by simpa using Real.one_le_rpow r (by simp)), mul_pow]
    exact le_of_eq (by ring)
  have w := weight_pos (addr 1 t)
  obtain rfl | e := eq_or_ne a 0
  · unfold major; positivity
  obtain ⟨t0, m, h⟩ := h e
  have big : 1 ≤ N * ‖t‖ := by
    obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 m
    obtain ⟨i, e⟩ := Function.ne_iff.1 t0
    grw [norm_frac, mul_div_cancel₀ _ (by positivity), ← norm_le_pi_norm u i, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs fun h => e (by simp [frac_apply, h])
  have r : 1 + ‖real (addr 1 t)‖ ≤ (1 + B) * N * ‖t‖ := by
    grw [show real (addr 1 t) = (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap (t ·) by ext; simp [addr_apply], euc,
      (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => (Rat.norm_cast_real _).trans_le (norm_le_pi_norm t i)]
    linarith [mul_le_mul_of_nonneg_left one (mul_nonneg b.le (norm_nonneg t))]
  have := (inv_le_iff_one_le_mul₀ w).1 ((inv_weight_le _).trans (pow_le_pow_left₀ (by positivity) r _))
  rw [mul_pow] at this
  simp only [major, finite_addr, m, ite_true]
  grw [← h]; linarith [mul_le_mul_of_nonneg_left this a0]

theorem pow_mul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Test (Fin n) E) {y : ℝ} {x} (p : 0 ≤ y) (l : y ≤ ‖real x‖) (k) :
    y ^ k * ‖φ x‖ ≤ φ.seminorm k := le_trans (by gcongr; linarith) (φ.le_seminorm k x)

theorem exists_sum_le [HasField n] (φ : Test (Fin n) ℝ) (h : ∫ x, φ x = 0) : ∃ C, ∀ X ≥ 1, ∀ T, Covers X T φ → ‖∑ t ∈ T, φ (addr X t)‖ ≤ C / X := by
  have z := φ.level_ne_zero
  obtain ⟨d, Z, -, sum, -, le⟩ := (exists_dom n).choose_spec.2 _ z
  refine ⟨((hat φ).seminorm (n + 1) + φ.seminorm (2 * (n + 1) + 1)) * Z, fun X x T c => ?_⟩
  have x0 : 0 < X := by linarith
  obtain ⟨s, p⟩ := hasSum_poisson (toComplex φ) x0 0
  have a := (s.of_norm.hasSum.mul_left (X ^ n : ℂ)).norm_le_of_bounded (sum.mul_left ((hat φ).seminorm (n + 1) / X)) fun t =>
    le (norm_nonneg _) (div_nonneg (seminorm_nonneg ..) x0.le) fun e => by
      replace e : hat φ (dualPt X 0 t) ≠ 0 := fun h => e (by simp [← hat_eq, h])
      refine ⟨fun o => e ?_, lives_hat dvd_rfl z _ e, (le_div_iff₀ x0).2 (le_trans ?_ (pow_mul_le (hat φ) (y := X * ‖t‖) (x := dualPt X 0 t) (by positivity) ?_ _))⟩
      · rw [show dualPt X 0 t = 0 by ext <;> simp [dualPt, o], hat_eq, transform_apply_zero]; simp [integral_complex_ofReal, h]
      · simp [hat_eq, abs_of_pos x0]; exact le_of_eq (by ring)
      exact (le_div_iff₀' x0).1 <| (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_div_iff₀' x0).2 <| by
        simpa [dualPt, abs_of_pos x0, ← Rat.norm_cast_real] using PiLp.norm_apply_le (real (dualPt X 0 t)) i
  have b := (p.sub (hasSum_sum (s := T) fun t _ => hasSum_ite_eq t (φ (addr X t) : ℂ))).norm_le_of_bounded (sum.mul_left (φ.seminorm (2 * (n + 1) + 1) / X)) fun t =>
    le (norm_nonneg _) (div_nonneg (seminorm_nonneg ..) x0.le) fun e => by
      have m : t ∉ T := fun m => e (by simp [m])
      replace e : φ (addr X t) ≠ 0 := fun h => e (by simp [m, h])
      have far := not_le.1 fun l => m (c t l e)
      refine ⟨norm_pos_iff.1 (lt_of_le_of_lt (by positivity) far), finite_addr X t ▸ lives dvd_rfl z _ e, ?_⟩
      have u : ‖t‖ ≤ (‖t‖ / X) ^ 2 := by rw [div_pow, le_div_iff₀ (by positivity), sq ‖t‖]; gcongr
      have v : X ≤ ‖t‖ / X := (le_div_iff₀ x0).2 (by linarith)
      grw [le_div_iff₀ x0, ← pow_mul_le φ (by positivity) (Height.norm_le_real_addr x0 t), pow_succ (_ / _), pow_mul, ← u, ← v]
      simp [m, mul_right_comm]
  rw [← Complex.norm_real, Complex.ofReal_sum]
  grw [norm_le_norm_add_norm_sub (X ^ n * ∑' l, transform (toComplex φ) (dualPt X 0 l)), a, b]
  exact le_of_eq (by ring)

end Grand.FarPlace
