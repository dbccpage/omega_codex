import Gln.GaussianModel.AllRanks.SmallDirections.Norm
import Gln.GaussianModel.AllRanks.TestFunctions.Families

namespace Grand.Test

open Real Finset Filter Topology Scalar 𝔸 Matrix

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem _root_.Grand.Scalar.weight_le_mul {x y : Fin n → 𝔸} {c : ℝ} (h : 1 + ‖real y‖ ≤ c * (1 + ‖real x‖)) : weight x ≤ c ^ (n + 1 / 2 : ℝ) * weight y := by
  have p : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.2 (by positivity))) (by positivity))
  rw [mul_rpow p.le (by positivity), rpow_neg p.le, mul_inv_cancel_left₀ (by positivity), weight]

variable (n) in
theorem cheb_le_gauge : ∃ k, ∃ C > 0, ∀ φ : Test (Fin n) ℝ, cheb φ ≤ C * φ.gauge k := by
  obtain ⟨k, C, p, h⟩ := gauge_transform_le (Fin n) ℂ (n + 1)
  refine ⟨max (n + 1) k, 1 + C, by positivity, fun φ => ?_⟩
  grw [cheb_eq, decay_le_seminorm, decay_le_seminorm, seminorm_le_gauge, seminorm_le_gauge, hat_eq, h, gauge_toComplex_le, one_add_mul]
  gcongr <;> exact φ.gauge_mono (by simp)

theorem cheb_mirror_le (φ : Test (Fin n) ℝ) : cheb (mirror φ) ≤ cheb φ := by
  rw [cheb_eq, cheb_eq, add_comm]
  refine add_le_add (decay_le fun x => ?_) (decay_le fun x => (Complex.abs_re_le_norm _).trans (norm_le_decay (hat φ) x))
  grw [hat_eq, toComplex_mirror, transform_transform, toComplex_apply, Complex.norm_real, smul_apply, norm_smul, add_apply, norm_add_le, reflect_apply,
    norm_le_decay, norm_le_decay]; simp; linarith

variable (E) in
theorem decay_act_le (g : GL (Fin n) 𝔸) : ∃ C > 0, ∀ φ : Test (Fin n) E, decay (g • φ) ≤ C * decay φ := by
  refine ⟨(1 + ‖realMap g.1‖) ^ (n + 1 / 2 : ℝ), by positivity, fun φ => decay_le fun x => ?_⟩
  grw [act_apply, norm_le_decay, weight_le_mul (y := x) (c := 1 + ‖realMap g.1‖)]; exact le_of_eq (by ring)
  have := (realMap g.1).le_opNorm (real (g⁻¹.1 *ᵥ x))
  rw [← real_mulVec, mulVec_mulVec, g.mul_inv, one_mulVec] at this
  linarith [norm_nonneg (realMap g.1), norm_nonneg (real (g⁻¹.1 *ᵥ x))]

theorem cheb_act_le (g : GL (Fin n) 𝔸) : ∃ C > 0, ∀ φ : Test (Fin n) ℝ, cheb (g • φ) ≤ C * cheb φ := by
  obtain ⟨A, p, a⟩ := decay_act_le ℝ g
  obtain ⟨B, q, b⟩ := decay_act_le ℂ (dualGL g)
  refine ⟨A + ‖absDet g‖ * B, by positivity, fun φ => ?_⟩
  grw [cheb_eq, show hat (g • φ) = absDet g • dualGL g • hat φ from ext (transform_act g (toComplex φ)), map_smul_eq_mul _ (absDet g), a, b, decay_le_cheb, decay_hat_le]
  linarith

theorem decay_translate_le (a : Fin n → 𝔸) (φ : Test (Fin n) E) : decay (translate a φ) ≤ (1 + ‖real a‖) ^ (n + 1) * decay φ := decay_le fun x => by
  have := weight_pos x
  grw [translate_apply, norm_le_decay, (le_div_iff₀ (weight_pos a)).2 (weight_mul_le (x - a) a), sub_add_cancel, ← inv_weight_le]; exact le_of_eq (by ring)

theorem decay_modulate_le (a : Fin n → 𝔸) (φ : Test (Fin n) ℂ) : decay (modulate a φ) ≤ decay φ := decay_le fun x => by simpa using norm_le_decay φ x

theorem cheb_translate_le (a : Fin n → 𝔸) (φ : Test (Fin n) ℝ) : cheb (translate a φ) ≤ (1 + ‖real a‖) ^ (n + 1) * cheb φ := by
  grw [cheb_eq, cheb_eq, mul_add, show hat (translate a φ) = _ from transform_translate a (toComplex φ), decay_translate_le, decay_modulate_le]
  exact add_le_add le_rfl (le_mul_of_one_le_left (apply_nonneg ..) (one_le_pow₀ (by simp)))

theorem tendsto_gauge_translate [CompleteSpace E] (φ : Test (Fin n) E) (b k) : Tendsto (fun a => (translate a φ - translate b φ).gauge k) (𝓝 b) (𝓝 0) := by
  obtain ⟨N, h, m⟩ := (φ.hasLevel.eventually.and (eventually_mem_lattice (finite b))).exists
  have s : Steady (translate · φ) (𝓝 b) N := ⟨h.ne_zero, ((continuous_finite.tendsto b).eventually_mem
    ((isOpen_lattice (by simp [h.ne_zero])).mem_nhds m)).mono fun _ => level_translate_dvd h.dvd, fun k => ⟨(1 + (‖real b‖ + 1)) ^ k * φ.seminorm k,
    ((continuous_real.norm.tendsto b).eventually_le_const (lt_add_one _)).mono fun a l => by have := φ.seminorm_nonneg k; grw [seminorm_translate_le, l]⟩⟩
  exact squeeze_zero' (.of_forall fun _ => Test.gauge_nonneg ..) (s.level.mono fun a l => gauge_le (level_sub_dvd l (level_translate_dvd h.dvd m)) h.ne_zero le_rfl)
    (by simpa using (s.tendsto (ψ := translate b φ) (fun x => (φ.continuous.comp (continuous_sub_left x)).tendsto b) k).const_mul ((N : ℝ) ^ k))

theorem tendsto_cheb_translate (φ : Test (Fin n) ℝ) (b) : Tendsto (fun a => cheb (translate a φ - translate b φ)) (𝓝 b) (𝓝 0) :=
  have ⟨k, C, _, h⟩ := cheb_le_gauge n
  squeeze_zero (by simp) (fun _ => h _) (by simpa using (tendsto_gauge_translate φ b k).const_mul C)

end Grand.Test
