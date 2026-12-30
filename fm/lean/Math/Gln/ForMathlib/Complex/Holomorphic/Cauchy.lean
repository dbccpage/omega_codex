import Gln.ForMathlib.Compatibility02.Lemmas

open Complex Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {r M : ℝ} {U : Set E}

theorem norm_sub_le_of_forall_mem_ball_norm_le (hf : DifferentiableOn ℂ f (ball c r))
    (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) {z : E} (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * M / r * ‖z - c‖ := by
  have maps : MapsTo f (ball c r) (closedBall (f c) (M + M)) := fun y hy ↦ mem_closedBall_iff_norm.2
    (norm_sub_le_of_le (hM y hy) (hM c (mem_ball_self (pos_of_mem_ball hz))))
  simpa [dist_eq_norm, two_mul] using dist_le_div_mul_dist_of_mapsTo_ball hf maps hz

theorem half_norm_center_le_norm_of_norm_sub_le (hf : DifferentiableOn ℂ f (ball c 1))
    (hM : ∀ z ∈ ball c 1, ‖f z‖ ≤ M) (pos : 0 < M)
    {z : E} (near : 4 * M * ‖z - c‖ ≤ ‖f c‖) : z ∈ ball c 1 ∧ ‖f c‖ / 2 ≤ ‖f z‖ := by
  have mem : z ∈ ball c 1 := mem_ball_iff_norm.2 (by nlinarith [hM c (by simp)])
  exact ⟨mem, by linarith [norm_sub_le_of_forall_mem_ball_norm_le hf hM mem, norm_le_insert (f z) (f c)]⟩

theorem norm_fderiv_le_of_forall_mem_ball_norm_le (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ M / r := by
  have reflect : MapsTo (fun z ↦ c - (z - c)) (ball c r) (ball c r) := fun z hz ↦ by
    simpa [dist_eq_norm, -neg_sub] using hz
  have derivative := (hf.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt
  have odd : HasFDerivAt (fun z ↦ f z - f (c - (z - c))) ((2 : ℂ) • fderiv ℂ f c) c := by
    simpa [two_smul] using derivative.fun_sub <| HasFDerivAt.comp (g := f) c
      (by simpa using derivative) (((hasFDerivAt_id c).sub_const c).const_sub c)
  have schwarz := norm_fderiv_le_div_of_mapsTo_ball (R₂ := M + M)
    (hf.fun_sub (hf.fun_comp (by fun_prop) reflect))
    (fun z hz ↦ by simpa using norm_sub_le_of_le (hM z hz) (hM _ (reflect hz))) hr
  rw [odd.fderiv, norm_smul, Complex.norm_two, add_div] at schwarz
  linarith

end SeveralVariables
