import Gln.ForMathlib.Complex.Plurisubharmonic.Average
import Gln.ForMathlib.Complex.Uniformization.HalfPlane
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MeasureTheory Metric Real Set
open scoped MatrixGroups Manifold NNReal ENNReal Pointwise

namespace UpperHalfPlane

instance instSMulInvariantMeasureSpecialLinearGroupFinOfNatNatRealVolume : SMulInvariantMeasure SL(2, ℝ) ℍ volume :=
  ⟨fun g _ _ ↦ measure_preimage_smul volume (g : GL (Fin 2) ℝ) _⟩

theorem volume_ball_eq (z : ℍ) (R : ℝ) : volume (ball z R) = volume (ball I R) := by
  rw [← z.toSL2R_smul_I, ← Metric.smul_ball, measure_smul]

theorem volume_ball_le (z : ℍ) (R : ℝ) : volume (ball z R) ≤ .ofReal (4 * exp R) := by
  let S : SL(2, ℝ) := ModularGroup.S
  let T : Set ℍ := (↑) ⁻¹' (Icc (-1) 1 ×ℂ Ioi (exp (-R)))
  have mem {w : ℍ} (hw : dist w I < R) (le : ‖(w : ℂ)‖ ≤ 1) : w ∈ T := by
    have lt_im : exp (-R) < w.im := by
      grw [← im_div_exp_dist_le I, dist_comm, I_im, one_div, ← exp_neg, hw]
    exact ⟨abs_le.1 (w.1.abs_re_le_norm.trans le), lt_im⟩
  have fixed : S • I = I := ModularGroup.stabilizer_I.2 (by simp)
  have subset : ball I R ⊆ T ∪ (S • ·) ⁻¹' T := fun w hw ↦
    (le_total ‖(w : ℂ)‖ 1).imp (mem hw) fun le ↦ mem (by rwa [← fixed, dist_smul])
      (by simpa [S, coe_specialLinearGroup_apply] using inv_le_one_of_one_le₀ le)
  have column : ∫⁻ y in Ioi (exp (-R)), .ofReal (y ^ (-2 : ℝ)) = .ofReal (exp R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (exp_pos _)) (.of_forall (by simp [sq_nonneg])),
      integral_Ioi_rpow_of_lt (by norm_num) (exp_pos _)]
    norm_num [← exp_mul]
  have area : volume T ≤ .ofReal (exp R) * 2 :=
    calc _ ≤ ∫⁻ x in Icc (-1 : ℝ) 1 ×ˢ Ioi (exp (-R)), .ofReal (x.2 ^ (-2 : ℝ)) := by
          grw [volume_eq_lintegral, lintegral_mono_set (image_preimage_subset ..),
            ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
              (MeasurableEquiv.measurableEmbedding _)]
          simp [← ENNReal.ofReal_coe_nnreal]
          rfl
      _ = _ := by
          rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
          norm_num [↓column]
  grw [volume_ball_eq, subset, measure_union_le, measure_preimage_smul, area, ← mul_add]
  norm_num [ENNReal.ofReal_mul, mul_comm]

theorem one_le_five_mul_volume_ball (z : ℍ) : 1 ≤ 5 * volume (ball z (log (3 / 2))) := by
  set r := log (3 / 2)
  let D := ball (I.center r : ℂ) (5 / 12)
  have disc : (↑) '' ball I r = D := by norm_num [image_coe_ball, D, r, sinh_log]
  have density (w : ℂ) (hw : w ∈ D) : (4 / 9 : ℝ≥0) ≤ (1 / ‖w.im‖₊) ^ 2 := by
    obtain ⟨w, mem, rfl⟩ := disc.ge hw
    have le : w.im ≤ 3 / 2 := by
      grw [im_le_im_mul_exp_dist w I, mem_ball.1 mem, exp_log (by norm_num), I_im, one_mul]
    calc (4 / 9 : ℝ) = (1 / (3 / 2)) ^ 2 := by norm_num
      _ ≤ (1 / w.im) ^ 2 := by gcongr
      _ = _ := by simp
  have area : (25 / 48 : ℝ≥0) ≤ volume D := by
    grw [Complex.volume_ball, ← show 3 ≤ NNReal.pi from pi_gt_three.le,
      ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  calc (1 : ℝ≥0∞) ≤ 5 * ((4 / 9 : ℝ≥0) * (25 / 48 : ℝ≥0)) := by
        norm_cast
        norm_num [← NNReal.coe_le_coe]
    _ ≤ 5 * ∫⁻ _ in D, (4 / 9 : ℝ≥0) := by grw [area, setLIntegral_const]
    _ ≤ 5 * ∫⁻ w in D, ((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) := by
        grw [setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.coe_le_coe.2 (density w hw)]
    _ = 5 * volume (ball z r) := by rw [volume_ball_eq, volume_eq_lintegral, disc]

theorem volume_ball_le_add_of_forall_smul_notMem {V : Set ℍ} {g : SL(2, ℝ)}
    (notMem : ∀ w ∈ V, g • w ∉ V) (z : ℍ) (r : ℝ) :
    volume (ball z r) ≤ volume (ball z r \ V) + volume (ball (g • z) r \ V) := by
  have cover : ball z r ⊆ ball z r \ V ∪ (g • ·) ⁻¹' (ball (g • z) r \ V) := fun w hw ↦
    (em' (w ∈ V)).imp (⟨hw, ·⟩) fun mem ↦ ⟨by simpa, notMem w mem⟩
  grw [measure_mono cover, measure_union_le, measure_preimage_smul]

variable {Φ : ℍ → ℂ} (hΦ : MDiff Φ) {u : ℍ} {R : ℝ}
include hΦ

theorem ofReal_log_mul_volume_ball_le :
    .ofReal (log ‖Φ u‖) * volume (ball u R) ≤ ∫⁻ z in ball u R, .ofReal (log ‖Φ z‖) := by
  obtain ⟨h, hh, rfl⟩ := hΦ.exists_comp_cayley u
  have invariant (c : Circle) : ∫⁻ τ in ball I R, .ofReal (log⁺ ‖h (c * I.cayley τ)‖) =
      ∫⁻ z in ball u R, .ofReal (log⁺ ‖h (u.cayley z)‖) := by
    obtain ⟨γ, hγ⟩ := u.exists_cayley_smul_eq_mul c.norm_coe
    have centre : γ • I = u := cayley_eq_zero_iff.1 (by simp [hγ])
    have preimage : (γ • ·) ⁻¹' ball u R = ball I R := by simp [← centre]
    simpa only [preimage, hγ] using
      (measurePreserving_smul γ volume).setLIntegral_comp_preimage_emb
        (measurableEmbedding_const_smul γ) (fun z ↦ .ofReal (log⁺ ‖h (u.cayley z)‖)) (ball u R)
  have mean {v} :=
    SeveralVariables.posLog_norm_le_integral_circle (hh.analyticOnNhd isOpen_ball) (v := v)
  simpa [volume_ball_eq u, posLog] using SeveralVariables.ofReal_mul_measure_le
    (continuous_posLog.comp_continuousOn hh.continuousOn.norm) (fun _ ↦ posLog_nonneg) @mean
    measurableSet_ball I.mdifferentiable_cayley.continuous (fun τ _ ↦ I.cayley_mem_ball τ) invariant

theorem mul_volume_le_of_norm_lt {M θ : ℝ} (pos : 0 < θ) (lt_one : θ < 1)
    (le : ∀ z ∈ ball u R, ‖Φ z‖ ≤ M) (centre : θ * M ≤ ‖Φ u‖) {K : ℕ} {E : Set ℍ}
    (subset : E ⊆ ball u R) (small : ∀ z ∈ E, ‖Φ z‖ < θ ^ K * M) :
    K * volume E ≤ volume (ball u R) := by
  obtain rfl | ⟨z, hz⟩ := E.eq_empty_or_nonempty
  · simp
  have c_pos : 0 < θ ^ K * M := (norm_nonneg _).trans_lt (small z hz)
  have M_pos : 0 < M := pos_of_mul_pos_right c_pos (by positivity)
  set c := θ ^ K * M
  let t := ENNReal.ofReal (-log θ)
  let ℓ (z) := ENNReal.ofReal (log (‖Φ z‖ / c))
  have top : K * t = .ofReal (log (M / c)) := by
    simp [c, div_mul_cancel_right₀ M_pos.ne', t, ← mul_neg, ENNReal.ofReal_mul]
  have upper (z) (hz : z ∈ ball u R) : ℓ z ≤ K * t := by
    obtain zero | ne := eq_or_ne (Φ z) 0
    · simp [ℓ, zero]
    · grw [top, ← le z hz]
  have lower : K * t ≤ t + ℓ u :=
    calc K * t = .ofReal (-log θ + log (θ * M / c)) := by
          rw [top, mul_div_assoc, log_mul pos.ne' (by positivity), neg_add_cancel_left]
      _ ≤ t + ℓ u := by grw [ENNReal.ofReal_add_le, centre]
  have zero : E ⊆ {z | ℓ z + K * t ≤ K * t} := fun z hz ↦ by
    have nonpos := log_nonpos (by positivity) ((div_le_one c_pos).2 (small z hz).le)
    simp [ℓ, ENNReal.ofReal_of_nonpos nonpos]
  set U := ball u R
  have mean : ℓ u * volume U ≤ ∫⁻ z in U, ℓ z := by
    have holomorphic : MDiff fun z ↦ Φ z / c := hΦ.mul mdifferentiable_const
    simpa [ℓ, abs_of_pos c_pos] using ofReal_log_mul_volume_ball_le holomorphic
  have markov : ℓ u * volume U + t * (K * volume E) ≤ ℓ u * volume U + t * volume U :=
    calc _ ≤ (∫⁻ z in U, ℓ z) + K * t * volume.restrict U {z | ℓ z + K * t ≤ K * t} := by
          grw [← zero, Measure.restrict_eq_self _ subset, mul_left_comm, mul_assoc, mean]
      _ ≤ ∫⁻ _ in U, K * t := lintegral_add_mul_meas_add_le_le_lintegral
          (ae_restrict_of_forall_mem measurableSet_ball upper) aemeasurable_const _
      _ ≤ _ := by grw [setLIntegral_const, lower, add_mul, add_comm]
  have t_ne : t ≠ 0 := by simpa [t] using log_neg pos lt_one
  rwa [ENNReal.add_le_add_iff_left (by finiteness),
    ENNReal.mul_le_mul_iff_right t_ne ENNReal.ofReal_ne_top] at markov

end UpperHalfPlane
