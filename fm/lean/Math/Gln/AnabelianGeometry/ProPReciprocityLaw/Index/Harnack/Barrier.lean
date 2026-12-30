import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Harnack
open Metric Set ComplexConjugate
open Real (circleAverage)

variable {Z : Finset ℂ} {z₀ z : ℂ} {r R η : ℝ}

theorem le_circleAverage_norm_sq {f : ℂ → ℂ} (hr : 0 < r) (hR : r < R)
    (hf : DifferentiableOn ℂ f (ball z R)) :
    ‖f z‖ ^ 2 + r ^ 2 * ‖deriv f z‖ ^ 2 ≤ circleAverage (fun v => ‖f v‖ ^ 2) z r := by
  have hk := (Complex.differentiableOn_dslope (ball_mem_nhds z (hr.trans hR))).2 hf
  have hfk := sub_smul_dslope f z
  rw [← dslope_same]
  generalize dslope f z = k at hk hfk
  let F (v : ℂ) := conj (f z) * (2 * f v - f z) + (r * r : ℝ) * (conj (k z) * (2 * k v - k z))
  have hF : DifferentiableOn ℂ F (ball z R) := by fun_prop
  have hre (v : ℂ) : (F v).re =
      ‖f v‖ ^ 2 - ‖f v - f z‖ ^ 2 + r ^ 2 * (‖k v‖ ^ 2 - ‖k v - k z‖ ^ 2) := by
    simp [F, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsub := sphere_subset_ball (x := z) hR
  have hc := hF.continuousOn.mono hsub
  calc _ = circleAverage (Complex.reCLM ∘ F) z r := by
        rw [Complex.reCLM.circleAverage_comp_comm (hc.circleIntegrable hr.le),
          (hF.diffContOnCl_ball (closedBall_subset_ball (by rwa [abs_of_pos hr]))).circleAverage]
        simp [hre]
    _ ≤ _ := by
      refine Real.circleAverage_mono
        ((Complex.reCLM.continuous.comp_continuousOn hc).circleIntegrable hr.le)
        (((hf.continuousOn.mono hsub).norm.pow 2).circleIntegrable hr.le) fun v hv => ?_
      rw [mem_sphere_iff_norm, abs_of_pos hr] at hv
      rw [Function.comp_apply, Complex.reCLM_apply, hre, ← hfk, norm_smul, hv]
      nlinarith [sq_nonneg (r * ‖k v - k z‖)]

theorem le_circleAverage_rpow (hR : 0 < R) {α β : ℂ} (hα : ‖α‖ * R ≤ 1) (hβ : ‖β‖ * R ≤ 1) :
    1 + η ^ 2 / 16 * (‖α - β‖ * R) ^ 2 ≤
      circleAverage (fun v => (‖1 + α * (v - z)‖ / ‖1 + β * (v - z)‖) ^ η) z (R / 2) := by
  have slit {γ v : ℂ} (h : ‖γ‖ * R ≤ 1) (hv : v ∈ ball z R) :
      1 + γ * (v - z) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul]
    rcases (norm_nonneg γ).eq_or_lt with h₀ | h₀
    · simp [← h₀]
    · exact (mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hv) h₀).trans_le h
  have hlog {γ v : ℂ} (h : ‖γ‖ * R ≤ 1) (hv : v ∈ ball z R) :=
    ((((hasDerivAt_id' v).sub_const z).const_mul γ).const_add 1).clog (slit h hv)
  have hf {v : ℂ} (hv : v ∈ ball z R) :=
    (((hlog hα hv).fun_sub (hlog hβ hv)).const_mul ((η / 2 : ℝ) : ℂ)).cexp
  have h := le_circleAverage_norm_sq (half_pos hR) (half_lt_self hR)
    fun v hv => (hf hv).differentiableAt.differentiableWithinAt
  rw [(hf (mem_ball_self hR)).deriv] at h
  refine le_of_eq_of_le ?_ (h.trans_eq (Real.circleAverage_congr_sphere fun v hv => ?_))
  · simp [mul_pow, div_pow]
    ring
  rw [abs_of_pos (half_pos hR)] at hv
  have hpos {γ : ℂ} (h : ‖γ‖ * R ≤ 1) := norm_pos_iff.2
    (Complex.slitPlane_ne_zero (slit h (sphere_subset_ball (half_lt_self hR) hv)))
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re, Complex.log_re, Complex.log_re,
    Real.rpow_def_of_pos (div_pos (hpos hα) (hpos hβ)), Real.log_div (hpos hα).ne' (hpos hβ).ne',
    sq, ← Real.exp_add]
  congr 1
  ring

def ratio (z₀ : ℂ) (p : Option ℂ) (z : ℂ) : ℝ := ‖p.elim 1 (z - ·)‖ / ‖z - z₀‖

theorem ratio_nonneg (z₀ : ℂ) (p : Option ℂ) (z : ℂ) : 0 ≤ ratio z₀ p z := by
  unfold ratio
  positivity

theorem continuousOn_ratio_rpow (hη : 0 ≤ η) (p : Option ℂ) :
    ContinuousOn (fun z => ratio z₀ p z ^ η) {z₀}ᶜ := by
  refine ContinuousOn.rpow_const (.div ?_ (by fun_prop) fun z hz => ?_) fun _ _ => .inr hη
  · cases p <;> simp only [Option.elim] <;> fun_prop
  · simpa [sub_eq_zero] using hz

theorem le_circleAverage_ratio_rpow (hR : 0 < R) (h₀ : R ≤ ‖z - z₀‖) {p : Option ℂ}
    (hp : ∀ a ∈ p, R ≤ ‖z - a‖) :
    ratio z₀ p z ^ η * (1 + η ^ 2 / 16 * (‖p.elim 0 (fun a => (z - a)⁻¹) - (z - z₀)⁻¹‖ * R) ^ 2) ≤
      circleAverage (fun v => ratio z₀ p v ^ η) z (R / 2) := by
  have hle {a : ℂ} (h : R ≤ ‖z - a‖) : ‖(z - a)⁻¹‖ * R ≤ 1 := by
    rwa [norm_inv, inv_mul_le_one₀ (hR.trans_le h)]
  have hmul {a : ℂ} (h : R ≤ ‖z - a‖) (v : ℂ) : (z - a) * (1 + (z - a)⁻¹ * (v - z)) = v - a := by
    have := norm_pos_iff.1 (hR.trans_le h)
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (le_circleAverage_rpow (z := z) hR ?_ (hle h₀))
    (Real.rpow_nonneg (ratio_nonneg ..) _)).trans_eq ?_
  · cases p
    exacts [by simp, hle (hp _ rfl)]
  rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
  congr 1 with v
  rw [smul_eq_mul, ← Real.mul_rpow (ratio_nonneg ..) (by positivity), ratio, ratio,
    div_mul_div_comm, ← norm_mul, ← norm_mul, hmul h₀]
  cases p
  · simp
  · simp only [Option.elim, hmul (hp _ rfl)]

def barrier (Z : Finset ℂ) (z₀ : ℂ) (η : ℝ) (z : ℂ) : ℝ :=
  1 / 2 + ∑ p ∈ Z.insertNone, (ratio z₀ p z ^ η - 1)

theorem continuousOn_barrier (hη : 0 ≤ η) : ContinuousOn (barrier Z z₀ η) {z₀}ᶜ :=
  continuousOn_const.add
    (continuousOn_finsetSum _ fun p _ => (continuousOn_ratio_rpow hη p).sub continuousOn_const)

theorem circleAverage_barrier (hη : 0 ≤ η) (hr : 0 ≤ r) (h : sphere z r ⊆ {z₀}ᶜ) :
    circleAverage (barrier Z z₀ η) z r - barrier Z z₀ η z =
      ∑ p ∈ Z.insertNone, (circleAverage (fun v => ratio z₀ p v ^ η) z r - ratio z₀ p z ^ η) := by
  have hc (p : Option ℂ) := (continuousOn_ratio_rpow hη p).mono h
  have hc' (p : Option ℂ) : ContinuousOn (fun v => ratio z₀ p v ^ η - 1) (sphere z r) :=
    (hc p).sub continuousOn_const
  unfold barrier
  rw [Real.circleAverage_fun_add (circleIntegrable_const ..)
    ((continuousOn_finsetSum _ fun p _ => hc' p).circleIntegrable hr), Real.circleAverage_const,
    Real.circleAverage_fun_sum fun p _ => (hc' p).circleIntegrable hr, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.circleAverage_fun_sub ((hc p).circleIntegrable hr) (circleIntegrable_const ..),
    Real.circleAverage_const, sub_sub_sub_cancel_right]

theorem exists_barrier_add_le (hη : 0 ≤ η) (hz : z ∉ Z) (hz₀ : z ≠ z₀)
    (hlow : ∀ p ∈ Z.insertNone, 1 / 4 ≤ ratio z₀ p z ^ η) :
    ∃ R > 0, R ≤ ‖z - z₀‖ ∧ (∀ a ∈ Z, R ≤ ‖z - a‖) ∧
      barrier Z z₀ η z + η ^ 2 / 256 ≤ circleAverage (barrier Z z₀ η) z (R / 2) := by
  classical
  obtain ⟨b, hb, hmin⟩ := (insert z₀ Z).exists_min_image (fun a => ‖z - a‖) (by simp)
  have hR : 0 < ‖z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; simp [hz, hz₀] at hb))
  obtain ⟨h₀, hZ⟩ := (Finset.forall_mem_insert ..).1 hmin
  refine ⟨_, hR, h₀, hZ, ?_⟩
  obtain ⟨q, hq, norms_le_uniformBound⟩ : ∃ q ∈ Z.insertNone,
      1 / 2 ≤ ‖q.elim 0 (fun a => (z - a)⁻¹) - (z - z₀)⁻¹‖ * ‖z - b‖ := by
    by_contra! h
    have h₁ := h none (by simp)
    have h₂ : ‖(z - b)⁻¹‖ * ‖z - b‖ = 1 := by rw [norm_inv, inv_mul_cancel₀ hR.ne']
    rw [Option.elim_none, zero_sub, norm_neg] at h₁
    rcases Finset.mem_insert.1 hb with rfl | hb
    · linarith
    have h₃ := h (some b) (by simpa)
    rw [Option.elim_some] at h₃
    nlinarith [norm_sub_norm_le (z - b)⁻¹ (z - z₀)⁻¹]
  have hmean (p : Option ℂ) (hp : p ∈ Z.insertNone) := le_circleAverage_ratio_rpow (η := η) hR h₀
    fun a ha => hZ a (Finset.mem_insertNone.1 hp a ha)
  simp only [mul_add, mul_one, ← le_sub_iff_add_le'] at hmean
  rw [← le_sub_iff_add_le', circleAverage_barrier hη (half_pos hR).le (by
    rintro v hv rfl
    linarith [mem_sphere_iff_norm.1 hv, norm_sub_rev v z])]
  refine le_trans (le_trans ?_ (hmean q hq))
    (Finset.single_le_sum (f := fun p => circleAverage (fun v => ratio z₀ p v ^ η) z (‖z - b‖ / 2) -
      ratio z₀ p z ^ η) (fun p hp => le_trans ?_ (hmean p hp)) hq)
  · grw [← hlow q hq, ← norms_le_uniformBound]
    linarith
  · have := ratio_nonneg z₀ p z
    positivity

end MainClauses.AnabelianReciprocity.ProP.Index.Harnack
