import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Harmonic.Poisson
set_option autoImplicit false
open MeasureTheory Metric Filter Topology

namespace ArtinGaloisProofs.e_approx

lemma ci_congr {F G : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : R ≠ 0) (hF : CircleIntegrable F c R)
    (E : Set ℂ) (hE : E.Countable) (h : ∀ z ∈ sphere c |R|, z ∉ E → F z = G z) :
    CircleIntegrable G c R := by
  unfold CircleIntegrable at *
  apply hF.congr_ae
  have h0 : volume (circleMap c R ⁻¹' E) = 0 := (hE.preimage_circleMap c hR).measure_zero _
  have h1 := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [ae_restrict_of_ae h1] with θ hθ
  exact h _ (circleMap_mem_sphere' c R θ) hθ

lemma eventuallyEq_codiscreteWithin_of_finite {F G : ℂ → ℝ} {S E : Set ℂ} (hE : E.Finite)
    (h : ∀ z ∈ S, z ∉ E → F z = G z) : F =ᶠ[codiscreteWithin S] G := by
  have h1 := compl_finite_mem_codiscreteWithin (s := S) hE
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin] at *
  intro x hx
  refine (h1 x hx).mono_right (Filter.principal_mono.2 ?_)
  rintro z ⟨hz1, hz2⟩
  refine ⟨hz1, fun hzE => hz2 (h z hz1 hzE)⟩

lemma jensen_ge {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall (2 : ℂ) R))
    (h2 : f 2 ≠ 0) : Real.log ‖f 2‖ ≤ Real.circleAverage (fun x => Real.log ‖f x‖) 2 R := by
  have hf' : AnalyticOnNhd ℂ f (closedBall (2 : ℂ) |R|) := by rwa [abs_of_pos hR]
  rw [hf'.circleAverage_log_norm hR.ne' h2]
  have : 0 ≤ ∑ᶠ u, ((MeromorphicOn.divisor f (closedBall (2 : ℂ) |R|)) u : ℝ) *
      Real.log (R * ‖(2 : ℂ) - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ closedBall (2 : ℂ) |R|
    · apply mul_nonneg
      · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf') u
      · by_cases h0 : ‖(2 : ℂ) - u‖ = 0
        · rw [h0, inv_zero, mul_zero, Real.log_zero]
        · apply Real.log_nonneg
          rw [mem_closedBall, dist_eq_norm, abs_of_pos hR, norm_sub_rev] at hu
          rw [← div_eq_mul_inv, le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
          linarith
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  linarith

theorem harm_lower {f g : ℂ → ℂ} (s : Finset ℂ) (D : ℂ → ℝ) (E : Set ℂ) (hE : E.Finite)
    (hD : ∀ u, 0 ≤ D u) (hs : ∀ u ∈ s, ‖u - 2‖ ≤ 11 / 4)
    (hg : AnalyticOnNhd ℂ g (closedBall (2 : ℂ) (5 / 2)))
    (hg0 : ∀ z ∈ closedBall (2 : ℂ) (5 / 2), g z ≠ 0)
    (hlog : ∀ z ∈ closedBall (2 : ℂ) (5 / 2), z ∉ E →
      Real.log ‖f z‖ = ∑ u ∈ s, D u * Real.log ‖z - u‖ + Real.log ‖g z‖)
    (hf : AnalyticOnNhd ℂ f (closedBall (2 : ℂ) (5 / 2)))
    {B c₀ : ℝ} (hB : 1 ≤ B) (hc₀ : 0 < c₀) (hc₀B : c₀ ≤ B)
    (hbd : ∀ z ∈ sphere (2 : ℂ) (5 / 2), ‖f z‖ ≤ B) (h2 : c₀ ≤ ‖f 2‖)
    {w : ℂ} (hw : ‖w - 2‖ ≤ 9 / 4) :
    -19 * (Real.log (B / c₀) + (∑ u ∈ s, D u) * Real.log 6) ≤ Real.log ‖g w‖ := by
  set R : ℝ := 5 / 2 with hRdef
  clear_value R
  have hR : 0 < R := by rw [hRdef]; norm_num
  have habs : |R| = R := abs_of_pos hR
  set v : ℂ → ℝ := fun z => Real.log ‖g z‖ with hv
  set v' : ℂ → ℝ := fun z => Real.log ‖f z‖ - ∑ u ∈ s, D u * Real.log ‖z - u‖ with hv'
  set P : ℂ → ℝ := poissonKernel 2 w with hP
  have hwb : w ∈ ball (2 : ℂ) R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hharm : InnerProductSpace.HarmonicOnNhd v (closedBall (2 : ℂ) R) :=
    fun z hz => (hg z hz).harmonicAt_log_norm (hg0 z hz)
  have hpois := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm hwb
  have hPz : ∀ z ∈ sphere (2 : ℂ) R, 0 ≤ P z ∧ P z ≤ (R + ‖w - 2‖) / (R - ‖w - 2‖) := by
    intro z hz
    have e : P z = ((z - 2 + (w - 2)) / (z - 2 - (w - 2))).re := by
      rw [hP, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    rw [e]
    refine ⟨le_trans ?_ (le_re_herglotzRieszKernel hz hwb), re_herglotzRieszKernel_le hz hwb⟩
    apply div_nonneg <;> linarith [norm_nonneg (w - 2)]
  have hK : (R + ‖w - 2‖) / (R - ‖w - 2‖) ≤ 19 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  set K := (R + ‖w - 2‖) / (R - ‖w - 2‖) with hKdef
  have hK0 : 0 ≤ K := by apply div_nonneg <;> linarith [norm_nonneg (w - 2)]
  have hPvc : CircleIntegrable (P • v) 2 R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z hz
    have hzw : z - 2 - (w - 2) ≠ 0 := by
      intro h0
      have : z = w := by linear_combination h0
      rw [this, mem_sphere, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm] at hwb
      linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.smul
    · rw [hP, poissonKernel_eq_re_herglotzRieszKernel]
      apply Complex.continuous_re.continuousAt.comp
      rw [show herglotzRieszKernel 2 w = fun z => (z - 2 + (w - 2)) / (z - 2 - (w - 2)) from
        funext (herglotzRieszKernel_def 2 w)]
      exact ContinuousAt.div (f := fun z => z - 2 + (w - 2)) (g := fun z => z - 2 - (w - 2))
        (by fun_prop) (by fun_prop) hzw
    · have hz' : z ∈ closedBall (2 : ℂ) R := sphere_subset_closedBall hz
      exact ((hg z hz').continuousAt.norm).log (norm_ne_zero_iff.2 (hg0 z hz'))
  have hEc : E.Countable := hE.countable
  have heq : ∀ z ∈ sphere (2 : ℂ) |R|, z ∉ E → (P • v) z = (P • v') z := by
    intro z hz hzE
    rw [habs] at hz
    have := hlog z (sphere_subset_closedBall hz) hzE
    simp only [Pi.smul_apply', smul_eq_mul, hv, hv']
    rw [this]; ring
  have hPv'c : CircleIntegrable (P • v') 2 R := ci_congr hR.ne' hPvc E hEc heq
  have hcong : Real.circleAverage (P • v) 2 R = Real.circleAverage (P • v') 2 R :=
    Real.circleAverage_congr_codiscreteWithin (eventuallyEq_codiscreteWithin_of_finite hE heq) hR.ne'
  set Lb : ℝ := Real.log B + (∑ u ∈ s, D u) * Real.log 6 with hLb
  have hfm : MeromorphicOn f (sphere (2 : ℂ) |R|) := by
    rw [habs]; exact (hf.mono sphere_subset_closedBall).meromorphicOn
  have hlf : CircleIntegrable (fun x => Real.log ‖f x‖) 2 R := hfm.circleIntegrable_log_norm
  have hRHS : CircleIntegrable (fun z => K • (Real.log ‖f z‖ - Lb)) 2 R :=
    (hlf.sub (circleIntegrable_const Lb 2 R)).const_smul
  have hmono : Real.circleAverage (fun z => K • (Real.log ‖f z‖ - Lb)) 2 R ≤
      Real.circleAverage (P • v') 2 R := by
    apply Real.circleAverage_mono hRHS hPv'c
    intro z hz
    rw [habs] at hz
    obtain ⟨hP0, hPK⟩ := hPz z hz
    have hy : Real.log ‖f z‖ ≤ Real.log B := by
      by_cases h0 : ‖f z‖ = 0
      · rw [h0, Real.log_zero]; exact Real.log_nonneg hB
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (hbd z hz)
    have hS : ∑ u ∈ s, D u * Real.log ‖z - u‖ ≤ (∑ u ∈ s, D u) * Real.log 6 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (hD u)
      by_cases h0 : ‖z - u‖ = 0
      · rw [h0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
      · apply Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        have h1 := hs u hu
        rw [mem_sphere, dist_eq_norm] at hz
        calc ‖z - u‖ = ‖(z - 2) - (u - 2)‖ := by ring_nf
          _ ≤ ‖z - 2‖ + ‖u - 2‖ := norm_sub_le _ _
          _ ≤ 6 := by linarith
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
    simp only [Pi.smul_apply', smul_eq_mul, hv']
    have hx : Real.log ‖f z‖ - Lb ≤ 0 := by rw [hLb]; nlinarith [Finset.sum_nonneg (fun u (_ : u ∈ s) => hD u), Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)]
    have h1 : (K - P z) * (Real.log ‖f z‖ - Lb) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
    have h2' : 0 ≤ P z * Real.log B := mul_nonneg hP0 hlogB
    have h3 : P z * (∑ u ∈ s, D u * Real.log ‖z - u‖) ≤ P z * ((∑ u ∈ s, D u) * Real.log 6) :=
      mul_le_mul_of_nonneg_left hS hP0
    rw [hLb] at h1 ⊢
    nlinarith
  have hjen := jensen_ge hR (hf) (by
    intro h0; rw [h0, norm_zero] at h2; linarith)
  have havg : Real.circleAverage (fun z => K • (Real.log ‖f z‖ - Lb)) 2 R =
      K * (Real.circleAverage (fun x => Real.log ‖f x‖) 2 R - Lb) := by
    rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_sub hlf (circleIntegrable_const Lb 2 R),
      Real.circleAverage_const, smul_eq_mul]
  have hmain : K * (Real.log c₀ - Lb) ≤ v w := by
    rw [← hpois, hcong]
    refine le_trans ?_ hmono
    rw [havg]
    apply mul_le_mul_of_nonneg_left _ hK0
    have : Real.log c₀ ≤ Real.log ‖f 2‖ := Real.log_le_log hc₀ h2
    linarith
  have hneg : Real.log c₀ - Lb ≤ 0 := by
    have : Real.log c₀ ≤ Real.log B := Real.log_le_log hc₀ hc₀B
    rw [hLb]
    nlinarith [Finset.sum_nonneg (fun u (_ : u ∈ s) => hD u), Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)]
  have h19 : 19 * (Real.log c₀ - Lb) ≤ K * (Real.log c₀ - Lb) := by nlinarith
  rw [Real.log_div (by linarith) hc₀.ne']
  have : -19 * (Real.log B - Real.log c₀ + (∑ u ∈ s, D u) * Real.log 6) = 19 * (Real.log c₀ - Lb) := by
    rw [hLb]; ring
  rw [this]
  exact h19.trans hmain

end ArtinGaloisProofs.e_approx
