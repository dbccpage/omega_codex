import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.IntegrandContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem iota_pos_and_le (ax : W.Ax c) (i : W.Fam) (hT : Real.exp (1 / (2 * c.y)) ≤ W.T i) :
    0 < W.ι i ∧ W.ι i ≤ 2 * c.y := by
  have hy : 0 < c.y := by unfold Consts.y; linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c]
  unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
  have hT2 := ax.T1 i
  have hL : 0 < Real.log (W.T i) := Real.log_pos (by linarith)
  have hL' : 1 / (2 * c.y) ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le (by linarith)).2 hT
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hL]
  have := mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ 2 * c.y)
  rwa [mul_one_div_cancel (by positivity)] at this

theorem step_i (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hEx : ArtinGalois.LabelledConfigurationBounds.MeanIntegralExchange) (ax : W.Ax c) (i : W.Fam) (hι : 0 < W.ι i)
    (hι' : W.ι i ≤ 2 * c.y) (e₂ : ℝ) (hY1 : 1 ≤ W.T i ^ e₂) (a : B.P → ℂ) (o : W.Ω i) (g : W.K → ℂ) (l M : ℝ)
    (Θ : B.P → ℂ) (hl : 1 ≤ l) (hg : g ∈ W.LenK i l) (ha : (Function.support a).Finite)
    (hX : ∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p)
    (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) :
    W.placewiseMean i (fun x => g x * bias W c i e₂ a (o, x)) Θ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I) *
        W.nu c i (W.ι i) fun cf => pr a (W.J cf) * D (sh (W.J cf) ((4 * W.ι i : ℝ) + t * I)) Θ *
          W.placewiseMean i g (Θ + sh (W.J cf) ((4 * W.ι i : ℝ) + t * I)) := by
  obtain ⟨⟨hMo, hMx, hP, -, hMe, -, -⟩, -, hCI, -, -, -, hCV⟩ := hT
  have hιϑ : W.ι i ≤ c.ϑ / 2 := by unfold Consts.y at hι'; linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c]
  have hY : 0 < W.T i ^ e₂ := by linarith
  obtain ⟨Cb, hCb0, hCb⟩ := exists_contourMajorant_le_rpow ax i
  rw [core hMo hMx hCV ax i hι hι' e₂ hY a ha hX hP hMe hY1 o g hl hg hΘ]
  set Φ : ℝ → List (Ptc B) → ℂ := fun t cf => ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + t * I) *
    kk (((4 * W.ι i : ℝ) : ℂ) + t * I) * (pr a (W.J cf) * D (sh (W.J cf) (((4 * W.ι i : ℝ) : ℂ) + t * I)) Θ *
      W.placewiseMean i g (Θ + sh (W.J cf) (((4 * W.ι i : ℝ) : ℂ) + t * I))) with hΦ
  have hRC : (0 : ℝ) ≤ c.R * Cb := by positivity
  have hM2 : M ≤ |M| + c.R * Cb := by have := le_abs_self M; linarith
  have hM3 : (c.R : ℝ) * Cb ≤ |M| + c.R * Cb := by have := abs_nonneg M; linarith
  have step1 : W.nu c i (W.ι i) (fun cf => pr a (W.J cf) *
      W.placewiseMean i (g * cut (QuadraticExpSeries fun p g => W.x i p g) (W.J cf) (W.T i ^ e₂)) Θ) =
      W.nu c i (W.ι i) (fun cf => (2 * Real.pi : ℂ)⁻¹ * ∫ t, Φ t cf) := by
    refine nu_congrP ax i _ _ _ fun k π t hπ hk => ?_
    have hon := onC_cfl i π hπ t
    have hlen : (lineConfiguration₂ W i π t).length ≤ c.R := (length_cfl i π t).le.trans hk
    have hσ : (0 : ℝ) < 4 * W.ι i := by linarith
    have hre : (((4 * W.ι i : ℝ) : ℂ)).re = 4 * W.ι i := by simp
    have hex := hEx B c W ax.a3 ax.pl i (|M| + c.R * Cb) (4 * W.ι i) (W.T i ^ e₂) l (W.J (lineConfiguration₂ W i π t)) Θ hσ hY hl
      (fun p hp => ArtinGaloisProofs.BiasLengthSymmetrySize.J_S _ p hp)
      (fun p => (norm_shift_J_le_rpow hMo ax i hι hιϑ hCb0 hCb hon hlen (by rw [hre]; linarith) p).trans
        (mul_le_mul_of_nonneg_right hM3 (by positivity)))
      (fun p => (hΘ p).trans (mul_le_mul_of_nonneg_right hM2 (by positivity)))
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_shift_J_mul_le hMo ax i hι hon hlen hre Θ)
        (summable_poolNormSum_mul_norm_shift hMo ax i hι Θ hΘs c.R)) g hg
    show pr a (W.J (lineConfiguration₂ W i π t)) * W.placewiseMean i (g * cut (QuadraticExpSeries fun p g => W.x i p g) (W.J (lineConfiguration₂ W i π t)) (W.T i ^ e₂)) Θ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ s, Φ s (lineConfiguration₂ W i π t)
    rw [hex, mul_left_comm, ← integral_const_mul]
    congr 1
    congr 1
    funext s
    simp only [hΦ]
    ring
  rw [step1, nu_smul ax]
  congr 1
  obtain ⟨Cm, hCm⟩ := mean_bd hMo ax i hι hιϑ hΘ hΘs hCb0 hCb c.R hl hg
  set Ca := ∑ p ∈ ha.toFinset, ‖a p‖ * (c.R * (PoolNormSum ax i (bar p) * (nm (bar p) : ℝ) ^ (W.ι i))) with hCa
  set CD := ∑' p, (c.R : ℝ) * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖ with hCD
  have hker := ArtinGaloisProofs.A6Wick.ker_int hCI hY (σ := 4 * W.ι i) (by linarith)
  have hfub := ArtinGaloisProofs.ConfigMeasureFubini.nu_fubini ax i hι hι' (volume : Measure ℝ) Φ
    (fun t => ‖ArtinGaloisProofs.A6Wick.ker (W.T i ^ e₂) (4 * W.ι i) t‖ * (Ca * Real.exp CD * Cm)) (hker.2.norm.mul_const _)
    (fun k π hπ => ⟨?_, ?_⟩)
  · rw [← hfub.2]
    congr 1
    funext t
    exact nu_smul ax i _ _ _
  · have hc := (hker.1.comp continuous_fst).mul (((continuous_auxiliary hMo ax i hι a ha π hπ).mul
      (cont_D hMo ax i hι hΘs π hπ)).mul (cont_M hMo ax i hι hιϑ hΘ hCb0 hCb hMe hl hg π hπ))
    exact hc.measurable
  · intro s t hk _
    have hon := onC_cfl i π hπ t
    have hlen : (lineConfiguration₂ W i π t).length ≤ c.R := (length_cfl i π t).le.trans hk
    have h1 : ‖pr a (W.J (lineConfiguration₂ W i π t))‖ ≤ Ca := by
      rw [pr_eq_sum_of_finite_support a ha]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h := Jsh_bd hMo ax i hι.le 0 (bar p) _ hon
      simp only [sh, neg_zero, Complex.cpow_zero, mul_one, Complex.zero_re, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) ?_)
      have := contourMajorant_nonneg ax i (bar p); positivity
    have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans h1
    have h2 : ‖D (sh (W.J (lineConfiguration₂ W i π t)) (u4 W i s)) Θ‖ ≤ Real.exp CD :=
      D_bd hMo ax i hι hon hlen (u4_re i s) Θ hΘs
    have h3 := hCm _ hon hlen _ (u4_re i s)
    show ‖ArtinGaloisProofs.A6Wick.ker (W.T i ^ e₂) (4 * W.ι i) s * (pr a (W.J (lineConfiguration₂ W i π t)) *
      D (sh (W.J (lineConfiguration₂ W i π t)) (u4 W i s)) Θ * W.placewiseMean i g (Θ + sh (W.J (lineConfiguration₂ W i π t)) (u4 W i s)))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hCa0) h3 (norm_nonneg _)
      (mul_nonneg hCa0 (Real.exp_pos _).le)) (norm_nonneg _)

end ArtinGaloisProofs.A6Aux
