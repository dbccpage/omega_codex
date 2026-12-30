import Mathlib
section
open MeasureTheory Set Filter Topology Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
theorem rho_cont {ξ : ℝ → ℝ} (hc : Continuous ξ) (hs : HasCompactSupport ξ) :
    ContinuousOn (fun t : ℝ => if 0 < t then ξ (-Real.log t) else 0) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.subset_closedBall 0
  intro t ht
  rcases eq_or_lt_of_le ht.1 with e | tp
  · subst e
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) continuousWithinAt_const ?_ (by simp)
    have : ∀ᶠ t in 𝓝 (0 : ℝ), t < Real.exp (-(|M| + 1)) := gt_mem_nhds (Real.exp_pos _)
    filter_upwards [nhdsWithin_le_nhds this] with x hx
    split_ifs with h
    · refine image_eq_zero_of_notMem_tsupport fun m => ?_
      have := hM m
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      have l : -Real.log x > |M| + 1 := by
        have := Real.log_lt_log h hx
        rw [Real.log_exp] at this; linarith
      have := le_abs_self (-Real.log x)
      linarith [abs_nonneg M, le_abs_self M]
    · rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have : (fun t : ℝ => if 0 < t then ξ (-Real.log t) else 0) =ᶠ[𝓝 t] fun t => ξ (-Real.log t) :=
      (lt_mem_nhds tp).mono fun x hx => if_pos hx
    refine ContinuousAt.congr ?_ this.symm
    exact hc.continuousAt.comp (Real.continuousAt_log tp.ne').neg
theorem lerch_laplace_injective {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0))
    (h : ∀ n : ℕ, ∫ v in Ioi (0 : ℝ), (Real.exp (-(n * v)) : ℂ) * g v = 0) :
    ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), g v = 0 := by
  have G : Integrable (indicator (Ioi 0) g) := (integrable_indicator_iff measurableSet_Ioi).2 hg
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero G.locallyIntegrable (μ := volume) fun ξ hξ hs => by
    have e1 : (fun x => ξ x • (Ioi 0).indicator g x) = (Ioi 0).indicator (fun x => ξ x • g x) := by
      funext x; by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
    rw [e1, integral_indicator measurableSet_Ioi]
    set I := ∫ x in Ioi (0 : ℝ), ξ x • g x
    set N := ∫ x in Ioi (0 : ℝ), ‖g x‖
    have N0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    have bd : ∀ ε > 0, ‖I‖ ≤ ε * N := fun ε hε => by
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ (rho_cont hξ.continuous hs) ε hε
      have i1 : ∀ i : ℕ, IntegrableOn (fun v : ℝ => ((p.coeff i * Real.exp (-(i * v)) : ℝ) : ℂ) * g v) (Ioi 0) := fun i => by
        refine hg.bdd_mul (c := |p.coeff i|) ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) => ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop))
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
          have : (0 : ℝ) ≤ i * v := by positivity
          linarith
      have z : ∫ v in Ioi (0 : ℝ), ((p.eval (Real.exp (-v)) : ℝ) : ℂ) * g v = 0 := by
        have e : ∀ v : ℝ, ((p.eval (Real.exp (-v)) : ℝ) : ℂ) * g v =
            ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i * Real.exp (-(i * v)) : ℝ) : ℂ) * g v := fun v => by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, eval_eq_sum_range]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.exp_nat_mul]; ring_nf
        simp_rw [e]
        rw [integral_finsetSum _ fun i _ => i1 i]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp_rw [Complex.ofReal_mul, mul_assoc]
        rw [integral_const_mul, h i, mul_zero]
      have i2 : IntegrableOn (fun v : ℝ => ((p.eval (Real.exp (-v)) : ℝ) : ℂ) * g v) (Ioi 0) := by
        refine (integrable_finsetSum (Finset.range (p.natDegree + 1)) fun i _ => i1 i).congr (.of_forall fun v => ?_)
        dsimp only
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, eval_eq_sum_range]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul]; ring_nf
      have i3 : IntegrableOn (fun v : ℝ => ξ v • g v) (Ioi 0) := by
        obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hξ.continuous
        refine (hg.bdd_mul (f := fun v => (ξ v : ℂ)) (c := C) (Continuous.aestronglyMeasurable (by fun_prop))
          (.of_forall fun v => by rw [Complex.norm_real]; exact hC v)).congr (.of_forall fun v => by simp [Complex.real_smul])
      have eI : I = ∫ v in Ioi (0 : ℝ), (((ξ v - p.eval (Real.exp (-v))) : ℝ) : ℂ) * g v := by
        rw [show (fun v : ℝ => (((ξ v - p.eval (Real.exp (-v))) : ℝ) : ℂ) * g v) =
          fun v => ξ v • g v - ((p.eval (Real.exp (-v)) : ℝ) : ℂ) * g v from funext fun v => by
            rw [Complex.real_smul]; push_cast; ring, integral_sub i3 i2, z, sub_zero]
      rw [eI]
      calc _ ≤ ∫ v in Ioi (0 : ℝ), ε * ‖g v‖ := by
            refine norm_integral_le_of_norm_le (hg.norm.const_mul ε) ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have m : Real.exp (-v) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
            have := hp _ m
            simp only [Real.exp_pos, if_true, Real.log_exp, neg_neg] at this
            rw [abs_sub_comm]; exact this.le
        _ = ε * N := integral_const_mul _ _
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
    have := bd (ε / (N + 1)) (by positivity)
    have : ε / (N + 1) * N ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact (ae_restrict_iff' measurableSet_Ioi).2 (key.mono fun x hx hx' => by rwa [indicator_of_mem hx'] at hx)
theorem gauss_int {b : ℝ} (hb : 0 < b) : ∫ x : ℂ, Real.exp (-b * ‖x‖ ^ 2) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]; norm_num
theorem integrable_gaussian_complex_norm_sq {b : ℝ} (hb : 0 < b) : Integrable fun x : ℂ => Real.exp (-b * ‖x‖ ^ 2) :=
  Integrable.of_integral_ne_zero (by rw [gauss_int hb]; positivity)
theorem one_div_cpow' {A : ℝ} (hA : 0 < A) (s : ℂ) : (1 / (A : ℂ)) ^ s = (A : ℂ) ^ (-s) := by
  rw [one_div, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hA.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
def ComplexSubordinationKernel (ψ : ℂ → ℂ) (s : ℂ) (p : ℝ) (z : ℂ × ℝ) : ℂ :=
  ψ z.1 * ((z.2 : ℂ) ^ (s - 1) * Complex.exp (-((z.2 * (p + ‖z.1‖ ^ 2) : ℝ) : ℂ)))
def ComplexGaussianIntegral (ψ : ℂ → ℂ) (v : ℝ) : ℂ := ∫ x : ℂ, ψ x * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ))
theorem subordinationKernel_norm (ψ : ℂ → ℂ) (s : ℂ) (p : ℝ) (x : ℂ) {v : ℝ} (hv : 0 < v) :
    ‖ComplexSubordinationKernel ψ s p (x, v)‖ = ‖ψ x‖ * (v ^ (s.re - 1) * Real.exp (-((p + ‖x‖ ^ 2) * v))) := by
  rw [ComplexSubordinationKernel, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
  congr 3; ring
theorem subordinationKernel_meas {ψ : ℂ → ℂ} (hc : Continuous ψ) (s : ℂ) (p : ℝ) :
    AEStronglyMeasurable (ComplexSubordinationKernel ψ s p) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold ComplexSubordinationKernel
  have : Measurable fun z : ℂ × ℝ => ψ z.1 := hc.measurable.comp measurable_fst
  fun_prop
theorem integrable_complexSubordinationKernel {s : ℂ} (hs : 0 < s.re) {ψ : ℂ → ℂ} (hc : Continuous ψ) {C r : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 < r + s.re) {p : ℝ} (hp : 0 < p) :
    Integrable (ComplexSubordinationKernel ψ s p) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set σ := s.re
  have C0 : 0 ≤ C := by have := hb 0; simp at this; linarith [norm_nonneg (ψ 0)]
  refine (integrable_prod_iff (subordinationKernel_meas hc s p)).2 ⟨.of_forall fun x => ?_, ?_⟩
  · have hA : 0 < p + ‖x‖ ^ 2 := by positivity
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (b := p + ‖x‖ ^ 2) (by linarith) one_pos hA
    refine (this.const_mul ‖ψ x‖).mono' (Measurable.aestronglyMeasurable (by unfold ComplexSubordinationKernel; fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) => ?_)
    rw [subordinationKernel_norm ψ s p x hv, Real.rpow_one, neg_mul]
  · set m := min p 1
    have hm : 0 < m := lt_min hp one_pos
    have e : ∀ x, ∫ v in Ioi (0 : ℝ), ‖ComplexSubordinationKernel ψ s p (x, v)‖ = ‖ψ x‖ * ((1 / (p + ‖x‖ ^ 2)) ^ σ * Real.Gamma σ) := fun x => by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun v (hv : 0 < v) => subordinationKernel_norm ψ s p x hv), integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity)]
    simp_rw [e]
    have ib : Integrable fun x : ℂ => (1 + ‖x‖ ^ 2) ^ (-(r + σ)) := by
      have := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 2 * (r + σ))
        (by rw [Complex.finrank_real_complex]; push_cast; linarith)
      refine this.congr (.of_forall fun x => ?_)
      simp only; congr 1; ring
    refine (ib.const_mul (C * m ^ (-σ) * Real.Gamma σ)).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun x => ?_)
    · have : ∀ x : ℂ, p + ‖x‖ ^ 2 ≠ 0 := fun x => by positivity
      refine (continuous_norm.comp hc).mul (Continuous.mul ?_ continuous_const)
      exact (continuous_const.div (by fun_prop) this).rpow_const fun x => Or.inr hs.le
    · have hB : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hA : 0 < p + ‖x‖ ^ 2 := by positivity
      have g0 := Real.Gamma_pos_of_pos hs
      have mA : m * (1 + ‖x‖ ^ 2) ≤ p + ‖x‖ ^ 2 := by
        have := min_le_left p 1; have := min_le_right p 1
        nlinarith [sq_nonneg ‖x‖]
      have b1 : (1 / (p + ‖x‖ ^ 2)) ^ σ ≤ m ^ (-σ) * (1 + ‖x‖ ^ 2) ^ (-σ) := by
        calc _ ≤ (1 / (m * (1 + ‖x‖ ^ 2))) ^ σ :=
              Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) mA) hs.le
          _ = _ := by rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hm.le hB.le, mul_inv,
              ← Real.rpow_neg hm.le, ← Real.rpow_neg hB.le]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ‖ψ x‖ * ((1 / (p + ‖x‖ ^ 2)) ^ σ * Real.Gamma σ)
          ≤ (C * (1 + ‖x‖ ^ 2) ^ (-r)) * ((m ^ (-σ) * (1 + ‖x‖ ^ 2) ^ (-σ)) * Real.Gamma σ) := by
            gcongr; exact hb x
        _ = _ := by rw [neg_add, Real.rpow_add hB]; ring
theorem complex_subordination_identity {s : ℂ} (hs : 0 < s.re) {ψ : ℂ → ℂ} (hc : Continuous ψ) {C r : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 < r + s.re) {p : ℝ} (hp : 0 < p) :
    Complex.Gamma s * ∫ x : ℂ, ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s) =
      ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * ComplexGaussianIntegral ψ v := by
  have I := integrable_complexSubordinationKernel hs hc hb hq hp
  have e1 : ∀ x : ℂ, ∫ v in Ioi (0 : ℝ), ComplexSubordinationKernel ψ s p (x, v) = Complex.Gamma s * (ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s)) := fun x => by
    have hA : 0 < p + ‖x‖ ^ 2 := by positivity
    simp only [ComplexSubordinationKernel]
    rw [integral_const_mul]
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hA
    rw [one_div_cpow' hA] at this
    have e : ∫ a in Ioi (0 : ℝ), (a : ℂ) ^ (s - 1) * Complex.exp (-((a * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(((p + ‖x‖ ^ 2 : ℝ) : ℂ) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun v _ => by push_cast; ring_nf
    rw [e, this]; ring
  have e2 : ∀ v : ℝ, ∫ x : ℂ, ComplexSubordinationKernel ψ s p (x, v) = (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * ComplexGaussianIntegral ψ v := fun v => by
    simp only [ComplexSubordinationKernel, ComplexGaussianIntegral]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    have : Complex.exp (-((v * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) = Complex.exp (-((v * p : ℝ) : ℂ)) * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  calc _ = ∫ x : ℂ, ∫ v in Ioi (0 : ℝ), ComplexSubordinationKernel ψ s p (x, v) := by rw [← integral_const_mul]; simp_rw [e1]
    _ = ∫ v in Ioi (0 : ℝ), ∫ x : ℂ, ComplexSubordinationKernel ψ s p (x, v) := integral_integral_swap (f := fun x v => ComplexSubordinationKernel ψ s p (x, v)) I
    _ = _ := by simp_rw [e2]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
theorem integral_complexSubordinationKernel (ψ : ℂ → ℂ) (s : ℂ) (p v : ℝ) :
    ∫ x : ℂ, ComplexSubordinationKernel ψ s p (x, v) = (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * ComplexGaussianIntegral ψ v := by
  simp only [ComplexSubordinationKernel, ComplexGaussianIntegral]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  have : Complex.exp (-((v * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) = Complex.exp (-((v * p : ℝ) : ℂ)) * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this]; ring
theorem subord {s : ℂ} (hs : 0 < s.re) {ψ : ℂ → ℂ} (hc : Continuous ψ) {C r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 < r + s.re)
    (h : ∀ p : ℝ, 0 < p → ∫ x : ℂ, ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s) = 0) : ψ 0 = 0 := by
  have hL : ∀ p : ℝ, 0 < p → ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * ComplexGaussianIntegral ψ v = 0 :=
    fun p hp => by rw [← complex_subordination_identity hs hc hb hq hp, h p hp, mul_zero]
  set g : ℝ → ℂ := fun v => (v : ℂ) ^ (s - 1) * Complex.exp (-((v * 1 : ℝ) : ℂ)) * ComplexGaussianIntegral ψ v
  have ig : IntegrableOn g (Ioi 0) := by
    have := (integrable_complexSubordinationKernel hs hc hb hq one_pos).integral_prod_right
    exact this.congr (.of_forall fun v => integral_complexSubordinationKernel ψ s 1 v)
  have hz : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), g v = 0 := lerch_laplace_injective ig fun n => by
    rw [← hL (n + 1) (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [g, Complex.ofReal_exp]
    have : Complex.exp (-((v * (n + 1 : ℝ) : ℝ) : ℂ)) = Complex.exp (((-(n * v) : ℝ) : ℂ)) * Complex.exp (-((v * 1 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  have hG : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ComplexGaussianIntegral ψ v = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with v hv (vp : 0 < v)
    simp only [g] at hv
    have a : (v : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun e => (Complex.ofReal_ne_zero.2 vp.ne') e.1
    exact (mul_eq_zero.1 hv).resolve_left (mul_ne_zero a (Complex.exp_ne_zero _))
  have fr : ∃ᶠ c : ℝ in atTop, ComplexGaussianIntegral ψ (c ^ 2 + 1) = 0 := by
    rw [Filter.frequently_atTop]
    intro a
    by_contra! hne
    set A := max a 0 ^ 2 + 1
    have h1 : ∀ v, A < v → ComplexGaussianIntegral ψ v ≠ 0 := fun v hv => by
      have v1 : 0 ≤ v - 1 := by nlinarith [sq_nonneg (max a 0)]
      have := hne (Real.sqrt (v - 1)) (by
        refine le_trans (le_max_left a 0) (Real.le_sqrt_of_sq_le ?_)
        linarith)
      rwa [Real.sq_sqrt v1, sub_add_cancel] at this
    have h2 : volume (Ioi A) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hG] with v hv
      intro m
      exact h1 v m (hv (lt_trans (show (0 : ℝ) < A by positivity) m))
    rw [Real.volume_Ioi] at h2
    exact ENNReal.top_ne_zero h2
  set φ : ℂ → ℝ := fun x => Real.exp (-‖x‖ ^ 2) / Real.pi
  have g1 : ∫ x : ℂ, Real.exp (-‖x‖ ^ 2) = Real.pi := by
    have := gauss_int (b := 1) one_pos
    simp only [neg_mul, one_mul, div_one] at this; exact this
  have hφ1 : ∫ x, φ x = 1 := by
    simp only [φ]; rw [integral_div, g1, div_self Real.pi_pos.ne']
  have hφt : Tendsto (fun x : ℂ => ‖x‖ ^ Module.finrank ℝ ℂ * φ x) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [Complex.finrank_real_complex]
    have t1 : Tendsto (fun x : ℂ => ‖x‖ ^ 2) (Bornology.cobounded ℂ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
    have t2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t1).div_const Real.pi
    rw [zero_div] at t2
    refine t2.congr fun x => ?_
    simp [φ, pow_one, mul_div_assoc]
  set g₁ : ℂ → ℂ := fun x => (Real.exp (-‖x‖ ^ 2) : ℂ) * ψ x
  have C0 : 0 ≤ C := by have := hb 0; simp at this; linarith [norm_nonneg (ψ 0)]
  have ig₁ : Integrable g₁ := by
    have gi : Integrable fun x : ℂ => Real.exp (-‖x‖ ^ 2) := by
      have := integrable_gaussian_complex_norm_sq (b := 1) one_pos; simpa using this
    refine (gi.const_mul C).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hb x).trans ?_) (Real.exp_pos _).le
    exact mul_le_of_le_one_right C0 (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
  have T := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (fun x => by positivity) hφ1 hφt ig₁
    (by fun_prop)
  have e : ∀ c : ℝ, ∫ x, (c ^ Module.finrank ℝ ℂ * φ (c • x)) • g₁ x = ((c ^ 2 / Real.pi : ℝ) : ℂ) * ComplexGaussianIntegral ψ (c ^ 2 + 1) := fun c => by
    rw [Complex.finrank_real_complex, ComplexGaussianIntegral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [φ, g₁, Complex.real_smul]
    rw [show ‖(c : ℂ) * x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    push_cast
    rw [show ((c : ℂ) ^ 2 * (Complex.exp (-((c : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2)) / (Real.pi : ℂ))) * (Complex.exp (-(‖x‖ : ℂ) ^ 2) * ψ x) =
      (c : ℂ) ^ 2 / (Real.pi : ℂ) * (ψ x * (Complex.exp (-((c : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2)) * Complex.exp (-(‖x‖ : ℂ) ^ 2))) by ring,
      ← Complex.exp_add]
    congr 3; ring
  simp_rw [e] at T
  have : g₁ 0 = ψ 0 := by simp [g₁]
  rw [this] at T
  exact tendsto_nhds_unique_of_frequently_eq T tendsto_const_nhds (fr.mono fun c hc => by rw [hc, mul_zero])
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open MeasureTheory Set Filter Topology Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (lerch_laplace_injective one_div_cpow')
theorem gauss_int {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ ((1 : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Module.finrank_self]; norm_num
theorem integrable_gaussian_real_norm_sq {b : ℝ} (hb : 0 < b) : Integrable fun x : ℝ => Real.exp (-b * ‖x‖ ^ 2) :=
  Integrable.of_integral_ne_zero (by rw [gauss_int hb]; have : 0 < Real.pi / b := by positivity
                                     exact (Real.rpow_pos_of_pos this _).ne')
theorem one_div_cpow' {A : ℝ} (hA : 0 < A) (s : ℂ) : (1 / (A : ℂ)) ^ s = (A : ℂ) ^ (-s) := by
  rw [one_div, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hA.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
def RealSubordinationKernel (ψ : ℝ → ℂ) (s : ℂ) (p : ℝ) (z : ℝ × ℝ) : ℂ :=
  ψ z.1 * ((z.2 : ℂ) ^ (s - 1) * Complex.exp (-((z.2 * (p + ‖z.1‖ ^ 2) : ℝ) : ℂ)))
def RealGaussianIntegral (ψ : ℝ → ℂ) (v : ℝ) : ℂ := ∫ x : ℝ, ψ x * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ))
theorem subordinationKernel_norm (ψ : ℝ → ℂ) (s : ℂ) (p : ℝ) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖RealSubordinationKernel ψ s p (x, v)‖ = ‖ψ x‖ * (v ^ (s.re - 1) * Real.exp (-((p + ‖x‖ ^ 2) * v))) := by
  rw [RealSubordinationKernel, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
  congr 3; ring
theorem subordinationKernel_meas {ψ : ℝ → ℂ} (hc : Continuous ψ) (s : ℂ) (p : ℝ) :
    AEStronglyMeasurable (RealSubordinationKernel ψ s p) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold RealSubordinationKernel
  have : Measurable fun z : ℝ × ℝ => ψ z.1 := hc.measurable.comp measurable_fst
  fun_prop
theorem integrable_realSubordinationKernel {s : ℂ} (hs : 0 < s.re) {ψ : ℝ → ℂ} (hc : Continuous ψ) {C r : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 / 2 < r + s.re) {p : ℝ} (hp : 0 < p) :
    Integrable (RealSubordinationKernel ψ s p) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set σ := s.re
  have C0 : 0 ≤ C := by have := hb 0; simp at this; linarith [norm_nonneg (ψ 0)]
  refine (integrable_prod_iff (subordinationKernel_meas hc s p)).2 ⟨.of_forall fun x => ?_, ?_⟩
  · have hA : 0 < p + ‖x‖ ^ 2 := by positivity
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (b := p + ‖x‖ ^ 2) (by linarith) one_pos hA
    refine (this.const_mul ‖ψ x‖).mono' (Measurable.aestronglyMeasurable (by unfold RealSubordinationKernel; fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) => ?_)
    rw [subordinationKernel_norm ψ s p x hv, Real.rpow_one, neg_mul]
  · set m := min p 1
    have hm : 0 < m := lt_min hp one_pos
    have e : ∀ x, ∫ v in Ioi (0 : ℝ), ‖RealSubordinationKernel ψ s p (x, v)‖ = ‖ψ x‖ * ((1 / (p + ‖x‖ ^ 2)) ^ σ * Real.Gamma σ) := fun x => by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun v (hv : 0 < v) => subordinationKernel_norm ψ s p x hv), integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity)]
    simp_rw [e]
    have ib : Integrable fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(r + σ)) := by
      have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * (r + σ))
        (by rw [Module.finrank_self]; push_cast; linarith)
      refine this.congr (.of_forall fun x => ?_)
      simp only; congr 1; ring
    refine (ib.const_mul (C * m ^ (-σ) * Real.Gamma σ)).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun x => ?_)
    · have : ∀ x : ℝ, p + ‖x‖ ^ 2 ≠ 0 := fun x => by positivity
      refine (continuous_norm.comp hc).mul (Continuous.mul ?_ continuous_const)
      exact (continuous_const.div (by fun_prop) this).rpow_const fun x => Or.inr hs.le
    · have hB : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hA : 0 < p + ‖x‖ ^ 2 := by positivity
      have g0 := Real.Gamma_pos_of_pos hs
      have mA : m * (1 + ‖x‖ ^ 2) ≤ p + ‖x‖ ^ 2 := by
        have := min_le_left p 1; have := min_le_right p 1
        nlinarith [sq_nonneg ‖x‖]
      have b1 : (1 / (p + ‖x‖ ^ 2)) ^ σ ≤ m ^ (-σ) * (1 + ‖x‖ ^ 2) ^ (-σ) := by
        calc _ ≤ (1 / (m * (1 + ‖x‖ ^ 2))) ^ σ :=
              Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) mA) hs.le
          _ = _ := by rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hm.le hB.le, mul_inv,
              ← Real.rpow_neg hm.le, ← Real.rpow_neg hB.le]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ‖ψ x‖ * ((1 / (p + ‖x‖ ^ 2)) ^ σ * Real.Gamma σ)
          ≤ (C * (1 + ‖x‖ ^ 2) ^ (-r)) * ((m ^ (-σ) * (1 + ‖x‖ ^ 2) ^ (-σ)) * Real.Gamma σ) := by
            gcongr; exact hb x
        _ = _ := by rw [neg_add, Real.rpow_add hB]; ring
theorem real_subordination_identity {s : ℂ} (hs : 0 < s.re) {ψ : ℝ → ℂ} (hc : Continuous ψ) {C r : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 / 2 < r + s.re) {p : ℝ} (hp : 0 < p) :
    Complex.Gamma s * ∫ x : ℝ, ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s) =
      ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * RealGaussianIntegral ψ v := by
  have I := integrable_realSubordinationKernel hs hc hb hq hp
  have e1 : ∀ x : ℝ, ∫ v in Ioi (0 : ℝ), RealSubordinationKernel ψ s p (x, v) = Complex.Gamma s * (ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s)) := fun x => by
    have hA : 0 < p + ‖x‖ ^ 2 := by positivity
    simp only [RealSubordinationKernel]
    rw [integral_const_mul]
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hA
    rw [one_div_cpow' hA] at this
    have e : ∫ a in Ioi (0 : ℝ), (a : ℂ) ^ (s - 1) * Complex.exp (-((a * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(((p + ‖x‖ ^ 2 : ℝ) : ℂ) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun v _ => by push_cast; ring_nf
    rw [e, this]; ring
  have e2 : ∀ v : ℝ, ∫ x : ℝ, RealSubordinationKernel ψ s p (x, v) = (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * RealGaussianIntegral ψ v := fun v => by
    simp only [RealSubordinationKernel, RealGaussianIntegral]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    have : Complex.exp (-((v * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) = Complex.exp (-((v * p : ℝ) : ℂ)) * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  calc _ = ∫ x : ℝ, ∫ v in Ioi (0 : ℝ), RealSubordinationKernel ψ s p (x, v) := by rw [← integral_const_mul]; simp_rw [e1]
    _ = ∫ v in Ioi (0 : ℝ), ∫ x : ℝ, RealSubordinationKernel ψ s p (x, v) := integral_integral_swap (f := fun x v => RealSubordinationKernel ψ s p (x, v)) I
    _ = _ := by simp_rw [e2]
theorem integral_realSubordinationKernel (ψ : ℝ → ℂ) (s : ℂ) (p v : ℝ) :
    ∫ x : ℝ, RealSubordinationKernel ψ s p (x, v) = (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * RealGaussianIntegral ψ v := by
  simp only [RealSubordinationKernel, RealGaussianIntegral]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  have : Complex.exp (-((v * (p + ‖x‖ ^ 2) : ℝ) : ℂ)) = Complex.exp (-((v * p : ℝ) : ℂ)) * Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this]; ring
theorem subord {s : ℂ} (hs : 0 < s.re) {ψ : ℝ → ℂ} (hc : Continuous ψ) {C r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r)) (hq : 1 / 2 < r + s.re)
    (h : ∀ p : ℝ, 0 < p → ∫ x : ℝ, ψ x * ((p + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-s) = 0) : ψ 0 = 0 := by
  have hL : ∀ p : ℝ, 0 < p → ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((v * p : ℝ) : ℂ)) * RealGaussianIntegral ψ v = 0 :=
    fun p hp => by rw [← real_subordination_identity hs hc hb hq hp, h p hp, mul_zero]
  set g : ℝ → ℂ := fun v => (v : ℂ) ^ (s - 1) * Complex.exp (-((v * 1 : ℝ) : ℂ)) * RealGaussianIntegral ψ v
  have ig : IntegrableOn g (Ioi 0) := by
    have := (integrable_realSubordinationKernel hs hc hb hq one_pos).integral_prod_right
    exact this.congr (.of_forall fun v => integral_realSubordinationKernel ψ s 1 v)
  have hz : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), g v = 0 := lerch_laplace_injective ig fun n => by
    rw [← hL (n + 1) (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [g, Complex.ofReal_exp]
    have : Complex.exp (-((v * (n + 1 : ℝ) : ℝ) : ℂ)) = Complex.exp (((-(n * v) : ℝ) : ℂ)) * Complex.exp (-((v * 1 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  have hG : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), RealGaussianIntegral ψ v = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with v hv (vp : 0 < v)
    simp only [g] at hv
    have a : (v : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun e => (Complex.ofReal_ne_zero.2 vp.ne') e.1
    exact (mul_eq_zero.1 hv).resolve_left (mul_ne_zero a (Complex.exp_ne_zero _))
  have fr : ∃ᶠ c : ℝ in atTop, RealGaussianIntegral ψ (c ^ 2 + 1) = 0 := by
    rw [Filter.frequently_atTop]
    intro a
    by_contra! hne
    set A := max a 0 ^ 2 + 1
    have h1 : ∀ v, A < v → RealGaussianIntegral ψ v ≠ 0 := fun v hv => by
      have v1 : 0 ≤ v - 1 := by nlinarith [sq_nonneg (max a 0)]
      have := hne (Real.sqrt (v - 1)) (by
        refine le_trans (le_max_left a 0) (Real.le_sqrt_of_sq_le ?_)
        linarith)
      rwa [Real.sq_sqrt v1, sub_add_cancel] at this
    have h2 : volume (Ioi A) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hG] with v hv
      intro m
      exact h1 v m (hv (lt_trans (show (0 : ℝ) < A by positivity) m))
    rw [Real.volume_Ioi] at h2
    exact ENNReal.top_ne_zero h2
  set P : ℝ := Real.pi ^ ((1 : ℝ) / 2)
  have P0 : 0 < P := Real.rpow_pos_of_pos Real.pi_pos _
  set φ : ℝ → ℝ := fun x => Real.exp (-‖x‖ ^ 2) / P
  have g1 : ∫ x : ℝ, Real.exp (-‖x‖ ^ 2) = P := by
    have := gauss_int (b := 1) one_pos
    simp only [neg_mul, one_mul, div_one] at this; exact this
  have hφ1 : ∫ x, φ x = 1 := by
    simp only [φ]; rw [integral_div, g1, div_self P0.ne']
  have hφt : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * φ x) (Bornology.cobounded ℝ) (𝓝 0) := by
    rw [Module.finrank_self]
    have t1 : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (Bornology.cobounded ℝ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
    have t2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t1).div_const P
    rw [zero_div] at t2
    have ev : ∀ᶠ x : ℝ in Bornology.cobounded ℝ, 1 ≤ ‖x‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop 1
    refine squeeze_zero' (.of_forall fun x => by simp only [φ]; positivity) (ev.mono fun x hx => ?_) t2
    simp only [φ, Function.comp, pow_one, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ P0.le
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  set g₁ : ℝ → ℂ := fun x => (Real.exp (-‖x‖ ^ 2) : ℂ) * ψ x
  have C0 : 0 ≤ C := by have := hb 0; simp at this; linarith [norm_nonneg (ψ 0)]
  have ig₁ : Integrable g₁ := by
    have gi : Integrable fun x : ℝ => Real.exp (-‖x‖ ^ 2) := by
      have := integrable_gaussian_real_norm_sq (b := 1) one_pos; simpa using this
    refine (gi.const_mul C).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hb x).trans ?_) (Real.exp_pos _).le
    exact mul_le_of_le_one_right C0 (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
  have T := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (fun x => by positivity) hφ1 hφt ig₁
    (by fun_prop)
  have e : ∀ c : ℝ, ∫ x, (c ^ Module.finrank ℝ ℝ * φ (c • x)) • g₁ x = ((c / P : ℝ) : ℂ) * RealGaussianIntegral ψ (c ^ 2 + 1) := fun c => by
    rw [Module.finrank_self, RealGaussianIntegral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [φ, g₁, Complex.real_smul]
    rw [show ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
    push_cast
    rw [show ((c : ℂ) ^ 1 * (Complex.exp (-((c : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2)) / (P : ℂ))) * (Complex.exp (-(‖x‖ : ℂ) ^ 2) * ψ x) =
      (c : ℂ) / (P : ℂ) * (ψ x * (Complex.exp (-((c : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2)) * Complex.exp (-(‖x‖ : ℂ) ^ 2))) by ring,
      ← Complex.exp_add]
    congr 3; ring
  simp_rw [e] at T
  have : g₁ 0 = ψ 0 := by simp [g₁]
  rw [this] at T
  exact tendsto_nhds_unique_of_frequently_eq T tendsto_const_nhds (fr.mono fun c hc => by rw [hc, mul_zero])
end RankinSelbergTheory.SignTwist₂
end
end
