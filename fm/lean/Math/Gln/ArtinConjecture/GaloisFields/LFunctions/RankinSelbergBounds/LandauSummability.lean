import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauDerivatives
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a4b

variable {ι : Type*} {c ℓ : ι → ℝ}

set_option maxHeartbeats 800000 in
theorem landau (hc : ∀ i, 0 ≤ c i) (hl2 : ∀ i, Real.log 2 ≤ ℓ i)
    (hs : ∀ s > (1 : ℝ), Summable fun i => c i * Real.exp (-(s * ℓ i)))
    (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {z | 0 < z.re}) (hH0 : ∀ z : ℂ, 0 < z.re → H z ≠ 0)
    (hHe : ∀ z : ℂ, 1 < z.re → H z = cexp (∑' i, (c i : ℂ) * cexp (-(z * (ℓ i : ℂ))))) :
    ∀ s > (0 : ℝ), Summable fun i => c i * Real.exp (-(s * ℓ i)) := by
  intro s hs0
  by_cases h1 : 1 < s
  · exact hs s h1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : ∀ i, 0 ≤ ℓ i := fun i => hlog.le.trans (hl2 i)
  have hs54 := hs (5 / 4) (by norm_num)
  set δ : ℝ := 2 - s with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ2 : δ < 2 := by linarith
  set L : ℂ → ℂ := fun z => deriv H z / H z with hLdef
  have hF0 : ∀ z, DirichletSeriesDerivative c ℓ 0 z = ∑' i, (c i : ℂ) * cexp (-(z * (ℓ i : ℂ))) := fun z => by
    simp [DirichletSeriesDerivative, tm]
  have hL1 : ∀ z ∈ HalfPlaneThreeHalves, L z = DirichletSeriesDerivative c ℓ 1 z := by
    intro z hz
    have hz' : (3 / 2 : ℝ) < z.re := hz
    have hev : H =ᶠ[𝓝 z] fun w => cexp (DirichletSeriesDerivative c ℓ 0 w) :=
      Filter.eventuallyEq_of_mem (isOpen_halfPlaneThreeHalves.mem_nhds hz) fun w hw => by
        have hw' : (3 / 2 : ℝ) < w.re := hw
        rw [hHe w (by linarith), hF0]
    have hd0 : HasDerivAt (DirichletSeriesDerivative c ℓ 0) (DirichletSeriesDerivative c ℓ 1 z) z :=
      ((differentiableOn_dirichletSeriesDerivative hc hl hs54 0).differentiableAt (isOpen_halfPlaneThreeHalves.mem_nhds hz)).hasDerivAt.congr_deriv
        (deriv_dirichletSeriesDerivative hc hl hs54 0 z hz)
    have hd := hd0.cexp
    simp only [hLdef]
    rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  have hLn : ∀ n : ℕ, ∀ z ∈ HalfPlaneThreeHalves, iteratedDeriv n L z = DirichletSeriesDerivative c ℓ (n + 1) z := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hL1 z hz
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n L =ᶠ[𝓝 z] DirichletSeriesDerivative c ℓ (n + 1) :=
        Filter.eventuallyEq_of_mem (isOpen_halfPlaneThreeHalves.mem_nhds hz) ih
      rw [hev.deriv_eq, deriv_dirichletSeriesDerivative hc hl hs54 (n + 1) z hz]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : Metric.ball (2 : ℂ) 2 ⊆ {z | 0 < z.re} := fun z hz => by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h := Complex.abs_re_le_norm (z - 2)
    simp only [Complex.sub_re, Complex.re_ofNat] at h
    show 0 < z.re
    linarith [neg_abs_le (z.re - 2)]
  have hLd : DifferentiableOn ℂ L (Metric.ball 2 2) :=
    ((hH.deriv hopen).div hH (fun z hz => hH0 z hz)).mono hsub
  have hzb : (2 - (δ : ℂ)) ∈ Metric.ball (2 : ℂ) 2 := by
    rw [Metric.mem_ball, Complex.dist_eq, show (2 - (δ : ℂ)) - 2 = ((-δ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
    exact hδ2
  have hT := Complex.hasSum_taylorSeries_on_ball hLd hzb
  have h2U : (2 : ℂ) ∈ HalfPlaneThreeHalves := by show (3 / 2 : ℝ) < (2 : ℂ).re; norm_num
  set S : ℕ → ℝ := fun n => ∑' i, c i * ℓ i ^ (n + 1) * Real.exp (-(2 * ℓ i)) with hS
  have hFk : ∀ n : ℕ, DirichletSeriesDerivative c ℓ (n + 1) 2 = (((-1 : ℝ) ^ (n + 1) * S n : ℝ) : ℂ) := by
    intro n
    simp only [hS, DirichletSeriesDerivative]
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    simp only [tm]
    rw [neg_pow (ℓ i)]
    push_cast
    ring
  have hsign : ∀ n : ℕ, ((-1 : ℂ)) ^ n * (-1) ^ (n + 1) = -1 := fun n => by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩
  have hterm : ∀ n : ℕ, (Nat.factorial n : ℂ)⁻¹ • ((2 - (δ : ℂ)) - 2) ^ n • iteratedDeriv n L 2 =
      (((-((Nat.factorial n : ℝ)⁻¹ * δ ^ n * S n)) : ℝ) : ℂ) := by
    intro n
    rw [hLn n 2 h2U, hFk n, smul_eq_mul, smul_eq_mul, show (2 - (δ : ℂ)) - 2 = -(δ : ℂ) by ring, neg_pow]
    push_cast
    linear_combination ((Nat.factorial n : ℂ)⁻¹ * (δ : ℂ) ^ n * (S n : ℂ)) * hsign n
  rw [funext hterm] at hT
  have hb : Summable fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * δ ^ n * S n := by
    have := (Complex.hasSum_re hT).summable
    simp only [Complex.ofReal_re] at this
    exact this.neg.congr fun n => neg_neg _
  obtain ⟨G, hG⟩ : ∃ G : ℕ × ι → ℝ, G = fun q =>
      (Nat.factorial q.1 : ℝ)⁻¹ * δ ^ q.1 * (c q.2 * ℓ q.2 ^ (q.1 + 1) * Real.exp (-(2 * ℓ q.2))) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := fun q => by
    rw [hG, Pi.zero_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pow_nonneg hδ0.le _))
      (mul_nonneg (mul_nonneg (hc q.2) (pow_nonneg (hl q.2) _)) (Real.exp_pos _).le)
  have hrow : ∀ n, Summable fun i => G (n, i) := fun n => by
    rw [hG]
    show Summable fun i => (Nat.factorial n : ℝ)⁻¹ * δ ^ n * (c i * ℓ i ^ (n + 1) * Real.exp (-(2 * ℓ i)))
    refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun i => by have := hc i; have := hl i; positivity)
      (fun i => ?_) (summable_dirichletTermMajorant hc hl hs54 (n + 1)))
    unfold uu; have := hc i; have := hl i
    gcongr
    linarith
  have hGs : Summable G := by
    refine (summable_prod_of_nonneg hG0).2 ⟨hrow, ?_⟩
    refine hb.congr fun n => ?_
    rw [hG, hS]
    exact tsum_mul_left.symm
  have hGs' : Summable (G ∘ (Equiv.prodComm ι ℕ)) := (Equiv.prodComm ι ℕ).summable_iff.2 hGs
  have hcol := ((summable_prod_of_nonneg (f := G ∘ ⇑(Equiv.prodComm ι ℕ)) (fun q => hG0 _)).1 hGs').2
  have hcol' : Summable fun i => c i * ℓ i * Real.exp (-(s * ℓ i)) := by
    refine hcol.congr fun i => ?_
    have he : HasSum (fun n : ℕ => (δ * ℓ i) ^ n / (Nat.factorial n)) (Real.exp (δ * ℓ i)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (δ * ℓ i)
    have he2 := he.mul_left (c i * ℓ i * Real.exp (-(2 * ℓ i)))
    rw [tsum_congr (g := fun n : ℕ => c i * ℓ i * Real.exp (-(2 * ℓ i)) * ((δ * ℓ i) ^ n / (Nat.factorial n)))
      (fun n => by simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, hG]; ring_nf),
      he2.tsum_eq, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hδ]; ring
  refine Summable.of_nonneg_of_le (fun i => by have := hc i; positivity) (fun i => ?_) (hcol'.div_const (Real.log 2))
  rw [le_div_iff₀ hlog]
  have := hc i; have := hl2 i
  calc c i * Real.exp (-(s * ℓ i)) * Real.log 2 ≤ c i * Real.exp (-(s * ℓ i)) * ℓ i := by gcongr
    _ = _ := by ring

end ArtinGaloisProofs.a4b
