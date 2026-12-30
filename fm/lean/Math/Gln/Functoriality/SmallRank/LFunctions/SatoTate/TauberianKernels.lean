import Mathlib
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap Convolution ContDiff
noncomputable section
namespace ArtinSatoTate.TauberianKernels

def Adm (Ψ : 𝓢(ℝ, ℂ)) (K : ℝ → ℝ) : Prop :=
  HasCompactSupport (Ψ : ℝ → ℂ) ∧ (∀ u, 𝓕 (Ψ : ℝ → ℂ) u = (K u : ℂ)) ∧ (∀ u, 0 ≤ K u) ∧ Integrable K

lemma conj_fourier (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (w : ℝ) :
    (starRingEnd ℂ) (𝓕 (fun t => (f t : ℂ)) w) = 𝓕 (fun t => (f t : ℂ)) w := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
    ← integral_neg_eq_self (fun v => cexp (↑(-2 * Real.pi * v * w) * I) • ((f v : ℝ) : ℂ))]
  congr 1; ext v
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, hf, Complex.conj_ofReal]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma base : ∃ Ψ K, Adm Ψ K ∧ 0 < ∫ u, K u := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  let g : ℝ → ℂ := fun t => ((b t : ℝ) : ℂ)
  have gc : HasCompactSupport g := b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have gi : Integrable g := gs.continuous.integrable_of_hasCompactSupport gc
  have Pc : HasCompactSupport (g ⋆[ContinuousLinearMap.mul ℂ ℂ] g) :=
    gc.convolution (ContinuousLinearMap.mul ℂ ℂ) gc
  have Ps : ContDiff ℝ ∞ (g ⋆[ContinuousLinearMap.mul ℂ ℂ] g) :=
    (gc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) gs gi.locallyIntegrable :)
  have hF : ∀ u, 𝓕 (Pc.toSchwartzMap Ps : ℝ → ℂ) u = (((𝓕 g u).re ^ 2 : ℝ) : ℂ) := by
    intro u
    have h1 : 𝓕 (Pc.toSchwartzMap Ps : ℝ → ℂ) u = 𝓕 g u * 𝓕 g u :=
      Real.fourier_mul_convolution_eq gi gi u
    have h2 : (starRingEnd ℂ) (𝓕 g u) = 𝓕 g u :=
      conj_fourier (fun t => b t) (fun x => b.neg x) u
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h2
    rw [h1, hr]; simp [pow_two]
  have hK : (fun u => (𝓕 g u).re ^ 2) = fun u => (𝓕 (Pc.toSchwartzMap Ps) u).re := by
    funext u
    rw [SchwartzMap.fourier_coe, hF, Complex.ofReal_re]
  have Ki : Integrable (fun u => (𝓕 g u).re ^ 2) := by
    rw [hK]; exact (𝓕 (Pc.toSchwartzMap Ps)).integrable.re
  have Kc : Continuous (fun u => (𝓕 g u).re ^ 2) := by
    rw [hK]; exact Complex.continuous_re.comp (𝓕 (Pc.toSchwartzMap Ps)).continuous
  refine ⟨Pc.toSchwartzMap Ps, fun u => (𝓕 g u).re ^ 2, ⟨Pc, hF, fun u => by positivity, Ki⟩, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity) Ki]
  refine Kc.isOpen_support.measure_pos _ ⟨0, ?_⟩
  have h0 : 𝓕 g 0 = ((∫ t, b t : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
    simp [g]
  have hb : 0 < ∫ t, b t := b.integral_pos
  simp only [Function.mem_support, h0, Complex.ofReal_re]
  positivity

lemma dil {Ψ : 𝓢(ℝ, ℂ)} {K : ℝ → ℝ} (h : Adm Ψ K) {c l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) :
    ∃ Ψ', Adm Ψ' (fun u => c * l * K (l * u)) := by
  obtain ⟨hs, hF, hn, hi⟩ := h
  have ll : l⁻¹ ≠ 0 := inv_ne_zero hl.ne'
  let f : ℝ → ℂ := fun t => (c : ℂ) * Ψ (l⁻¹ * t)
  have hc1 : HasCompactSupport (fun t => Ψ (l⁻¹ * t)) :=
    hs.comp_isClosedEmbedding (Homeomorph.mulLeft₀ l⁻¹ ll).isClosedEmbedding
  have fc : HasCompactSupport f := hc1.mul_left
  have fs : ContDiff ℝ ∞ f := by
    have : ContDiff ℝ ∞ (Ψ : ℝ → ℂ) := Ψ.smooth'
    exact contDiff_const.mul (this.comp (contDiff_const.mul contDiff_id))
  refine ⟨fc.toSchwartzMap fs, fc, ?_, fun u => by have := hn (l * u); positivity, ?_⟩
  · intro u
    change 𝓕 f u = _
    have e := Measure.integral_comp_mul_left
      (fun v : ℝ => cexp (↑(-2 * Real.pi * v * (l * u)) * I) • Ψ v) l⁻¹
    have hF' := hF (l * u)
    rw [Real.fourier_real_eq_integral_exp_smul] at hF' ⊢
    have e2 : ∫ v, cexp (↑(-2 * Real.pi * v * u) * I) • f v = (c : ℂ) * ∫ v : ℝ,
        (fun v : ℝ => cexp (↑(-2 * Real.pi * v * (l * u)) * I) • Ψ v) (l⁻¹ * v) := by
      rw [← integral_const_mul]
      congr 1; ext v
      have : -2 * Real.pi * (l⁻¹ * v) * (l * u) = -2 * Real.pi * v * u := by
        field_simp
      simp only [smul_eq_mul, f, this]; ring
    rw [e2, e, hF', abs_of_pos (inv_pos.2 (inv_pos.2 hl)), inv_inv]
    simp only [Complex.real_smul]; push_cast; ring
  · exact ((hi.comp_mul_left' hl.ne').const_mul (c * l))

lemma kernel {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Ψ K, Adm Ψ K ∧ ∫ u, K u = 1 ∧ 1 - ε ≤ ∫ u in Icc (-δ) δ, K u := by
  obtain ⟨Ψ, K, hA, hI⟩ := base
  have ht := intervalIntegral_tendsto_integral hA.2.2.2 tendsto_neg_atTop_atBot tendsto_id
  have hlt : (∫ u, K u) * (1 - ε) < ∫ u, K u := by nlinarith
  obtain ⟨R, hR, hR0⟩ := ((ht.eventually (lt_mem_nhds hlt)).and (eventually_gt_atTop 0)).exists
  have hl : 0 < R / δ := div_pos hR0 hδ
  obtain ⟨Ψ', hA'⟩ := dil hA (c := (∫ u, K u)⁻¹) (l := R / δ) (by positivity) hl
  refine ⟨Ψ', _, hA', ?_, ?_⟩
  · rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hl), smul_eq_mul]
    field_simp
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_mul_left _ hl.ne', smul_eq_mul]
    have e1 : R / δ * -δ = -R := by field_simp
    have e2 : R / δ * δ = R := by field_simp
    rw [e1, e2]
    simp only [id] at hR
    have : (∫ u, K u)⁻¹ * (R / δ) * ((R / δ)⁻¹ * ∫ x in (-R)..R, K x)
        = (∫ x in (-R)..R, K x) / ∫ u, K u := by field_simp
    rw [this, le_div_iff₀ hI]
    linarith
end TauberianKernels
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap
noncomputable section
namespace ArtinSatoTate.TauberianKernels

lemma bounds {k h : ℝ → ℝ} {B : Set ℝ} {A ε C : ℝ} (hε : 0 < ε) (hk : Integrable k) (k0 : ∀ u, 0 ≤ k u)
    (k1 : ∫ u, k u = 1) (hB : MeasurableSet B) (hB0 : B ⊆ Ioi 0) (hkB : 1 - ε ≤ ∫ u in B, k u)
    (hm : Measurable h) (h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ h u) (hC : ∀ u ∈ Ioi (0 : ℝ), h u ≤ C) :
    (∀ c, 0 ≤ c → (∀ u ∈ B, c ≤ h u) →
      c * (1 - ε) ≤ (∫ u in Ioi (0 : ℝ), (h u - A) * k u) + A + |A| * ε) ∧
    (∀ c, 0 ≤ c → (∀ u ∈ B, h u ≤ c) →
      (∫ u in Ioi (0 : ℝ), (h u - A) * k u) + A - |A| * ε ≤ c + C * ε) := by
  have C0 : 0 ≤ C := (h0 1 (by simp)).trans (hC 1 (by simp))
  have hkO : IntegrableOn k (Ioi 0) := hk.integrableOn
  have hi : IntegrableOn (fun u => h u * k u) (Ioi 0) := by
    refine Integrable.mono' (hk.const_mul C).integrableOn
      (hm.aestronglyMeasurable.mul hk.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Real.norm_of_nonneg (h0 u hu), Real.norm_of_nonneg (k0 u)]
    exact mul_le_mul_of_nonneg_right (hC u hu) (k0 u)
  have hsplit : ∫ u in Ioi (0 : ℝ), (h u - A) * k u
      = (∫ u in Ioi (0 : ℝ), h u * k u) - A * ∫ u in Ioi (0 : ℝ), k u := by
    rw [← integral_const_mul, ← integral_sub hi (hkO.const_mul A)]
    congr 1; ext u; ring
  have m1 : (∫ u in B, k u) ≤ ∫ u in Ioi (0 : ℝ), k u :=
    setIntegral_mono_set hkO (Eventually.of_forall k0) ((LE.le.eventuallyLE hB0))
  have m2 : (∫ u in Ioi (0 : ℝ), k u) ≤ 1 := k1 ▸ setIntegral_le_integral hk (Eventually.of_forall k0)
  have hA1 : A * (∫ u in Ioi (0 : ℝ), k u) ≤ A + |A| * ε := by
    rcases abs_cases A with ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e] <;> nlinarith
  have hA2 : A - |A| * ε ≤ A * (∫ u in Ioi (0 : ℝ), k u) := by
    rcases abs_cases A with ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e] <;> nlinarith
  rw [hsplit]
  have hiB : IntegrableOn (fun u => h u * k u) B := hi.mono_set hB0
  have hkB' : IntegrableOn k B := hk.integrableOn
  constructor
  · intro c c0 hc
    have a1 : c * (∫ u in B, k u) ≤ ∫ u in B, h u * k u := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hkB'.const_mul c) hiB hB
        fun u hu => mul_le_mul_of_nonneg_right (hc u hu) (k0 u)
    have a2 : (∫ u in B, h u * k u) ≤ ∫ u in Ioi (0 : ℝ), h u * k u := by
      refine setIntegral_mono_set hi ?_ ((LE.le.eventuallyLE hB0))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (h0 u hu) (k0 u)
    have a3 : c * (1 - ε) ≤ c * (∫ u in B, k u) := mul_le_mul_of_nonneg_left hkB c0
    linarith
  · intro c c0 hc
    have b1 : (∫ u in B, h u * k u) ≤ c * ∫ u in B, k u := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hiB (hkB'.const_mul c) hB
        fun u hu => mul_le_mul_of_nonneg_right (hc u hu) (k0 u)
    have d1 := setIntegral_sdiff hB hi hB0
    have d2 := setIntegral_sdiff hB hkO hB0
    have b2 : (∫ u in Ioi (0 : ℝ) \ B, h u * k u) ≤ C * ∫ u in Ioi (0 : ℝ) \ B, k u := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hi.mono_set sdiff_subset) ((hkO.mono_set sdiff_subset).const_mul C)
        (measurableSet_Ioi.diff hB) fun u hu => mul_le_mul_of_nonneg_right (hC u hu.1) (k0 u)
    have b3 : c * (∫ u in B, k u) ≤ c := by
      have : (∫ u in B, k u) ≤ 1 := m1.trans m2
      nlinarith
    have b4 : C * (∫ u in Ioi (0 : ℝ) \ B, k u) ≤ C * ε :=
      mul_le_mul_of_nonneg_left (by rw [d2]; linarith) C0
    linarith

lemma fin {h A C τ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2) (h0 : 0 ≤ h) (hC : h ≤ C) (r1 : 1 - 2 * τ ≤ r)
    (r2 : r ≤ 1) (U : r * h * (1 - τ) ≤ τ + A + |A| * τ)
    (L : r * (A - (1 + |A| + C) * τ) ≤ h) : |h - A| ≤ τ * (4 * C + 4 * |A| + 2) := by
  have C0 : 0 ≤ C := h0.trans hC
  have a0 := abs_nonneg A
  have a1 := le_abs_self A
  have a2 := neg_abs_le A
  rw [abs_le]
  constructor
  · have e1 : A * (1 - r) ≤ |A| * (2 * τ) :=
      mul_le_mul a1 (by linarith) (by linarith) a0
    have e2 : r * ((1 + |A| + C) * τ) ≤ (1 + |A| + C) * τ := by
      have : 0 ≤ (1 + |A| + C) * τ := by positivity
      nlinarith
    nlinarith
  · have e1 : 1 - r * (1 - τ) ≤ 3 * τ := by nlinarith
    have e2 : h * (1 - r * (1 - τ)) ≤ C * (3 * τ) :=
      mul_le_mul hC e1 (by nlinarith) C0
    nlinarith

lemma step {h : ℝ → ℝ} {A C τ : ℝ} (hτ : 0 < τ) (hm : Measurable h)
    (h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ h u) (hC : ∀ u ∈ Ioi (0 : ℝ), h u ≤ C)
    (up : ∀ x u, x ≤ u → u ≤ x + 2 * τ → Real.exp (-(2 * τ)) * h x ≤ h u)
    (dn : ∀ x u, x - 2 * τ ≤ u → u ≤ x → h u ≤ Real.exp (2 * τ) * h x)
    (T : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ → Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ),
      ((h u - A : ℝ) : ℂ) * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, Real.exp (-(2 * τ)) * h x * (1 - τ) ≤ τ + A + |A| * τ ∧
      Real.exp (-(2 * τ)) * (A - (1 + |A| + C) * τ) ≤ h x := by
  obtain ⟨Ψ, K, ⟨hs, hF, hn, hi⟩, k1, kB⟩ := kernel hτ hτ
  have ht : Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ), (h u - A) * K (u - y)) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto _).comp (T Ψ hs)
    simp only [Complex.zero_re] at this
    refine this.congr fun y => ?_
    simp only [Function.comp, hF, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    ((ht.eventually (Metric.ball_mem_nhds 0 hτ)).and (eventually_gt_atTop τ))
  have hkB : ∀ y, 1 - τ ≤ ∫ u in Icc (y - τ) (y + τ), K (u - y) := by
    intro y
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun u => K u)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at kB
    have e1 : y - τ - y = -τ := by ring
    have e2 : y + τ - y = τ := by ring
    rwa [e1, e2]
  have key := fun y (hy : τ < y) => bounds (k := fun u => K (u - y)) (h := h)
    (B := Icc (y - τ) (y + τ)) (A := A) hτ (hi.comp_sub_right y) (fun u => hn _)
    (by rw [integral_sub_right_eq_self (fun u => K u)]; exact k1) measurableSet_Icc
    (fun u hu => lt_of_lt_of_le (by linarith) hu.1) (hkB y) hm h0 hC
  filter_upwards [eventually_ge_atTop (Y + τ)] with x hx
  obtain ⟨t1, y1⟩ := hY (x + τ) (by linarith)
  obtain ⟨t2, y2⟩ := hY (x - τ) (by linarith)
  simp only [Real.dist_eq, sub_zero, abs_lt] at t1 t2
  have hx0 : 0 ≤ h x := h0 x (by simp only [mem_Ioi]; linarith)
  have r0 := Real.exp_pos (-(2 * τ))
  have s0 := Real.exp_pos (2 * τ)
  constructor
  · have := (key (x + τ) y1).1 (Real.exp (-(2 * τ)) * h x) (by positivity)
      (fun u hu => up x u (by linarith [hu.1]) (by linarith [hu.2]))
    linarith [t1.2]
  · have := (key (x - τ) y2).2 (Real.exp (2 * τ) * h x) (by positivity)
      (fun u hu => dn x u (by linarith [hu.1]) (by linarith [hu.2]))
    have e : Real.exp (-(2 * τ)) * (Real.exp (2 * τ) * h x) = h x := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith [t2.1]) r0.le

theorem tendsto_mul_exp_neg_of_fourier_kernel (S : ℝ → ℝ) (A C : ℝ) (hS : Monotone S) (hS0 : ∀ x, 0 ≤ S x)
    (hSC : ∀ x, 1 ≤ x → S x ≤ C * x)
    (T : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ → Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ),
      ((S (Real.exp u) * Real.exp (-u) - A : ℝ) : ℂ) * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)) :
    Tendsto (fun u => S (Real.exp u) * Real.exp (-u)) atTop (𝓝 A) := by
  have hm : Measurable (fun u => S (Real.exp u) * Real.exp (-u)) :=
    (hS.measurable.comp Real.measurable_exp).mul (Real.measurable_exp.comp measurable_neg)
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ S (Real.exp u) * Real.exp (-u) :=
    fun u _ => mul_nonneg (hS0 _) (Real.exp_pos _).le
  have hC : ∀ u ∈ Ioi (0 : ℝ), S (Real.exp u) * Real.exp (-u) ≤ C := by
    intro u hu
    have h1 := hSC _ (Real.one_le_exp (le_of_lt hu))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have C0 : 0 ≤ C := (h0 1 (by simp)).trans (hC 1 (by simp))
  have W0 : 0 < 4 * C + 4 * |A| + 2 := by positivity
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hτ : 0 < min (1 / 2 : ℝ) (η / (2 * (4 * C + 4 * |A| + 2))) := lt_min (by norm_num) (by positivity)
  generalize hτd : min (1 / 2 : ℝ) (η / (2 * (4 * C + 4 * |A| + 2))) = τ at hτ
  have τ1 : τ ≤ 1 / 2 := hτd ▸ min_le_left _ _
  have τ2 : τ ≤ η / (2 * (4 * C + 4 * |A| + 2)) := hτd ▸ min_le_right _ _
  have up : ∀ x u, x ≤ u → u ≤ x + 2 * τ → Real.exp (-(2 * τ)) * (S (Real.exp x) * Real.exp (-x))
      ≤ S (Real.exp u) * Real.exp (-u) := by
    intro x u h1 h2
    calc _ = S (Real.exp x) * Real.exp (-(2 * τ) + -x) := by rw [Real.exp_add]; ring
      _ ≤ S (Real.exp x) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (hS0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hS (Real.exp_le_exp.2 h1)) (Real.exp_pos _).le
  have dn : ∀ x u, x - 2 * τ ≤ u → u ≤ x → S (Real.exp u) * Real.exp (-u)
      ≤ Real.exp (2 * τ) * (S (Real.exp x) * Real.exp (-x)) := by
    intro x u h1 h2
    calc _ ≤ S (Real.exp x) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (hS (Real.exp_le_exp.2 h2)) (Real.exp_pos _).le
      _ ≤ S (Real.exp x) * Real.exp (2 * τ + -x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (hS0 _)
      _ = _ := by rw [Real.exp_add]; ring
  filter_upwards [step (C := C) hτ hm h0 hC up dn T, eventually_gt_atTop 0] with x hU hx
  have := fin hτ τ1 (h0 x hx) (hC x hx) (by linarith [Real.add_one_le_exp (-(2 * τ))])
    (Real.exp_le_one_iff.2 (by linarith)) hU.1 hU.2
  rw [Real.dist_eq]
  have e : τ * (4 * C + 4 * |A| + 2) ≤ η / 2 := by
    rw [le_div_iff₀ (by positivity)] at τ2
    linarith
  linarith
end TauberianKernels
end ArtinSatoTate
end
end
