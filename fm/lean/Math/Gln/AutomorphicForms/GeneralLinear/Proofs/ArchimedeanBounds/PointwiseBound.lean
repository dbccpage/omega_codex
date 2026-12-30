import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.WeightedNormBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
theorem fatou {X : Type} [MeasurableSpace X] (μ : Measure X) (G : ℕ → X → ℝ≥0∞) (G₀ : X → ℝ≥0∞) (b : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (h : ∀ x, Tendsto (fun i => G i x) atTop (𝓝 (G₀ x))) (hb : ∀ i, ∫⁻ x, G i x ∂μ ≤ b i) (hB : Tendsto b atTop (𝓝 B)) : ∫⁻ x, G₀ x ∂μ ≤ B := by
  have : G₀ = fun x => liminf (fun i => G i x) atTop := funext fun x => (h x).liminf_eq.symm
  rw [this, ← hB.liminf_eq]
  exact (lintegral_liminf_le hG).trans (liminf_le_liminf (Eventually.of_forall hb))

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem measurable_weighted_enorm_sq {ω : ℝ → ℝ} (hω : Continuous ω) {f : GL (Fin m) 𝕜 → ℂ} (hf : Continuous f) : Measurable fun g => (‖f g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2 :=
  (hf.enorm.measurable.mul (ENNReal.continuous_ofReal.comp (hω.comp continuous_logDet₂)).measurable).pow_const 2

theorem lowT (lam : Measure (GL (Fin m) 𝕜)) (hl : Low lam) (a' a : ℝ) (u : List ℂ) (h1 : -1 / 2 < a') (h2 : a' ≤ a) (h3 : a < 0) (hu : ∀ z ∈ u, HasHalfIntegerRealPart z) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f, SmoothAt (MonoidHom.id _) f → Continuous f → TyN ek f → nw lam (fun x => Real.exp (a * x)) f ≠ ⊤ →
    nw lam (fun x => Real.exp (a' * x)) f ≤ C * nw lam (fun x => Real.exp (a' * x)) (caps u f) := by
  obtain ⟨C, hC, h⟩ := hl a' a u h1 h2 h3 hu
  refine ⟨C, hC.ne, fun f hs hf ht hn => ?_⟩
  set ω : ℕ → ℝ → ℝ := fun T x => min (Real.exp (a' * x)) ((T + 1) * Real.exp (a * x))
  have hc : ∀ T, Continuous (ω T) := fun T => by fun_prop
  refine fatou lam (fun T g => (‖f g‖ₑ * ENNReal.ofReal (ω T (ld g))) ^ 2) _ _ _ (fun T => measurable_weighted_enorm_sq (hc T) hf) (fun g => ?_) (fun T => ?_) tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈Real.exp (a' * ld g) / Real.exp (a * ld g)⌉₊] with T hT
    have := (Nat.le_ceil _).trans (Nat.cast_le.2 hT)
    rw [div_le_iff₀ (Real.exp_pos _)] at this
    simp only [ω]; rw [min_eq_left (by nlinarith [Real.exp_pos (a * ld g)])]
  · refine (h (ω T) f ⟨hc T, fun x => lt_min (by positivity) (by positivity), fun x y => ?_⟩ hs ht ?_).trans ?_
    · simp only [ω, mul_add, Real.exp_add]
      rw [min_mul_of_nonneg _ _ (le_max_of_le_left (Real.exp_pos _).le)]
      refine min_le_min (by gcongr; exact le_max_right _ _) ?_
      rw [← mul_assoc]; gcongr; exact le_max_left _ _
    · refine lt_of_le_of_lt (b := ENNReal.ofReal (T + 1) ^ 2 * nw lam (fun x => Real.exp (a * x)) f) ?_ (ENNReal.mul_lt_top (by simp) hn.lt_top)
      rw [nw, nw, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun g => ?_
      rw [← mul_pow, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      gcongr; exact min_le_right _ _
    · unfold nw; gcongr; exact min_le_left _ _

theorem up_cont : Continuous (up m.le_succ : GL (Fin m) 𝕜 → GL (Fin (m + 1)) 𝕜) :=
  Continuous.units_map _ (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))

theorem extract (hm : ReductionTheory.St_mat) (ν : Measure (GL (Fin (m + 1)) 𝕜)) [ν.IsHaarMeasure] (lam : Measure (GL (Fin m) 𝕜)) (hq : UnipotentQuotientMeasureProperties lam) (σ : ℝ) (α) (hα : IsContinuousCompactSupport₅ α) (Ω₀ : Set (GL (Fin (m + 1)) 𝕜)) (h₀ : IsCompact Ω₀) :
    ∃ Ω : Set (GL (Fin (m + 1)) 𝕜), IsCompact Ω ∧ ∀ C₁ : ℝ≥0∞, C₁ ≠ ⊤ → ∃ C : ℝ, ∀ F : GL (Fin (m + 1)) 𝕜 → ℂ, Continuous F →
    (∀ x ∈ Ω, TyN ek (fun h => F (up m.le_succ h * x)) ∧ nw lam (fun x => Real.exp ((σ - 1 / 2) * x)) (fun h => F (up m.le_succ h * x)) ≤ C₁) →
    ∀ (t : Fin m → 𝕜ˣ), ∀ o ∈ Ω₀, ‖cj ν (MonoidHom.id _) α F (up m.le_succ (dg t) * o)‖ ≤ C * bd (dd 𝕜) σ t := by
  have := lcG (𝕜 := 𝕜) (n := m); have := scG (𝕜 := 𝕜) (n := m); have := lcG (𝕜 := 𝕜) (n := m + 1); have := scG (𝕜 := 𝕜) (n := m + 1)
  have := hq.sf
  obtain ⟨H, hH, hL⟩ : ∃ H : Set (GL (Fin m) 𝕜), IsCompact H ∧ lam H ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hq.ne
    rw [← Measure.measure_univ_eq_zero, ← iUnion_compactCovering, measure_iUnion_null_iff]
    exact fun i => hh _ (isCompact_compactCovering _ i)
  have hL' : lam H ≠ ⊤ := ((measure_mono (t := UnipotentSaturation₂ H) fun g hg => ⟨1, ((hm 𝕜 m).z0 _).1.2 ((hm 𝕜 m).qs 0).1, by simpa⟩).trans_lt (hq.fin H hH)).ne
  obtain ⟨c, hc⟩ := hH.bddBelow_image (f := fun g => (σ - 1 / 2) * ld g) (continuous_const.mul continuous_logDet₂).continuousOn
  obtain ⟨A, hA, hj⟩ := enorm_convolution_le_lintegral ν α hα
  set Ω := (fun p : (GL (Fin m) 𝕜 × GL (Fin (m + 1)) 𝕜) × GL (Fin (m + 1)) 𝕜 => (up m.le_succ p.1.1)⁻¹ * p.1.2 * p.2) '' ((H ×ˢ Ω₀) ×ˢ tsupport α)
  have hΩ : IsCompact Ω := ((hH.prod h₀).prod hα.2).image (((up_cont.comp (by fun_prop)).inv.mul (by fun_prop)).mul continuous_snd)
  refine ⟨Ω, hΩ, fun C₁ hC₁ => ?_⟩
  set r := A ^ 2 * ν Ω * (ν Ω * C₁) / (lam H * ENNReal.ofReal (Real.exp c) ^ 2)
  have hν := hΩ.measure_ne_top (μ := ν)
  have hp : lam H * ENNReal.ofReal (Real.exp c) ^ 2 ≠ 0 := mul_ne_zero hL (pow_ne_zero _ (by simpa using Real.exp_pos c))
  have hr : r ≠ ⊤ := ENNReal.div_ne_top (by finiteness) hp
  refine ⟨1 + r.toReal, fun F hF h t o ho => ?_⟩
  set G : GL (Fin m) 𝕜 → GL (Fin (m + 1)) 𝕜 → ℝ≥0∞ := fun g z => (‖F (up m.le_succ g * z)‖ₑ * ENNReal.ofReal (Real.exp ((σ - 1 / 2) * ld g))) ^ 2
  have hG : Measurable (Function.uncurry G) := ((hF.comp ((up_cont.comp continuous_fst).mul continuous_snd)).enorm.measurable.mul
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_logDet₂.comp continuous_fst)))).measurable).pow_const 2
  set x := ‖cj ν (MonoidHom.id _) α F (up m.le_succ (dg t) * o)‖
  set E := Real.exp ((σ - 1 / 2) * ld (dg t))
  have k1 : ∀ g ∈ H, (ENNReal.ofReal x * ENNReal.ofReal E) ^ 2 * ENNReal.ofReal (Real.exp c) ^ 2 ≤ A ^ 2 * ν Ω * ∫⁻ z in Ω, G (dg t * g) z ∂ν := fun g hg => by
    have a1 := hj F (up m.le_succ (dg t * g)) ((up m.le_succ g)⁻¹ * o) Ω hΩ.measurableSet fun z hz => ⟨((g, o), z), ⟨⟨hg, ho⟩, hz⟩, rfl⟩
    have a2 := sq_le (ν.restrict Ω) (fun _ => 1) (fun z => ‖F (up m.le_succ (dg t * g) * z)‖ₑ) measurable_const (hF.comp (continuous_const.mul continuous_id)).enorm.measurable
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at a2
    rw [show up m.le_succ (dg t * g) * ((up m.le_succ g)⁻¹ * o) = up m.le_succ (dg t) * o by simp [mul_assoc], ← ofReal_norm] at a1
    simp only [G, mul_pow]
    rw [lintegral_mul_const' _ _ (by simp), logDet_mul₃, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, mul_assoc, ← mul_assoc (_ * _)]
    gcongr
    · rw [mul_assoc]; exact (pow_le_pow_left' a1 2).trans (by rw [mul_pow]; gcongr)
    · exact hc ⟨g, hg, rfl⟩
  have k2 : (ENNReal.ofReal x * ENNReal.ofReal E) ^ 2 * (lam H * ENNReal.ofReal (Real.exp c) ^ 2) ≤ A ^ 2 * ν Ω * (ν Ω * C₁) * ENNReal.ofReal (dh t ^ (2 * dd 𝕜)) := by
    calc _ = ∫⁻ g in H, (ENNReal.ofReal x * ENNReal.ofReal E) ^ 2 * ENNReal.ofReal (Real.exp c) ^ 2 ∂lam := by simp; ring
      _ ≤ ∫⁻ g in H, A ^ 2 * ν Ω * ∫⁻ z in Ω, G (dg t * g) z ∂ν ∂lam := setLIntegral_mono' hH.measurableSet k1
      _ ≤ ∫⁻ g, A ^ 2 * ν Ω * ∫⁻ z in Ω, G (dg t * g) z ∂ν ∂lam := setLIntegral_le_lintegral _ _
      _ = A ^ 2 * ν Ω * ∫⁻ z in Ω, ∫⁻ g, G (dg t * g) z ∂lam ∂ν := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap]
        exact (hG.comp (f := fun p : GL (Fin m) 𝕜 × GL (Fin (m + 1)) 𝕜 => (dg t * p.1, p.2)) (by fun_prop)).aemeasurable
      _ ≤ A ^ 2 * ν Ω * ∫⁻ z in Ω, ENNReal.ofReal (dh t ^ (2 * dd 𝕜)) * C₁ ∂ν := by
        refine mul_le_mul_right (setLIntegral_mono' hΩ.measurableSet fun z hz => ?_) _
        rw [hq.tor (fun g => G g z) hG.of_uncurry_right fun y g hy => by
          have := enorm_uni_mul_of_tyN (h z hz).1 y g hy
          simp only [G, this, logDet_mul₃, ld_eq_zero_of_uni hm y hy, zero_add]]
        exact mul_le_mul_right (h z hz).2 _
      _ = _ := by simp; ring
  have k3 : (ENNReal.ofReal x * ENNReal.ofReal E) ^ 2 ≤ r * ENNReal.ofReal (dh t ^ (2 * dd 𝕜)) := by
    rw [← ENNReal.le_div_iff_mul_le (.inl hp) (.inl (by finiteness))] at k2
    refine k2.trans (le_of_eq ?_); simp only [r, div_eq_mul_inv]; ring
  have hd : 0 < dh t := by rw [sqrtModulus_eq_exp_sum_log]; positivity
  have hx : 0 ≤ x := norm_nonneg _
  have hE : 0 < E := Real.exp_pos _
  rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), pow_mul'] at k3
  have k4 : x * E ≤ (1 + r.toReal) * dh t ^ dd 𝕜 := by
    refine pow_le_pow_left₀ ?_ ?_ 1 |>.trans' (le_of_eq (pow_one _).symm) |>.trans (le_of_eq (pow_one _))
    · positivity
    · refine abs_le_of_sq_le_sq' (k3.trans ?_) (by positivity) |>.2
      rw [mul_pow]; gcongr; nlinarith [ENNReal.toReal_nonneg (a := r)]
  rw [← le_div_iff₀ hE, mul_div_assoc] at k4
  refine k4.trans (le_of_eq ?_)
  rw [bd_eq, sqrtModulus_eq_exp_sum_log, ← Real.exp_nat_mul, ← Real.exp_sub, ld_dg_eq_mul_sum_log_norm]
  congr 2
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext i; ring

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
