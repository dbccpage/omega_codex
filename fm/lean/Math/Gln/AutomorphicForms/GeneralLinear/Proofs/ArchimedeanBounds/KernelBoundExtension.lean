import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.PointwiseBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_low
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

def DetWeightedKernelNorm (ν : Measure (GL (Fin m) 𝕜)) (β : GL (Fin m) 𝕜 → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖β x‖ₑ * ENNReal.ofReal (Real.exp (|ld x| / 2)) ∂ν

theorem KK_ne_top (ν : Measure (GL (Fin m) 𝕜)) [IsFiniteMeasureOnCompacts ν] (β) (h : IsContinuousCompactSupport₅ β) : DetWeightedKernelNorm ν β ≠ ⊤ := by
  have c : Continuous fun x => ‖β x‖ * Real.exp (|ld x| / 2) := h.1.norm.mul (Real.continuous_exp.comp (continuous_logDet₂.abs.div_const _))
  have := (c.integrable_of_hasCompactSupport (μ := ν) h.2.norm.mul_right).2
  refine ne_top_of_le_ne_top this.ne (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [enorm_mul, enorm_norm, Real.enorm_eq_ofReal (Real.exp_pos _).le]

theorem nw_cj_le_KK_sq_mul (hm : ReductionTheory.St_mat) (ν lam : Measure (GL (Fin m) 𝕜)) [ν.IsHaarMeasure] (hq : UnipotentQuotientMeasureProperties lam) {a' a : ℝ} {ω} (h1 : -1 / 2 < a') (h2 : a' ≤ a) (h3 : a < 0) (hω : IsModerateWeight a' a ω)
    (β) (hβ : IsContinuousCompactSupport₅ β) (f) (hf : Continuous f) (hN : IsLeftUnipotentInvariant fun g => ‖f g‖ₑ) : nw lam ω (cj ν (MonoidHom.id _) β f) ≤ DetWeightedKernelNorm ν β ^ 2 * nw lam ω f := by
  have := lcG (𝕜 := 𝕜) (n := m); have := scG (𝕜 := 𝕜) (n := m)
  have := hq.sf
  refine le_trans (lintegral_mono fun g => ?_) (young ν lam (fun x => ‖β x‖ₑ * ENNReal.ofReal (Real.exp (|ld x| / 2))) (fun g x => ‖f (g * x)‖ₑ * ENNReal.ofReal (ω (ld (g * x)))) _
    (hβ.1.enorm.measurable.mul (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_logDet₂.abs.div_const _))).measurable)
    ((hf.comp continuous_mul).enorm.measurable.mul (ENNReal.continuous_ofReal.comp (hω.1.comp (continuous_logDet₂.comp continuous_mul))).measurable)
    (fun x => le_of_eq (hq.rt _ (measurable_weighted_enorm_sq hω.1 hf) (fun y g hy => by
      have := hN y g hy
      simp only at this
      simp only [this, logDet_mul₃, ld_eq_zero_of_uni hm y hy, zero_add]) x)) (fun x => by finiteness) (KK_ne_top ν β hβ))
  refine pow_le_pow_left' ((mul_le_mul_left (enorm_integral_le_lintegral_enorm _) _).trans ?_) 2
  rw [← lintegral_mul_const' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have : ω (ld g) ≤ Real.exp (|ld x| / 2) * ω (ld (g * x)) := by
    have := hω.2.2 (ld (g * x)) (-ld x)
    rw [show ld (g * x) + -ld x = ld g by rw [logDet_mul₃]; ring, mul_comm] at this
    refine this.trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (hω.2.1 _).le) <;> rw [Real.exp_le_exp] <;>
      rcases abs_cases (ld x) with h | h <;> nlinarith
  simp only [enorm_mul, MonoidHom.id_apply]
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

theorem nw_sub_le (lam : Measure (GL (Fin m) 𝕜)) {ω} (hω : Continuous ω) (f₁ f₂ : GL (Fin m) 𝕜 → ℂ) (h : Continuous f₁) :
    nw lam ω (fun g => f₁ g - f₂ g) ≤ 4 * nw lam ω f₁ + 4 * nw lam ω f₂ := by
  unfold nw
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left ((measurable_weighted_enorm_sq hω h).const_mul _)]
  refine lintegral_mono fun g => ?_
  refine (pow_le_pow_left' (mul_le_mul_left enorm_sub_le _) 2).trans ?_
  rw [add_mul]
  generalize ‖f₁ g‖ₑ * _ = x
  generalize ‖f₂ g‖ₑ * _ = y
  rcases le_total x y with h | h
  · calc (x + y) ^ 2 ≤ (y + y) ^ 2 := by gcongr
      _ = 4 * y ^ 2 := by ring
      _ ≤ _ := le_add_self
  · calc (x + y) ^ 2 ≤ (x + x) ^ 2 := by gcongr
      _ = 4 * x ^ 2 := by ring
      _ ≤ _ := le_self_add

theorem integrable_mul_leftTranslate (ν : Measure (GL (Fin m) 𝕜)) [IsFiniteMeasureOnCompacts ν] {β} (hβ : IsContinuousCompactSupport₅ β) {f : GL (Fin m) 𝕜 → ℂ} (hf : Continuous f) (g) : Integrable (fun x => β x * f (g * x)) ν :=
  (hβ.1.mul (hf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hβ.2.mul_right

theorem kernel_bound_extends_four_mul (hm : ReductionTheory.St_mat) (cof : PoincareParseval.St_cof) (der : ArchimedeanBounds.St_der) (cps : ArchimedeanBounds.CapelliOperatorSmoothEquivariant) (ν lam : Measure (GL (Fin m) 𝕜)) (hν : IsBiInvariantHaarMeasure ν) (hq : UnipotentQuotientMeasureProperties lam) {a' a : ℝ} {ω} (h1 : -1 / 2 < a') (h2 : a' ≤ a) (h3 : a < 0) (hω : IsModerateWeight a' a ω)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (α α') (hα : IsTestFunction₂ α) (hα' : IsTestFunction₂ α')
    (h : ∀ f, Continuous f → TyN ek f → HasCompactSupportModUnipotent f → nw lam ω (cj ν (MonoidHom.id _) α f) ≤ C * nw lam ω (cj ν (MonoidHom.id _) α' f))
    (f) (hf : Continuous f) (ht : TyN ek f) (hn : nw lam ω f ≠ ⊤) : nw lam ω (cj ν (MonoidHom.id _) α f) ≤ C * (4 * nw lam ω (cj ν (MonoidHom.id _) α' f)) := by
  have := hν.1
  obtain ⟨-, -, -, χ, hχ, hχ'⟩ := cof 𝕜 m
  have cc : ∀ β, IsTestFunction₂ β → ∀ w, Continuous w → Continuous (cj ν (MonoidHom.id _) β w) := fun β hβ w hw => (cps 𝕜 _ [] _ ((der 𝕜 _ ν β hν hβ).1 _ hw)).1
  have c1 : ∀ i, Continuous fun g => (χ i g : ℂ) * f g := fun i => (continuous_ofReal.comp (hχ i).1).mul hf
  have c2 : ∀ i, Continuous fun g => f g - (χ i g : ℂ) * f g := fun i => hf.sub (c1 i)
  have t1 : ∀ i, TyN ek fun g => (χ i g : ℂ) * f g := fun i y g hy => by simp only [(hχ i).2.1 y g hy, ht y g hy]; ring
  have t2 : ∀ i, TyN ek fun g => f g - (χ i g : ℂ) * f g := fun i y g hy => by simp only [(hχ i).2.1 y g hy, ht y g hy]; ring
  have lim : Tendsto (fun i => nw lam ω fun g => f g - (χ i g : ℂ) * f g) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := lam) (F := fun i g => (‖f g - (χ i g : ℂ) * f g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2) (f := fun _ => 0) _
      (fun i => measurable_weighted_enorm_sq hω.1 (c2 i)) (fun i => Eventually.of_forall fun g => ?_) hn (Eventually.of_forall fun g => ?_)
    · simpa [nw] using this
    · have : ‖f g - (χ i g : ℂ) * f g‖ₑ ≤ ‖f g‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← one_sub_mul, norm_mul]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) ?_)
        have := (hχ i).2.2.1 g
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      simp only; gcongr
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ' {g} isCompact_singleton] with i hi
      simp [hi g rfl]
  refine fatou lam (fun i g => (‖cj ν (MonoidHom.id _) α (fun g => (χ i g : ℂ) * f g) g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2) _
    (fun i => C * (4 * nw lam ω (cj ν (MonoidHom.id _) α' f) + 4 * (DetWeightedKernelNorm ν α' ^ 2 * nw lam ω fun g => f g - (χ i g : ℂ) * f g))) _
    (fun i => measurable_weighted_enorm_sq hω.1 (cc α hα _ (c1 i))) (fun g => ?_) (fun i => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ' _ (hα.1.2.isCompact.image (continuous_const_mul g))] with i hi
    congr 3; unfold AdaptedFunctions.cj; congr 1; ext x
    by_cases hx : x ∈ tsupport α
    · simp [hi _ ⟨x, hx, rfl⟩]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · obtain ⟨Ω, hΩ, e⟩ := (hχ i).2.2.2
    refine (h _ (c1 i) (t1 i) ⟨Ω, hΩ, fun g hg => e g (left_ne_zero_of_mul hg)⟩).trans (mul_le_mul_right ?_ _)
    have : cj ν (MonoidHom.id _) α' (fun g => (χ i g : ℂ) * f g) = fun g => cj ν (MonoidHom.id _) α' f g - cj ν (MonoidHom.id _) α' (fun g => f g - (χ i g : ℂ) * f g) g := by
      ext g
      simp only [AdaptedFunctions.cj, MonoidHom.id_apply]
      rw [← integral_sub (integrable_mul_leftTranslate ν hα'.1 hf g) (integrable_mul_leftTranslate ν hα'.1 (c2 i) g)]
      congr 1; ext x; ring
    rw [this]
    refine (nw_sub_le lam hω.1 _ _ (cc α' hα' _ hf)).trans ?_
    gcongr
    exact nw_cj_le_KK_sq_mul hm ν lam hq h1 h2 h3 hω α' hα'.1 _ (c2 i) fun y g hy => enorm_uni_mul_of_tyN (t2 i) y g hy
  · have := ENNReal.Tendsto.const_mul (a := C) ((ENNReal.Tendsto.const_mul (a := 4) (ENNReal.Tendsto.const_mul (a := DetWeightedKernelNorm ν α' ^ 2) lim
      (.inr (ENNReal.pow_ne_top (KK_ne_top ν α' hα'.1)))) (.inr (by simp))).const_add (4 * nw lam ω (cj ν (MonoidHom.id _) α' f))) (.inr hC)
    simpa using this

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_low
