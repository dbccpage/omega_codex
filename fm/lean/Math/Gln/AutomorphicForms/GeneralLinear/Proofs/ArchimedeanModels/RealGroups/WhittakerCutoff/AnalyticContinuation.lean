import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.FubiniTorusGroup

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.L_j35 (uf continuousAt_toUnit unit_open)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma mp_contOn (s : ℂ) : ContinuousOn (fun t : 𝕜 => mp t s) {0}ᶜ := by
  unfold mp md
  refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
  exact ContinuousOn.log (continuous_norm.pow _).continuousOn fun t ht => pow_ne_zero _ (norm_ne_zero_iff.2 ht)

lemma continuous_modulusCpow_units (s : ℂ) : Continuous (fun t : 𝕜ˣ => mp t.val s) :=
  (mp_contOn s).comp_continuous Units.continuous_val fun t => t.ne_zero

lemma continuous_modulusCpow_det (z : ℂ) : Continuous (fun y : GL (Fin n) 𝕜 => mp y.val.det z) :=
  (mp_contOn z).comp_continuous (Continuous.matrix_det Units.continuous_val) fun y => det_ne y

lemma mp_norm {t : 𝕜} (h : t ≠ 0) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  unfold mp
  rw [Complex.norm_exp, Real.rpow_def_of_pos (md_pos h)]
  simp [mul_comm]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma groupIntegral_mul_const (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ F * c = GeneralLinearIntegral μ fun y => F y * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma integrable_norm_weight_mul_groupNorm_pow (μ : Measure 𝕜) (q : GL (Fin n) 𝕜 → ℂ) (c : ℝ) (M : ℕ) (hi : IGc μ fun y => q y * (ArchimedeanParameters.bn y ^ M : ℝ)) :
    Integrable (fun x => ‖ww q x‖ * (c * ArchimedeanParameters.bn (uf x) ^ M)) (muM μ n n) := by
  unfold IGc at hi
  refine (hi.norm.const_mul c).congr (Eventually.of_forall fun x => ?_)
  simp only [ww]
  by_cases hx : IsUnit (of x)
  · rw [extendByZero_of_isUnit _ hx, extendByZero_of_isUnit _ hx, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := groupNorm_ge_one (uf x); positivity)]
    ring
  · rw [extendByZero_eq_zero_of_not_isUnit₂ _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma q_int (μ : Measure 𝕜) (z : ℂ) (κ : GL (Fin n) 𝕜 → ℂ) (hκ : Measurable κ) (A : ℝ) (M₀ M r : ℕ) (hr : M₀ + M ≤ r) (hA : 0 ≤ A)
    (hmp : ∀ x : GL (Fin n) 𝕜, ‖mp x.val.det z‖ ≤ A * ArchimedeanParameters.bn x ^ M₀) (hI : IGc μ fun x => κ x * (ArchimedeanParameters.bn x ^ r : ℝ)) :
    IGc μ fun y => (mp y.val.det z * κ y) * (ArchimedeanParameters.bn y ^ M : ℝ) := by
  refine groupIntegrable_mono μ A ?_ (fun y => ?_) hI
  · exact ((continuous_modulusCpow_det z).measurable.mul hκ).mul (Complex.measurable_ofReal.comp (groupNorm_continuous.measurable.pow_const M))
  · have hb := groupNorm_ge_one y
    have h1 : ArchimedeanParameters.bn y ^ M₀ * ArchimedeanParameters.bn y ^ M ≤ ArchimedeanParameters.bn y ^ r := by rw [← pow_add]; exact pow_le_pow_right₀ hb hr
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ‖mp y.val.det z‖ * ‖κ y‖ * ArchimedeanParameters.bn y ^ M ≤ (A * ArchimedeanParameters.bn y ^ M₀) * ‖κ y‖ * ArchimedeanParameters.bn y ^ M := by gcongr; exact hmp y
      _ = A * ‖κ y‖ * (ArchimedeanParameters.bn y ^ M₀ * ArchimedeanParameters.bn y ^ M) := by ring
      _ ≤ A * ‖κ y‖ * ArchimedeanParameters.bn y ^ r := by gcongr
      _ = _ := by ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → FunctionalCoefficientsSmooth → WhittakerMellinAbsoluteBound → ConvolvedWhittakerMellinTransform := by
  intro _ _ _ hmA 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hSD hl hS hH
  have hμ : μ.IsAddHaarMeasure := hSD.1
  obtain ⟨σA, hA⟩ := hmA 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hSD.1 hl hS
  refine ⟨max σ₀ σA + 1, fun ρ => ?_⟩
  obtain ⟨N₁, C₁, hct⟩ := hH.ct 0 (ρ + 1)
  obtain ⟨K₁, M₁, hng1⟩ := hS.ng N₁
  obtain ⟨N₂, C₂, hA2⟩ := hA (max σ₀ σA + 1) ρ (by linarith [le_max_right σ₀ σA])
  obtain ⟨K₂, M₂, hng2⟩ := hS.ng N₂
  obtain ⟨A₀, M₀, hA0, hmp⟩ := mp_bd (n := 1 + l) (𝕜 := 𝕜) z
  refine ⟨M₀ + M₁ + M₂, fun κ hκ hI e he => ?_⟩
  have hv₀ : (e 1).val ∈ 𝒱 := (e 1).2
  obtain ⟨B₁, hB₁⟩ := hS.nb _ hv₀ N₁
  obtain ⟨B₂, hB₂⟩ := hS.nb _ hv₀ N₂
  set q : GL (Fin (1 + l)) 𝕜 → ℂ := fun y => mp y.val.det z * κ y with hq
  have mq : Measurable q := (continuous_modulusCpow_det z).measurable.mul hκ
  have i1 : IGc μ fun y => q y * (ArchimedeanParameters.bn y ^ M₁ : ℝ) := q_int μ z κ hκ A₀ M₀ M₁ _ (by omega) hA0 hmp hI
  have i2 : IGc μ fun y => q y * (ArchimedeanParameters.bn y ^ M₂ : ℝ) := q_int μ z κ hκ A₀ M₀ M₂ _ (by omega) hA0 hmp hI
  have hc : ∀ s, Continuous fun y => H 0 (e y) s := by
    intro s
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend (p := 𝒱) ((LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ).comp (H 0))
    have hv : ∀ v : 𝒱, ℓ' v.val = H 0 v s := fun v => by
      have := LinearMap.congr_fun hℓ' v
      simpa using this
    obtain ⟨N, C, h⟩ := hH.ct 0 ‖s‖
    have hctv : Ctv 𝔑 𝒱 ℓ' := ⟨N, C, fun v hv' B hB => by
      rw [hv ⟨v, hv'⟩]; exact h ⟨v, hv'⟩ B hB s le_rfl⟩
    have := continuous_of_smoothAt_id (hS.smoothAtAndDerivativeEq ℓ' hctv _ hv₀).1
    refine this.congr fun y => ?_
    rw [← he y, hv]
  have c12 := iteratedDeriv_groupIntegral_eq_zero μ q (fun y => H 0 (e y)) (C₁ * K₁ * B₁) ρ M₁ (fun y => hH.en 0 _) hc (fun y s hs => by
    have := hct (e y) _ (by rw [he y]; exact hng1 _ hv₀ B₁ y _ (groupNorm_ge_one y) (Bn_bn_self y) hB₁) s hs
    calc _ ≤ _ := this
      _ = _ := by ring) mq i1
  refine ⟨c12.1, fun s₀ h0 m hm => c12.2 s₀ h0 m fun y => hm _, fun s hs1 hs2 => ?_⟩
  set Vf : 𝕜ˣ × GL (Fin (1 + l)) 𝕜 → ℂ := fun a => ℓ (R (a1 a.1 * a.2) (e 1).val) * mp (a1 a.1 : GL (Fin (1 + l)) 𝕜).val.det z * mp a.1.val s with hVf
  have cV : Continuous Vf := by
    have c0 := continuous_of_smoothAt_id (hS.smoothAtAndDerivativeEq ℓ hS.ct _ hv₀).1
    exact ((c0.comp ((a1_cont.comp continuous_fst).mul continuous_snd)).mul ((continuous_modulusCpow_det z).comp (a1_cont.comp continuous_fst))).mul
      ((continuous_modulusCpow_units s).comp continuous_fst)
  have eV : ∀ t y, Vf (t, y) = TwistedWhittakerCoefficient R ℓ z (e y).val (a1 t) * ArchimedeanWhittaker.ch (0, s) t := by
    intro t y
    have : R (a1 t * y) (e 1).val = R (a1 t) (R y (e 1).val) := by rw [map_mul]; rfl
    simp only [hVf, TwistedWhittakerCoefficient, ch0, he y, this]
  have eN : ∀ y, (fun t : 𝕜ˣ => ((‖Vf (t, y)‖ : ℝ) : ℂ)) = fun t => ((‖TwistedWhittakerCoefficient R ℓ z (e y).val (a1 t)‖ * md t.val ^ s.re : ℝ) : ℂ) := by
    intro y; funext t
    rw [eV, norm_mul, ch0, mp_norm t.ne_zero]
  have hB : ∀ y, 𝔑 N₂ (e y).val (K₂ * ArchimedeanParameters.bn y ^ M₂ * B₂) := fun y => by
    rw [he y]; exact hng2 _ hv₀ B₂ y _ (groupNorm_ge_one y) (Bn_bn_self y) hB₂
  have F := fubini_torus_group μ Vf cV q mq (fun y => C₂ * K₂ * B₂ * ArchimedeanParameters.bn y ^ M₂)
    (fun y => by rw [eN]; exact (hA2 _ (e y).2 _ (hB y) s.re hs1.le hs2.le).1)
    (fun y => by
      rw [eN]
      calc _ ≤ _ := (hA2 _ (e y).2 _ (hB y) s.re hs1.le hs2.le).2
        _ = _ := by ring)
    (integrable_norm_weight_mul_groupNorm_pow μ q _ M₂ i2)
  have eC : (fun t : 𝕜ˣ => cvK μ (TwistedWhittakerCoefficient R ℓ z (e 1).val) κ (a1 t) * ArchimedeanWhittaker.ch (0, s) t) = fun t => GeneralLinearIntegral μ fun y => Vf (t, y) * q y := by
    funext t
    unfold cvK
    rw [groupIntegral_mul_const]
    congr 1; funext y
    rw [whittakerVector_mul, eV, he y, hq]; ring
  rw [eC]
  refine ⟨F.1, fun _ => ?_⟩
  rw [F.2, groupIntegral_mul_const]
  congr 1; funext y
  have h1 := (hH.eq 0 (e y) s (by linarith [le_max_left σ₀ σA])).2
  have h2 : DiagonalMellinTransform μ R ℓ z (e y).val (0, s) = UnitsIntegral μ fun t => Vf (t, y) := by
    unfold DiagonalMellinTransform; congr 1; funext t; rw [eV]
  rw [h1, h2]; ring

end GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
