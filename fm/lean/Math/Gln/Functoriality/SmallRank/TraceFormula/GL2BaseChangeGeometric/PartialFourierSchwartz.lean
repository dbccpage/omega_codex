import Mathlib
open MeasureTheory Filter Topology SchwartzMap
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
variable {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  (B : E₂ →L[ℝ] E₃ →L[ℝ] ℝ) (μ : Measure E₂) [μ.IsAddHaarMeasure]
def ph (x : E₂) (y : E₃) : ℂ := Complex.exp ((B x y : ℂ) * Complex.I)
theorem norm_bilinearPhase (x : E₂) (y : E₃) : ‖ph B x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
def PartialFourierTransform₂ (G : 𝓢(E₁ × E₂, F)) (z : E₁ × E₃) : F := ∫ x, ph B x z.2 • G (z.1, x) ∂μ
def dd (E₂ : Type) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : ℕ := Module.finrank ℝ E₂ + 1
theorem schwartz_prod_weighted_decay (G : 𝓢(E₁ × E₂, F)) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ γ x, (1 + ‖γ‖) ^ N * ‖G (γ, x)‖ ≤ C * (1 + ‖x‖) ^ (-(dd E₂ : ℝ)) := by
  have h := fun z => one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N + dd E₂, 0)) le_rfl le_rfl G z
  refine ⟨2 ^ (N + dd E₂) * ((Finset.Iic (N + dd E₂, 0)).sup (schwartzSeminormFamily ℝ (E₁ × E₂) F)) G, by positivity, fun γ x => ?_⟩
  have a := h (γ, x)
  rw [norm_iteratedFDeriv_zero] at a
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ a
  have e1 : 1 + ‖γ‖ ≤ 1 + ‖(γ, x)‖ := by simp [Prod.norm_def]
  have e2 : 1 + ‖x‖ ≤ 1 + ‖(γ, x)‖ := by simp [Prod.norm_def]
  rw [pow_add]
  have e3 := pow_le_pow_left₀ (by positivity) e1 N
  have e4 := pow_le_pow_left₀ (by positivity) e2 (dd E₂)
  calc _ = (1 + ‖γ‖) ^ N * (1 + ‖x‖) ^ dd E₂ * ‖G (γ, x)‖ := by ring
    _ ≤ (1 + ‖(γ, x)‖) ^ N * (1 + ‖(γ, x)‖) ^ dd E₂ * ‖G (γ, x)‖ := by gcongr
theorem integrable_one_add_norm_rpow_neg : Integrable (fun x : E₂ => (1 + ‖x‖) ^ (-(dd E₂ : ℝ))) μ :=
  integrable_one_add_norm (by simp [dd])
theorem continuous_bilinearPhase (y : E₃) : Continuous fun x : E₂ => ph B x y := by unfold ph; fun_prop
theorem sl_int (G : 𝓢(E₁ × E₂, F)) (γ : E₁) (y : E₃) : Integrable (fun x => ph B x y • G (γ, x)) μ := by
  obtain ⟨C, C0, h⟩ := schwartz_prod_weighted_decay G 0
  refine ((integrable_one_add_norm_rpow_neg (E₂ := E₂) μ).const_mul C).mono' (((continuous_bilinearPhase B y).smul (G.continuous.comp (by fun_prop))).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, norm_bilinearPhase, one_mul]
  simpa using h γ x
theorem pt_bd (G : 𝓢(E₁ × E₂, F)) (N : ℕ) : ∃ C, ∀ γ y, (1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖ ≤ C := by
  obtain ⟨C, C0, h⟩ := schwartz_prod_weighted_decay G N
  refine ⟨∫ x, C * (1 + ‖x‖) ^ (-(dd E₂ : ℝ)) ∂μ, fun γ y => ?_⟩
  have : (1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖ = ‖∫ x, ((1 + ‖γ‖) ^ N : ℝ) • (ph B x y • G (γ, x)) ∂μ‖ := by
    rw [integral_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  rw [this]
  refine norm_integral_le_of_norm_le ((integrable_one_add_norm_rpow_neg (E₂ := E₂) μ).const_mul C) (.of_forall fun x => ?_)
  rw [norm_smul, norm_smul, norm_bilinearPhase, one_mul, Real.norm_of_nonneg (by positivity)]
  exact h γ x
def FirstFactorDerivative (G : 𝓢(E₁ × E₂, F)) : 𝓢(E₁ × E₂, (E₁ × E₃) →L[ℝ] F) :=
  postcompCLM (𝕜 := ℝ) ((ContinuousLinearMap.compL ℝ (E₁ × E₃) (E₁ × E₂) F).flip
    ((ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₃))) (fderivCLM ℝ (E₁ × E₂) F G) +
  (Complex.I : ℂ) • smulRightCLM ℝ F (((ContinuousLinearMap.compL ℝ (E₁ × E₃) E₃ ℝ).flip (ContinuousLinearMap.snd ℝ E₁ E₃)).comp
    (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂))) G
theorem DG_apply₂ (G : 𝓢(E₁ × E₂, F)) (γ : E₁) (x : E₂) (h : E₁ × E₃) :
    FirstFactorDerivative B G (γ, x) h = fderiv ℝ G (γ, x) (h.1, 0) + ((B x h.2 : ℂ) * Complex.I) • G (γ, x) := by
  have e : (B x h.2 : ℂ) * Complex.I = Complex.I * (B x h.2 : ℝ) := mul_comm _ _
  simp only [FirstFactorDerivative, add_apply, smul_apply, postcompCLM_apply, fderivCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smulRightCLM_apply_apply, ContinuousLinearMap.smulRight_apply]
  rw [e, mul_smul]
  congr 1
  exact congrArg (Complex.I • ·) (algebraMap_smul ℂ ((B x) h.2) (G (γ, x))).symm
theorem pt_fderiv (G : 𝓢(E₁ × E₂, F)) (z : E₁ × E₃) : HasFDerivAt (PartialFourierTransform₂ B μ G) (PartialFourierTransform₂ B μ (FirstFactorDerivative B G) z) z := by
  obtain ⟨C, C0, h⟩ := schwartz_prod_weighted_decay (FirstFactorDerivative B G) 0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun z x => ph B x z.2 • G (z.1, x))
    (F' := fun z x => ph B x z.2 • FirstFactorDerivative B G (z.1, x)) (x₀ := z) (s := Set.univ)
    (bound := fun x => C * (1 + ‖x‖) ^ (-(dd E₂ : ℝ))) univ_mem
    (.of_forall fun z => (sl_int B μ G _ _).1) (sl_int B μ G _ _) (sl_int B μ (FirstFactorDerivative B G) _ _).1
    (.of_forall fun x z _ => ?_) ((integrable_one_add_norm_rpow_neg (E₂ := E₂) μ).const_mul C) (.of_forall fun x z _ => ?_)
  · rw [norm_smul, norm_bilinearPhase, one_mul]
    simpa using h z.1 x
  · have h1 : HasFDerivAt (fun z : E₁ × E₃ => (B x z.2 : ℂ) * Complex.I)
        (Complex.I • (Complex.ofRealCLM.comp ((B x).comp (ContinuousLinearMap.snd ℝ E₁ E₃)))) z := by
      have := (Complex.I • (Complex.ofRealCLM.comp ((B x).comp (ContinuousLinearMap.snd ℝ E₁ E₃)))).hasFDerivAt (x := z)
      refine this.congr_of_eventuallyEq (.of_forall fun w => ?_)
      simp [mul_comm]
    have h2 := h1.cexp
    have h3 : HasFDerivAt (fun z : E₁ × E₃ => G (z.1, x)) ((fderiv ℝ G (z.1, x)).comp
        ((ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₃))) z := by
      have a : HasFDerivAt (fun z : E₁ × E₃ => (z.1, x)) ((ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₃)) z := by
        have := ((ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₃)).hasFDerivAt (x := z)
        refine (this.add_const (((0 : E₁), x) : E₁ × E₂)).congr_of_eventuallyEq (.of_forall fun w => ?_)
        simp
      exact (G.differentiableAt.hasFDerivAt (x := (z.1, x))).comp z a
    have h4 := h2.smul h3
    refine h4.congr_fderiv ?_
    ext w
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_snd', DG_apply₂, ph, smul_add, smul_smul, mul_comm]
      simp [ph, smul_add, smul_smul, mul_comm, mul_left_comm]
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_snd', DG_apply₂, ph, smul_add, smul_smul, mul_comm]
      simp [ph, smul_add, smul_smul, mul_comm, mul_left_comm]
      congr 1
      ring
def SecondFactorDirectionalDeriv (G : 𝓢(E₁ × E₂, F)) (h : E₂) : 𝓢(E₁ × E₂, F) := SchwartzMap.evalCLM ℝ (E₁ × E₂) F ((0, h) : E₁ × E₂) (fderivCLM ℝ (E₁ × E₂) F G)
theorem Gh_ap (G : 𝓢(E₁ × E₂, F)) (h : E₂) (z) : SecondFactorDirectionalDeriv G h z = fderiv ℝ G z (0, h) := by
  simp [SecondFactorDirectionalDeriv, evalCLM_apply_apply, fderivCLM_apply]
theorem partialFourier_directionalDeriv (G : 𝓢(E₁ × E₂, F)) (h : E₂) (γ : E₁) (y : E₃) (c : ℂ) (hc : c = (B h y : ℂ) * Complex.I) :
    PartialFourierTransform₂ B μ (SecondFactorDirectionalDeriv G h) (γ, y) = -(c • PartialFourierTransform₂ B μ G (γ, y)) := by
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (f := fun x => ph B x y)
    (f' := fun x => c * ph B x y) (g := fun x => G (γ, x)) (g' := fun x => SecondFactorDirectionalDeriv G h (γ, x)) (v := h)
    (B := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F)) ?_ ?_ ?_ ?_ ?_
  · simp only [ContinuousLinearMap.lsmul_apply, mul_smul] at key
    rw [integral_smul] at key
    exact key
  · simp only [ContinuousLinearMap.lsmul_apply, mul_smul]
    exact (sl_int B μ G γ y).smul c
  · exact sl_int B μ (SecondFactorDirectionalDeriv G h) γ y
  · exact sl_int B μ G γ y
  · intro x _
    have h1 : HasFDerivAt (fun x : E₂ => (B x y : ℂ) * Complex.I)
        (Complex.I • (Complex.ofRealCLM.comp (B.flip y))) x := by
      refine (Complex.I • (Complex.ofRealCLM.comp (B.flip y))).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun w => ?_)
      simp [mul_comm]
    have := h1.cexp.hasLineDerivAt h
    have e : c * ph B x y = (Complex.exp ((B x y : ℂ) * Complex.I) • Complex.I • Complex.ofRealCLM.comp (B.flip y)) h := by
      subst hc
      simp [ph]
      ring
    rw [e]
    exact this
  · intro x _
    have a : HasFDerivAt (fun x : E₂ => (γ, x)) (ContinuousLinearMap.inr ℝ E₁ E₂) x := by
      refine ((ContinuousLinearMap.inr ℝ E₁ E₂).hasFDerivAt.add_const ((γ, 0) : E₁ × E₂)).congr_of_eventuallyEq (.of_forall fun w => ?_)
      simp
    have := ((G.differentiableAt.hasFDerivAt (x := (γ, x))).comp x a).hasLineDerivAt h
    rw [Gh_ap]
    simpa [Function.comp_def] using this
theorem ibp (G : 𝓢(E₁ × E₂, F)) (h : E₂) (γ : E₁) (y : E₃) :
    PartialFourierTransform₂ B μ (SecondFactorDirectionalDeriv G h) (γ, y) = -(((B h y : ℂ) * Complex.I) • PartialFourierTransform₂ B μ G (γ, y)) := partialFourier_directionalDeriv B μ G h γ y _ rfl
theorem exists_norm_le_sum_abs_of_nondegenerate (hnd : ∀ y, (∀ x, B x y = 0) → y = 0) : ∃ A, 0 ≤ A ∧ ∀ y, ‖y‖ ≤ A * ∑ i, |B (Module.finBasis ℝ E₂ i) y| := by
  set b := Module.finBasis ℝ E₂
  let T : E₃ →ₗ[ℝ] (_ → ℝ) := LinearMap.pi fun i => (B (b i)).toLinearMap
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => hnd y fun x => by
    have : (B.flip y).toLinearMap = 0 := b.ext fun i => by simpa [T] using congrFun hy i
    simpa using LinearMap.congr_fun this x
  obtain ⟨K, K0, hK⟩ := T.exists_antilipschitzWith hT
  refine ⟨K, K.2, fun y => ?_⟩
  have := hK.le_mul_dist y 0
  simp only [dist_zero_right, map_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
  exact Finset.single_le_sum (f := fun i => |B (b i) y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
theorem exists_bound_norm_pow_mul_partialFourier (hnd : ∀ y, (∀ x, B x y = 0) → y = 0) (n : ℕ) : ∀ (G : 𝓢(E₁ × E₂, F)) (N : ℕ), ∃ C, ∀ γ y,
    ‖y‖ ^ n * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖) ≤ C := by
  induction n with
  | zero => intro G N; simpa using pt_bd B μ G N
  | succ n ih =>
    intro G N
    obtain ⟨A, A0, hA⟩ := exists_norm_le_sum_abs_of_nondegenerate B hnd
    choose C hC using fun i => ih (SecondFactorDirectionalDeriv G (Module.finBasis ℝ E₂ i)) N
    refine ⟨A * ∑ i, C i, fun γ y => ?_⟩
    have e : ∀ i, |B (Module.finBasis ℝ E₂ i) y| * ‖PartialFourierTransform₂ B μ G (γ, y)‖ = ‖PartialFourierTransform₂ B μ (SecondFactorDirectionalDeriv G (Module.finBasis ℝ E₂ i)) (γ, y)‖ := fun i => by
      rw [ibp, norm_neg, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc _ = ‖y‖ * (‖y‖ ^ n * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖)) := by ring
      _ ≤ (A * ∑ i, |B (Module.finBasis ℝ E₂ i) y|) * (‖y‖ ^ n * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖)) := by
        gcongr; exact hA y
      _ = A * ∑ i, ‖y‖ ^ n * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ (SecondFactorDirectionalDeriv G (Module.finBasis ℝ E₂ i)) (γ, y)‖) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e]; ring
      _ ≤ _ := by gcongr; exact hC _ _ _
theorem pow_bd (a : ℝ) (a0 : 0 ≤ a) (N : ℕ) : (1 + a) ^ N ≤ 2 ^ N * (1 + a ^ N) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg a0 N])
  · calc (1 + a) ^ N ≤ (2 * a) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * a ^ N := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith
theorem decay0 (hnd : ∀ y, (∀ x, B x y = 0) → y = 0) (G : 𝓢(E₁ × E₂, F)) (N : ℕ) :
    ∃ C, ∀ z, (1 + ‖z‖) ^ N * ‖PartialFourierTransform₂ B μ G z‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := exists_bound_norm_pow_mul_partialFourier B μ hnd 0 G N
  obtain ⟨C₁, h₁⟩ := exists_bound_norm_pow_mul_partialFourier B μ hnd N G N
  refine ⟨2 ^ N * (C₀ + C₁), fun ⟨γ, y⟩ => ?_⟩
  have e : 1 + ‖(γ, y)‖ ≤ (1 + ‖γ‖) * (1 + ‖y‖) := by
    have a := norm_nonneg γ
    have b := norm_nonneg y
    rw [Prod.norm_def]
    rcases le_total ‖γ‖ ‖y‖ with h | h <;> simp [h] <;> nlinarith
  have n0 := norm_nonneg (PartialFourierTransform₂ B μ G (γ, y))
  calc _ ≤ ((1 + ‖γ‖) * (1 + ‖y‖)) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖ := by gcongr
    _ = (1 + ‖y‖) ^ N * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖) := by rw [mul_pow]; ring
    _ ≤ (2 ^ N * (1 + ‖y‖ ^ N)) * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖) := by
      gcongr; exact pow_bd _ (norm_nonneg _) N
    _ = 2 ^ N * (‖y‖ ^ 0 * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖) + ‖y‖ ^ N * ((1 + ‖γ‖) ^ N * ‖PartialFourierTransform₂ B μ G (γ, y)‖)) := by ring
    _ ≤ _ := by gcongr <;> simp only [h₀, h₁]
theorem pt_main (hnd : ∀ y, (∀ x, B x y = 0) → y = 0) (k : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] (G : 𝓢(E₁ × E₂, F)),
    ContDiff ℝ k (PartialFourierTransform₂ B μ G) ∧ ∀ N, ∃ C, ∀ z, (1 + ‖z‖) ^ N * ‖iteratedFDeriv ℝ k (PartialFourierTransform₂ B μ G) z‖ ≤ C := by
  induction k with
  | zero =>
    intro F _ _ _ _ _ G
    refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun z => (pt_fderiv B μ G z).continuousAt), fun N => ?_⟩
    simpa using decay0 B μ hnd G N
  | succ k ih =>
    intro F _ _ _ _ _ G
    have e : fderiv ℝ (PartialFourierTransform₂ B μ G) = PartialFourierTransform₂ B μ (FirstFactorDerivative B G) := funext fun z => (pt_fderiv B μ G z).fderiv
    obtain ⟨c, b⟩ := ih _ (FirstFactorDerivative B G)
    refine ⟨?_, fun N => ?_⟩
    · rw [Nat.cast_add_one]
      exact contDiff_succ_iff_fderiv.2 ⟨fun z => (pt_fderiv B μ G z).differentiableAt, by simp, e ▸ c⟩
    · obtain ⟨C, h⟩ := b N
      exact ⟨C, fun z => by rw [← norm_iteratedFDeriv_fderiv, e]; exact h z⟩
theorem pft (hnd : ∀ y, (∀ x, B x y = 0) → y = 0) (G : 𝓢(E₁ × E₂, ℂ)) : ∃ Q : 𝓢(E₁ × E₃, ℂ), ∀ z, Q z = ∫ x, ph B x z.2 * G (z.1, x) ∂μ :=
  ⟨⟨PartialFourierTransform₂ B μ G, contDiff_infty.2 fun n => (pt_main B μ hnd n ℂ G).1, fun k n => by
    obtain ⟨C, h⟩ := (pt_main B μ hnd n ℂ G).2 k
    exact ⟨C, fun z => le_trans (by gcongr; linarith) (h z)⟩⟩, fun z => rfl⟩
end CyclicBaseChange.E.PartialFourierSchwartz
