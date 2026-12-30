import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.L_j35 (uf continuousAt_toUnit unit_open)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma extendByZero_of_isUnit (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (h : IsUnit (of x)) : ex0 F x = F (uf x) := by simp [ex0, uf, h]
lemma extendByZero_eq_zero_of_not_isUnit₂ (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (h : ¬ IsUnit (of x)) : ex0 F x = 0 := by simp [ex0, h]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma groupIntegrable_mono (μ : Measure 𝕜) {F F' : GL (Fin n) 𝕜 → ℂ} (A : ℝ) (hF : Measurable F) (h : ∀ y, ‖F y‖ ≤ A * ‖F' y‖) (h' : IGc μ F') : IGc μ F := by
  unfold IGc at h' ⊢
  have hm : Measurable fun x : Mx n 𝕜 => (of x).det := by
    have : Continuous fun x : Mx n 𝕜 => (of x).det := Continuous.matrix_det (continuous_id)
    exact this.measurable
  have hmd : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  refine (h'.norm.const_mul A).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((extendByZero_measurable hF).div ((Complex.measurable_ofReal.comp (hmd.comp hm)).pow_const n)).aestronglyMeasurable
  · rw [norm_div, norm_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : IsUnit (of x)
    · rw [extendByZero_of_isUnit _ hx, extendByZero_of_isUnit _ hx]; exact h _
    · rw [extendByZero_eq_zero_of_not_isUnit₂ _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

def ww (q : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) : ℂ := ex0 q x / md (of x).det ^ n
def ZeroExtensionFamily (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) (x : Mx n 𝕜) (s : ℂ) : ℂ := ex0 (fun y => Hh y s) x

lemma groupIntegral_eq_integral_zeroExtensionFamily (μ : Measure 𝕜) (q : GL (Fin n) 𝕜 → ℂ) (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) (s : ℂ) :
    GeneralLinearIntegral μ (fun y => Hh y s * q y) = ∫ x, ww q x * ZeroExtensionFamily Hh x s ∂muM μ n n := by
  unfold GeneralLinearIntegral ww ZeroExtensionFamily
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma measurable_densityWeight {q : GL (Fin n) 𝕜 → ℂ} (hq : Measurable q) : Measurable (ww q) := by
  have hm : Measurable fun x : Mx n 𝕜 => (of x).det := by
    have : Continuous fun x : Mx n 𝕜 => (of x).det := Continuous.matrix_det (continuous_id)
    exact this.measurable
  have hmd : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  exact (extendByZero_measurable hq).div ((Complex.measurable_ofReal.comp (hmd.comp hm)).pow_const n)

lemma KK_of_isUnit (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) {x : Mx n 𝕜} (h : IsUnit (of x)) : ZeroExtensionFamily Hh x = Hh (uf x) := by
  funext s; exact extendByZero_of_isUnit _ h
lemma KK_of_not_isUnit (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) {x : Mx n 𝕜} (h : ¬ IsUnit (of x)) : ZeroExtensionFamily Hh x = fun _ => 0 := by
  funext s; exact extendByZero_eq_zero_of_not_isUnit₂ _ h

theorem hyp (μ : Measure 𝕜) (q : GL (Fin n) 𝕜 → ℂ) (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) (c ρ : ℝ) (M : ℕ)
    (hd : ∀ y, Differentiable ℂ (Hh y)) (hc : ∀ s, Continuous fun y => Hh y s)
    (hb : ∀ y s, ‖s‖ ≤ ρ + 1 → ‖Hh y s‖ ≤ c * ArchimedeanParameters.bn y ^ M) (hq : Measurable q)
    (hi : IGc μ fun y => q y * (ArchimedeanParameters.bn y ^ M : ℝ)) (s₀ : ℂ) (hs : ‖s₀‖ ≤ ρ) :
    Hyp (muM μ n n) (ww q) (ZeroExtensionFamily Hh) (fun x => c * ArchimedeanParameters.bn (uf x) ^ M) s₀ 1 where
  d x := by
    by_cases hx : IsUnit (of x)
    · rw [KK_of_isUnit _ hx]; exact hd _
    · rw [KK_of_not_isUnit _ hx]; exact differentiable_const _
  m s := (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.measurable_extendByZero₂ _ (hc s)).aestronglyMeasurable
  wm := (measurable_densityWeight hq).aestronglyMeasurable
  b x s h := by
    have h1 : ‖s‖ ≤ ρ + 1 := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    by_cases hx : IsUnit (of x)
    · rw [KK_of_isUnit _ hx]; exact hb _ _ h1
    · rw [KK_of_not_isUnit _ hx, norm_zero]; exact (norm_nonneg _).trans (hb _ _ h1)
  i := by
    unfold IGc at hi
    refine (hi.norm.const_mul c).congr (Eventually.of_forall fun x => ?_)
    simp only [ww]
    by_cases hx : IsUnit (of x)
    · rw [extendByZero_of_isUnit _ hx, extendByZero_of_isUnit _ hx, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := groupNorm_ge_one (uf x); positivity)]
      ring
    · rw [extendByZero_eq_zero_of_not_isUnit₂ _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp
  r0 := one_pos

theorem iteratedDeriv_groupIntegral_eq_zero (μ : Measure 𝕜) (q : GL (Fin n) 𝕜 → ℂ) (Hh : GL (Fin n) 𝕜 → ℂ → ℂ) (c ρ : ℝ) (M : ℕ)
    (hd : ∀ y, Differentiable ℂ (Hh y)) (hc : ∀ s, Continuous fun y => Hh y s)
    (hb : ∀ y s, ‖s‖ ≤ ρ + 1 → ‖Hh y s‖ ≤ c * ArchimedeanParameters.bn y ^ M) (hq : Measurable q)
    (hi : IGc μ fun y => q y * (ArchimedeanParameters.bn y ^ M : ℝ)) :
    DifferentiableOn ℂ (fun s => GeneralLinearIntegral μ fun y => Hh y s * q y) (Metric.ball 0 ρ) ∧
    ∀ s₀ ∈ Metric.ball (0 : ℂ) ρ, ∀ m, (∀ y, iteratedDeriv m (Hh y) s₀ = 0) → iteratedDeriv m (fun s => GeneralLinearIntegral μ fun y => Hh y s * q y) s₀ = 0 := by
  have e : (fun s => GeneralLinearIntegral μ fun y => Hh y s * q y) = fun s => ∫ x, ww q x * ZeroExtensionFamily Hh x s ∂muM μ n n := funext fun s => groupIntegral_eq_integral_zeroExtensionFamily μ q Hh s
  rw [e]
  have hle : ∀ s₀ ∈ Metric.ball (0 : ℂ) ρ, ‖s₀‖ ≤ ρ := fun s₀ h => by
    have : ‖s₀‖ < ρ := by simpa using h
    exact this.le
  refine ⟨fun s₀ h0 => ?_, fun s₀ h0 m hm => ?_⟩
  · have H := hyp μ q Hh c ρ M hd hc hb hq hi s₀ (hle s₀ h0)
    exact (H.hd (Metric.mem_ball_self (by norm_num))).differentiableAt.differentiableWithinAt
  · have H := hyp μ q Hh c ρ M hd hc hb hq hi s₀ (hle s₀ h0)
    rw [iteratedDeriv_integral₂ m _ _ _ H]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    by_cases hx : IsUnit (of x)
    · simp only [KK_of_isUnit _ hx, hm, mul_zero]
    · simp only [KK_of_not_isUnit _ hx]; simp

end GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
