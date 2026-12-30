import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.ProductIntegrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜]

lemma ez_mul_comp_div (k κ : 𝕜ˣ → ℂ) (b : 𝕜ˣ) (t : 𝕜) : ez (fun u => k u * κ (b / u)) t = ez k t * ez κ (b.val / t) := by
  by_cases h : t = 0
  · simp [h, unitsExtendByZero_zero]
  · rw [unitsExtendByZero_of_ne_zero _ h, unitsExtendByZero_of_ne_zero _ h]
    congr 1
    rw [← unitsExtendByZero_val κ]; simp

lemma extendByZero_of_isUnit₂ {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (h : IsUnit (of x)) : ex0 F x = F h.unit := by simp [ex0, h]
lemma extendByZero_of_not_isUnit₃ {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (h : ¬ IsUnit (of x)) : ex0 F x = 0 := by simp [ex0, h]

lemma swap [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (n : ℕ) (P : GL (Fin n) 𝕜 → ℂ) (δ : GL (Fin n) 𝕜 → 𝕜ˣ)
    (D : Mx n 𝕜 → 𝕜) (hD : Measurable D) (hDδ : ∀ x (h : IsUnit (of x)), (δ h.unit).val = D x) (k κ : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (τ C : ℝ)
    (hP : IGc μ (fun x => P x * ((md (δ x).val ^ τ : ℝ) : ℂ)))
    (hk : IUc μ (fun u => k u * ((md u.val ^ (-τ) : ℝ) : ℂ)))
    (hκ : Continuous κ) (hκb : ∀ t, ‖κ t‖ ≤ C * md t.val ^ τ) :
    GeneralLinearIntegral μ (fun x => P x * cvU μ k κ (a * δ x)) = UnitsIntegral μ (fun u => k u * GeneralLinearIntegral μ (fun x => P x * κ (a / u * δ x))) := by
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  set f : Mx n 𝕜 → ℂ := fun x => ex0 P x / md (of x).det ^ n with hf
  set K : 𝕜 → ℂ := fun t => ez k t / md t with hK
  have hK0 : K 0 = 0 := by simp [hK, unitsExtendByZero_zero]
  have hint : Integrable (fun p : Mx n 𝕜 × 𝕜 => f p.1 * (K p.2 * ez κ (a.val * D p.1 / p.2))) ((muM μ n n).prod μ) := by
    refine prodInt (muM μ n n) μ f K (ez κ) D a.val τ C a.ne_zero (measurable_unitsExtendByZero hκ) hD ?_ ?_ ?_ hK0 ?_
    · refine Integrable.congr hP (Eventually.of_forall fun x => ?_)
      simp only [hf]
      by_cases h : IsUnit (of x)
      · rw [extendByZero_of_isUnit₂ _ h, extendByZero_of_isUnit₂ _ h, hDδ x h]; ring
      · rw [extendByZero_of_not_isUnit₃ _ h, extendByZero_of_not_isUnit₃ _ h]; simp
    · intro x hx
      have h : ¬ IsUnit (of x) := fun h => (δ h.unit).ne_zero ((hDδ x h).trans hx)
      simp [hf, extendByZero_of_not_isUnit₃ _ h]
    · refine Integrable.congr hk (Eventually.of_forall fun t => ?_)
      simp only [hK]
      by_cases h : t = 0
      · simp [h, unitsExtendByZero_zero]
      · rw [dif_neg h, unitsExtendByZero_of_ne_zero _ h]; simp only [Units.val_mk0]; ring
    · intro z hz
      rw [unitsExtendByZero_of_ne_zero _ hz]; simpa using hκb (Units.mk0 z hz)
  have h1 : GeneralLinearIntegral μ (fun x => P x * cvU μ k κ (a * δ x)) = ∫ x, ∫ t, f x * (K t * ez κ (a.val * D x / t)) ∂μ ∂(muM μ n n) := by
    unfold GeneralLinearIntegral
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf]
    by_cases h : IsUnit (of x)
    · rw [extendByZero_of_isUnit₂ _ h, extendByZero_of_isUnit₂ _ h, integral_const_mul]
      have : cvU μ k κ (a * δ h.unit) = ∫ t, K t * ez κ (a.val * D x / t) ∂μ := by
        show (∫ t, ez (fun u => k u * κ (a * δ h.unit / u)) t / md t ∂μ) = _
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hK]
        rw [ez_mul_comp_div, Units.val_mul, hDδ x h]; ring
      rw [this]; ring
    · rw [extendByZero_of_not_isUnit₃ _ h, extendByZero_of_not_isUnit₃ _ h]; simp
  have h2 : UnitsIntegral μ (fun u => k u * GeneralLinearIntegral μ (fun x => P x * κ (a / u * δ x))) = ∫ t, ∫ x, f x * (K t * ez κ (a.val * D x / t)) ∂(muM μ n n) ∂μ := by
    show (∫ t, ez (fun u => k u * GeneralLinearIntegral μ (fun x => P x * κ (a / u * δ x))) t / md t ∂μ) = _
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only []
    by_cases h : t = 0
    · simp [h, unitsExtendByZero_zero, hK0]
    · rw [unitsExtendByZero_of_ne_zero _ h]
      have : GeneralLinearIntegral μ (fun x => P x * κ (a / Units.mk0 t h * δ x)) = ∫ x, f x * ez κ (a.val * D x / t) ∂(muM μ n n) := by
        unfold GeneralLinearIntegral
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hf]
        by_cases hx : IsUnit (of x)
        · rw [extendByZero_of_isUnit₂ _ hx, extendByZero_of_isUnit₂ _ hx, ← unitsExtendByZero_val κ]
          have : ((a / Units.mk0 t h * δ hx.unit : 𝕜ˣ) : 𝕜) = a.val * D x / t := by
            rw [Units.val_mul, Units.val_div_eq_div_val, hDδ x hx, Units.val_mk0]; ring
          rw [this]; ring
        · rw [extendByZero_of_not_isUnit₃ _ hx, extendByZero_of_not_isUnit₃ _ hx]; simp
      rw [this, ← unitsExtendByZero_of_ne_zero k h]
      have e : ∀ x, f x * (K t * ez κ (a.val * D x / t)) = K t * (f x * ez κ (a.val * D x / t)) := fun x => by ring
      simp only [e]
      rw [integral_const_mul]
      simp only [hK]; ring
  rw [h1, h2]
  exact integral_integral_swap hint

end GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
