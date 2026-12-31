import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.JointIntegrand

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n j : ℕ}

theorem side (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {W κ : GL (Fin n) 𝕜 → ℂ} {γ : 𝕜 × (Fin j → 𝕜) → GL (Fin n) 𝕜} {k : 𝕜ˣ → ℂ} (e : ℝ)
    (hW : Continuous W) (hκ : Measurable κ) (hk : IsRapidDecayAtZeroAndInfinity k) (P : 𝕜 × (Fin j → 𝕜) → Mx n 𝕜) (hP : Continuous P)
    (hγ : ∀ q, q.1 ≠ 0 → (γ q).val = of (P q)) (M : ℕ) (C : ℝ)
    (hB : ∀ q (x : GL (Fin n) 𝕜), q.1 ≠ 0 → ‖W (γ q * x)‖ * (1 + ‖q.2‖) ^ (j * dd 𝕜 + 1) ≤ C * (ArchimedeanParameters.bn x * max ‖q.1‖ ‖q.1‖⁻¹) ^ M)
    (hI : IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ M : ℝ))) :
    Integrable (fun q : 𝕜 × (Fin j → 𝕜) => cvK μ W κ (γ q * 1) * uk k q.1 * (md q.1 ^ e : ℝ)) (μ.prod (Measure.pi fun _ => μ)) ∧
    ∫ q : 𝕜 × (Fin j → 𝕜), cvK μ W κ (γ q * 1) * uk k q.1 * (md q.1 ^ e : ℝ) ∂(μ.prod (Measure.pi fun _ => μ)) =
      ∫ x, ex0 (fun g => κ g * ∫ q : 𝕜 × (Fin j → 𝕜), W (γ q * g) * uk k q.1 * (md q.1 ^ e : ℝ) ∂(μ.prod (Measure.pi fun _ => μ))) x
        / md (of x).det ^ n ∂muM μ n n := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin j => μ) := inferInstance
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  obtain ⟨C₀, hC₀, h0⟩ := exists_bound_kernel_mul_modulus_rpow hk e M (dd 𝕜 + 1)
  have hF : Integrable (JointIntegrand W κ γ k e) ((μ.prod (Measure.pi fun _ => μ)).prod (muM μ n n)) := by
    refine Integrable.mono' (((phi_int μ j).const_mul (|C| * C₀)).mul_prod (Integrable.norm hI))
      (measurable_jointIntegrand₂ e hW hκ hk.1 P hP hγ).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact norm_jointIntegrand_le e M _ _ C C₀ hC₀ hB h0 p
  have e1 : ∀ q, ∫ x, JointIntegrand W κ γ k e (q, x) ∂muM μ n n = cvK μ W κ (γ q * 1) * uk k q.1 * (md q.1 ^ e : ℝ) := by
    intro q
    unfold JointIntegrand cvK GeneralLinearIntegral
    simp only []
    rw [integral_mul_const, integral_mul_const]
  have e2 : ∀ x, ∫ q, JointIntegrand W κ γ k e (q, x) ∂(μ.prod (Measure.pi fun _ => μ)) =
      ex0 (fun g => κ g * ∫ q : 𝕜 × (Fin j → 𝕜), W (γ q * g) * uk k q.1 * (md q.1 ^ e : ℝ) ∂(μ.prod (Measure.pi fun _ => μ))) x
        / md (of x).det ^ n := by
    intro x
    by_cases hx : IsUnit (of x)
    · have h1 : of x = hx.unit.val := rfl
      have h2 : ∀ q, JointIntegrand W κ γ k e (q, x) = (κ hx.unit / md (of x).det ^ n) * (W (γ q * hx.unit) * uk k q.1 * (md q.1 ^ e : ℝ)) := by
        intro q
        unfold JointIntegrand
        simp only []
        rw [extendByZero_of_eq_val _ h1, mul_one]; ring
      simp_rw [h2]
      rw [integral_const_mul, extendByZero_of_eq_val _ h1]; ring
    · have h2 : ∀ q, JointIntegrand W κ γ k e (q, x) = 0 := by
        intro q
        unfold JointIntegrand
        simp only []
        rw [extendByZero_of_not_isUnit _ hx]; simp
      simp_rw [h2]
      rw [extendByZero_of_not_isUnit _ hx]; simp
  refine ⟨(hF.integral_prod_left).congr (ae_of_all _ e1), ?_⟩
  calc _ = ∫ q, ∫ x, JointIntegrand W κ γ k e (q, x) ∂muM μ n n ∂(μ.prod (Measure.pi fun _ => μ)) := by simp_rw [e1]
    _ = ∫ x, ∫ q, JointIntegrand W κ γ k e (q, x) ∂(μ.prod (Measure.pi fun _ => μ)) ∂muM μ n n := integral_integral_swap hF
    _ = _ := by simp_rw [e2]

end GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
