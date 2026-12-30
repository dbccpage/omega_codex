import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ProductDifference

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem mp_nrm (t : 𝕜) (z : ℂ) : ‖mp t z‖ = Real.exp (z.re * Real.log (md t)) := by
  unfold mp; rw [Complex.norm_exp]; simp

def InversePowerWeight (P : ℕ) : ι → Mx n 𝕜 → ℂ := fun _ x => (((1 + ‖x‖) ^ P)⁻¹ : ℝ)

theorem wt_mul (P : ℕ) (i : ι) (x : Mx n 𝕜) : (((1 + ‖x‖) ^ P : ℝ) : ℂ) * InversePowerWeight (ι := ι) P i x = 1 := by
  unfold InversePowerWeight
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]

theorem wt_cont (P : ℕ) (i : ι) : Continuous (InversePowerWeight (n := n) (𝕜 := 𝕜) P i) := by
  unfold InversePowerWeight
  refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun x => by positivity)

theorem wt_bd (P : ℕ) (i : ι) (x : Mx n 𝕜) : ‖InversePowerWeight (ι := ι) P i x‖ * (1 + ‖x‖) ^ P ≤ 1 := by
  unfold InversePowerWeight
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]

theorem prod_eq_prod_mul_pow_mul_prod_weight (P : ℕ) (Θ : ι → Mx n 𝕜 → ℂ) (X : ι → Mx n 𝕜) :
    ∏ i, Θ i (X i) = (∏ i, Θ i (X i) * (((1 + ‖X i‖) ^ P : ℝ) : ℂ)) * ∏ i, InversePowerWeight (ι := ι) P i (X i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, wt_mul, mul_one]

theorem nrm_w (P : ℕ) (z : ℂ) (x : Mx n 𝕜) : ‖z * (((1 + ‖x‖) ^ P : ℝ) : ℂ)‖ = ‖z‖ * (1 + ‖x‖) ^ P := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_zetaIntegrand_sub_le (P : ℕ) (Θ Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (B ε K : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hΘ : ∀ i x, ‖Θ i x‖ * (1 + ‖x‖) ^ P ≤ B) (hΨ : ∀ i x, ‖Ψ i x‖ * (1 + ‖x‖) ^ P ≤ B) (hd : ∀ i x, ‖Θ i x - Ψ i x‖ * (1 + ‖x‖) ^ P ≤ ε)
    (hK : ∀ x, ‖m x‖ ≤ K) (s : ℂ) (σ : ℝ) (hs : s.re = σ) (X : ι → Mx n 𝕜) :
    ‖ZIi Θ m s X - ZIi Ψ m s X‖ ≤ (Fintype.card ι * B ^ Fintype.card ι * ε * K) * ‖ZIi (InversePowerWeight P) (fun _ => 1) (σ : ℂ) X‖ := by
  unfold ZIi
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 : ‖∏ i, Θ i (X i) - ∏ i, Ψ i (X i)‖ ≤ (Fintype.card ι * B ^ Fintype.card ι * ε) * ‖∏ i, InversePowerWeight (ι := ι) P i (X i)‖ := by
    rw [prod_eq_prod_mul_pow_mul_prod_weight P Θ, prod_eq_prod_mul_pow_mul_prod_weight P Ψ, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := prod_diff (Finset.univ : Finset ι) (fun i => Θ i (X i) * (((1 + ‖X i‖) ^ P : ℝ) : ℂ)) (fun i => Ψ i (X i) * (((1 + ‖X i‖) ^ P : ℝ) : ℂ)) B ε hB hε
      (fun i => by rw [nrm_w]; exact hΘ i _) (fun i => by rw [nrm_w]; exact hΨ i _) (fun i => by rw [← sub_mul, nrm_w]; exact hd i _)
    simpa using this
  have h2 : ‖(if h : ∀ i, IsUnit (of (X i)) then m fun i => (h i).unit else 0)‖ ≤ K * ‖(if h : ∀ i, IsUnit (of (X i)) then (1 : ℂ) else 0)‖ := by
    by_cases h : ∀ i, IsUnit (of (X i))
    · simp only [h, implies_true, dite_true, norm_one, mul_one]; exact hK _
    · simp [h]
  have h3 : ‖∏ i, mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)‖ = ‖∏ i, mp (of (X i)).det ((σ : ℂ) - ((n : ℂ) + 1) / 2)‖ := by
    rw [norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mp_nrm, mp_nrm]
    simp [hs]
  rw [h3]
  have h4 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (∏ i, mp (of (X i)).det ((σ : ℂ) - ((n : ℂ) + 1) / 2)))
  refine h5.trans (le_of_eq ?_)
  simp only [dite_eq_ite]
  ring

theorem norm_zetaIntegral_sub_le (μ : Measure 𝕜) (P : ℕ) (Θ Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (B ε K : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hΘ : ∀ i x, ‖Θ i x‖ * (1 + ‖x‖) ^ P ≤ B) (hΨ : ∀ i x, ‖Ψ i x‖ * (1 + ‖x‖) ^ P ≤ B) (hd : ∀ i x, ‖Θ i x - Ψ i x‖ * (1 + ‖x‖) ^ P ≤ ε)
    (hK : ∀ x, ‖m x‖ ≤ K) (s : ℂ) (σ : ℝ) (hs : s.re = σ) (hW : Integrable (ZIi (InversePowerWeight P) (fun _ => 1) (σ : ℂ)) (Measure.pi fun _ : ι => muM μ n n))
    (iΘ : Integrable (ZIi Θ m s) (Measure.pi fun _ : ι => muM μ n n)) (iΨ : Integrable (ZIi Ψ m s) (Measure.pi fun _ : ι => muM μ n n)) :
    ‖ArchimedeanZetaIntegral₃ μ Θ m s - ArchimedeanZetaIntegral₃ μ Ψ m s‖ ≤ (Fintype.card ι * B ^ Fintype.card ι * ε * K) * ∫ X, ‖ZIi (InversePowerWeight P) (fun _ => 1) (σ : ℂ) X‖ ∂Measure.pi fun _ : ι => muM μ n n := by
  unfold ArchimedeanZetaIntegral₃
  rw [← integral_sub iΘ iΨ, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hW.norm.const_mul _) (Eventually.of_forall fun X => norm_zetaIntegrand_sub_le P Θ Ψ m B ε K hB hε hΘ hΨ hd hK s σ hs X)

end GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
