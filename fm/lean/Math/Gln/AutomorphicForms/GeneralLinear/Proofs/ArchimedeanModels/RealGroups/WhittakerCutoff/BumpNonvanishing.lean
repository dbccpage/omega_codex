import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.NormLeftMultiplication

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one Bn_bn_self groupNorm_continuous groupIntegrable_mono)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma exists_norm_sub_apply_one_le_of_continuous (V : GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : GL (Fin n) 𝕜, (∀ i j, ‖(x.val - 1) i j‖ ≤ ε) → ‖V x - V 1‖ ≤ δ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have h1 : {x | ‖V x - V 1‖ < δ} ∈ 𝓝 (1 : GL (Fin n) 𝕜) := by
    have : Tendsto (fun x => ‖V x - V 1‖) (𝓝 1) (𝓝 ‖V 1 - V 1‖) := ((hV.sub continuous_const).norm).tendsto 1
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  rw [(GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.emb (K := 𝕜) (n := n)).isInducing.nhds_eq_comap, mem_comap] at h1
  obtain ⟨t, ht, hs⟩ := h1
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ρ / 2, by positivity, fun x hx => ?_⟩
  have : x ∈ {x | ‖V x - V 1‖ < δ} := by
    apply hs
    apply hb
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ?_ (half_lt_self hρ)
    refine (dist_pi_le_iff (by positivity)).2 fun i => (dist_pi_le_iff (by positivity)).2 fun j => ?_
    rw [dist_eq_norm]
    exact hx i j
  exact le_of_lt this

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma c0_ne (hg : ArchimedeanWhittakerIntegrals.St_hg) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (V : GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (h1 : V 1 ≠ 0)
    (β : GL (Fin n) 𝕜 → ℝ) (hm : Measurable β) (h0 : ∀ x, 0 ≤ β x) (hn : ∀ x, β x ≠ 0 → ‖V x - V 1‖ ≤ ‖V 1‖ / 2)
    (hi : IGc μ (fun x => (β x : ℂ))) (hI : GeneralLinearIntegral μ (fun x => (β x : ℂ)) = 1) : GeneralLinearIntegral μ (fun x => V x * β x) ≠ 0 := by
  obtain ⟨ν, i1, i2, i3, h⟩ := hg 𝕜 μ hμ n
  rw [(h _).1] at hi
  rw [(h _).2] at hI ⊢
  have hb : ∀ x, ‖(V x - V 1) * β x‖ ≤ ‖V 1‖ / 2 * ‖(β x : ℂ)‖ := fun x => by
    rw [norm_mul]
    by_cases hx : β x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (hn x hx) (norm_nonneg _)
  have j1 : Integrable (fun x => (V x - V 1) * β x) ν :=
    (hi.norm.const_mul (‖V 1‖ / 2)).mono' (((hV.sub continuous_const).measurable.mul
      (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable) (Eventually.of_forall hb)
  have j2 : ∫ x, ‖(β x : ℂ)‖ ∂ν = 1 := by
    have e : ∀ x, ‖(β x : ℂ)‖ = β x := fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 x)]
    simp only [e]
    have t : ((∫ x, β x ∂ν : ℝ) : ℂ) = 1 := by
      rw [← hI]; exact (integral_ofReal (μ := ν) (𝕜 := ℂ) (f := β)).symm
    exact_mod_cast t
  have j3 : ∫ x, V x * β x ∂ν = ∫ x, (V x - V 1) * β x ∂ν + V 1 := by
    have : (fun x => V x * (β x : ℂ)) = fun x => (V x - V 1) * β x + V 1 * β x := by funext x; ring
    rw [this, integral_add j1 (hi.const_mul _), integral_const_mul, hI, mul_one]
  have j4 : ‖∫ x, (V x - V 1) * β x ∂ν‖ ≤ ‖V 1‖ / 2 := by
    refine (norm_integral_le_of_norm_le (hi.norm.const_mul (‖V 1‖ / 2)) (Eventually.of_forall hb)).trans ?_
    rw [integral_const_mul, j2, mul_one]
  intro hz
  rw [j3] at hz
  have : V 1 = -∫ x, (V x - V 1) * β x ∂ν := by linear_combination hz
  have h5 : ‖V 1‖ ≤ ‖V 1‖ / 2 := by
    conv_lhs => rw [this, norm_neg]
    exact j4
  have := norm_pos_iff.2 h1
  linarith

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
