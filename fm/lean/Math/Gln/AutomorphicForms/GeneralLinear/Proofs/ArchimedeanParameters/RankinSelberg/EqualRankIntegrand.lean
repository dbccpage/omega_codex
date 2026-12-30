import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankEulerFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem zeI_fun (hm : St_mat) (W W' : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℂ) (s : ℂ) :
    (fun x => ArchimedeanWhittaker.archZetaIntegrand le_rfl W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) = fun x => W x * W' x * Φ (ArchimedeanWhittaker.lastRow₃ x) * ArchimedeanWhittaker.mp x.val.det (s - ((0 : ℝ) : ℂ)) := by
  funext x
  unfold ArchimedeanWhittaker.archZetaIntegrand
  rw [(hm _ n).reductionTheoryField1.1, sub_self, zero_div, Complex.ofReal_zero]
  ring

theorem last_row_continuous : Continuous (ArchimedeanWhittaker.lastRow₃ : GL (Fin n) 𝕜 → Fin n → 𝕜) := by
  unfold ArchimedeanWhittaker.lastRow₃
  refine continuous_pi fun b => continuous_finset_sum _ fun a _ => ?_
  split_ifs
  · exact Continuous.matrix_elem Units.continuous_val a b
  · exact continuous_const

theorem value [AdeleTopologyProperties k] (hm : St_mat) (hc : AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k 𝕜 ι) (Φ : ι → (Fin n → 𝕜) → ℂ) (w v v' : AdelicBoundedContinuous k n) (P : (Fin n → Ad k) → Prop)
    (κ κ' : G k n → ℂ) (W W' : ι → GL (Fin n) 𝕜 → ℂ) (hF : WhittakerFactorsAtInfinity A 1 v κ W) (hF' : WhittakerFactorsAtInfinity A (-1) v' κ' W') (x : GL (Fin n) (EE k)) (z : G k n)
    (hz : z ∈ Om' (fun g => cutoffCoefficient le_rfl w (fun _ => 1) P 0 g * co (-1) 0 v' g) (fun x => co 1 0 v (up le_rfl (jE x)) * co (-1) 0 v' (jE x))) :
    cutoffCoefficient le_rfl w (rr A Φ) P 0 (jE x * z) * co (-1) 0 v' (jE x * z) =
      κ 1 * κ' 1 * ∏ i, W i (A.gI i x) * W' i (A.gI i x) * Φ i (ArchimedeanWhittaker.lastRow₃ (A.gI i x)) := by
  have h1 := hF.2 1 x (map_one _)
  have h2 := hF'.2 1 x (map_one _)
  rw [one_mul] at h1 h2
  simp only [Int.cast_one, Int.cast_neg] at h1 h2
  have h3 := hz.2.2 x
  beta_reduce at h3
  rw [(hm _ n).reductionTheoryField1.1, h1, h2] at h3
  have h4 : pinf ∘ lastRow₄ (jE x * z) = lastRow₄ x := by
    rw [← RankinSelbergWhittakerCutoff.lastRow_infiniteComponent (hm _ n), map_mul, (hc.jE x).1, hz.1, mul_one]
  rw [aW_eq_mul_aW_one, h4, rr_lrow_eq_prod, mul_assoc, h3, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
