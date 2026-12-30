import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.RightIntegrand

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma ae_prod_prod_unitary_fst_fst (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) :
    ∀ᵐ q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))), IsUnitaryGL q.1.1 := by
  have := hν.1
  have := RightTriangularIntegral.sfM μ r (n - r - 1)
  have h1 : ∀ᵐ p : GL (Fin r) 𝕜 × (Fin r → 𝕜) ∂ν.prod (Measure.pi fun _ => μ), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  exact Measure.quasiMeasurePreserving_fst.ae h1

lemma IN_eq (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ)
    (hT : Integrable (T W W' k) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))) :
    UnipotentQuotientIntegral₄ μ ν (fun h => archDualZetaIntegrand μ W W' 0 h * k (dt h)) = ∫ q, T W W' k q ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) := by
  have := hν.1
  have := RightTriangularIntegral.sfM μ r (n - r - 1)
  unfold UnipotentQuotientIntegral₄
  simp only [inI_int]
  rw [integral_prod _ hT, integral_prod _ hT.integral_prod_left]

lemma hol (hint : JacquetFunctionals.St_hint) (hcl : IsClosed {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (W' : ℂ → GL (Fin r) 𝕜 → ℂ) (k : ℂ → 𝕜ˣ → ℂ)
    (z₀ : ℂ) (hW : Continuous W) (hW' : ∀ z, Continuous (W' z)) (hk : ∀ z, Continuous (k z))
    (h1 : ∀ x, Differentiable ℂ (fun z => W' z x)) (h2 : ∀ t, Differentiable ℂ (fun z => k z t))
    (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ) (hG : Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))))
    (hb : ∀ z ∈ Metric.ball z₀ 1, ∀ q, IsUnitaryGL q.1.1 → ‖T W (W' z) (k z) q‖ ≤ G q) :
    DifferentiableAt ℂ (fun z => UnipotentQuotientIntegral₄ μ ν (fun h => archDualZetaIntegrand μ W (W' z) 0 h * k z (dt h))) z₀ := by
  have hS : MeasurableSet {q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) | IsUnitaryGL q.1.1} :=
    (measurable_fst.comp measurable_fst) hcl.measurableSet
  have d := hint _ ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) (fun q z => if IsUnitaryGL q.1.1 then T W (W' z) (k z) q else 0) (fun q => ‖G q‖) z₀ 1 one_pos hG.norm
    (fun z _ => (Measurable.ite hS (T_meas W (W' z) (k z) hW (hW' z) (hk z)) measurable_const).aestronglyMeasurable)
    (fun q => by
      by_cases h : IsUnitaryGL q.1.1
      · simp only [if_pos h]; exact T_diff W W' k _ (fun x => (h1 x).differentiableOn) (fun t => (h2 t).differentiableOn) q
      · simp only [if_neg h]; exact differentiableOn_const _)
    (fun q z hz => by
      by_cases h : IsUnitaryGL q.1.1
      · simp only [if_pos h]; exact (hb z hz q h).trans (le_abs_self _)
      · simp only [if_neg h, norm_zero]; exact norm_nonneg _)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
  have hT : Integrable (T W (W' z) (k z)) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) :=
    hG.mono' (T_meas W (W' z) (k z) hW (hW' z) (hk z)).aestronglyMeasurable ((ae_prod_prod_unitary_fst_fst μ ν hν).mono fun q hq => hb z hz q hq)
  rw [IN_eq μ ν hν W (W' z) (k z) hT]
  exact integral_congr_ae ((ae_prod_prod_unitary_fst_fst μ ν hν).mono fun q hq => by simp only [if_pos hq])

end GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
