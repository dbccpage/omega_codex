import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIteratedConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

theorem main : ArchimedeanWhittakerIntegrals.St_hg → KernelProductAsIntegralAtInfinity := by
  intro hg k _ _ _ 𝕜 _ _ _ μ ι _ A n lam hμ hlam
  obtain ⟨ν, hν, -, -, hI⟩ := hg 𝕜 μ hμ n
  obtain ⟨m, σ, hσ⟩ := ex_sig ι
  have hL : (lam.map (EnumeratedPlaceEquiv (n := n) A σ)).IsHaarMeasure :=
    MulEquiv.isHaarMeasure_map lam (EnumeratedPlaceEquiv A σ) (cont_Ps A σ) (cont_Th A σ)
  obtain ⟨c0, hpi⟩ : ∃ c0 : NNReal, (Measure.pi fun _ : Fin m => ν) = c0 • lam.map (EnumeratedPlaceEquiv (n := n) A σ) :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul (Measure.pi fun _ : Fin m => ν) (lam.map (EnumeratedPlaceEquiv (n := n) A σ))⟩
  refine ⟨((c0 : ℝ) : ℂ), ?_⟩
  intro F h hF hh g
  have hT : (fun (i : ι) (w : G k n → ℂ) => cJ μ A i (F i) w) =
      fun i w g => ∫ x, F i x * w (g * jA A i x) ∂ν := by
    funext i w g
    exact (hI _).2
  unfold complexKernelOperatorProd
  rw [hσ, hT, iter ν (fun i => GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i) (fun i => (cpt_F (hF i)).1) (fun i => (cpt_F (hF i)).2) hh m σ g,
    hpi, integral_smul_nnreal_measure,
    integral_map (cont_Ps A σ).aemeasurable
      (continuous_iteratedIntegrand (fun i => GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i) (fun i => (cpt_F (hF i)).1) hh σ g).aestronglyMeasurable]
  rw [NNReal.smul_def, Complex.real_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show IteratedIntegrand _ F h σ g (EnumeratedPlaceEquiv A σ x) = _
  unfold IteratedIntegrand
  rw [prod_jA_eq_jE_Th]
  have e1 : EnumeratedPlaceProduct A σ (EnumeratedPlaceEquiv A σ x) = x := (EnumeratedPlaceEquiv A σ).symm_apply_apply x
  rw [e1]
  congr 1
  exact Equiv.prod_comp σ fun i => F i (A.gI i x)

end GeneralLinearForms.Proofs₂.AdelicIteratedConvolution
