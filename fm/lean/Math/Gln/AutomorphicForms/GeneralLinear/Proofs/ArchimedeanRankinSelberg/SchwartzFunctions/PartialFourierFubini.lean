import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.Decay
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.Inversion

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]

theorem mp_curry (μ : Measure 𝕜) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) 𝕜) (Measure.pi fun _ : Fin a × Fin b => μ) (muM μ a b) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) 𝕜).symm (muM μ a b) (Measure.pi fun _ : Fin a × Fin b => μ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have : (MeasurableEquiv.curry (Fin a) (Fin b) 𝕜).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext v; simp [MeasurableEquiv.coe_curry_symm, Prod.forall]
    rw [this, muM, Measure.pi_pi]; simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact h.symm _

theorem main : ArchimedeanWhittakerIntegrals.St_rc → PartialFourierRapidDecay := by
  intro hrc 𝕜 _ _ _ μ hSD i l X
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hμ := hSD.1
  let c : (Fin i × Fin i → 𝕜) ≃L[ℝ] Mx i 𝕜 := (LinearEquiv.curry ℝ 𝕜 (Fin i) (Fin i)).toContinuousLinearEquiv
  let Ψ : 𝓢((Fin i × Fin i → 𝕜) × Mx l 𝕜, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (c.prodCongr (ContinuousLinearEquiv.refl ℝ (Mx l 𝕜))) X
  obtain ⟨hc, hd⟩ := GeneralLinearForms.Proofs₂.PartialFourierDecay.main hrc (GeneralLinearForms.Proofs₂.ArchimedeanFourierInversion.main hrc) 𝕜 μ hSD (Fin i × Fin i) (Mx l 𝕜) Ψ
  let tw : Mx i 𝕜 → (Fin i × Fin i → 𝕜) := fun p q => p q.2 q.1
  have key : ∀ p, FirstBlockFourierTransform μ X p = ∫ z, Ψ (z, p.2) * ek (∑ q, z q * tw p.1 q) ∂Measure.pi fun _ => μ := by
    intro p
    unfold FirstBlockFourierTransform MatrixFourierTransform₂
    rw [← (mp_curry μ i i).integral_comp']
    congr 1; funext z
    show X (Function.curry z, p.2) * _ = X (Function.curry z, p.2) * _
    congr 2
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; rfl
  have htw : Continuous tw := continuous_pi fun q => (continuous_apply_apply q.2 q.1)
  have hn : ∀ p : Mx i 𝕜, ‖p‖ ≤ ‖tw p‖ := fun p =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => norm_le_pi_norm (tw p) (b, a)
  refine ⟨?_, fun N => ?_⟩
  · have : FirstBlockFourierTransform μ X = fun p => ∫ z, Ψ (z, p.2) * ek (∑ q, z q * tw p.1 q) ∂Measure.pi fun _ => μ := funext key
    rw [this]
    exact hc.comp ((htw.comp continuous_fst).prodMk continuous_snd)
  · obtain ⟨C, hC⟩ := hd N
    refine ⟨C, fun x => le_trans ?_ (hC (tw x.1) x.2)⟩
    rw [key]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (norm_nonneg _)
    have : ‖x‖ ≤ ‖x.1‖ + ‖x.2‖ := max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith [hn x.1]

end GeneralLinearForms.Proofs₂.PartialFourierFubini
