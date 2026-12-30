import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.EpsilonFactors₂ (eul')

namespace Fourier
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n : ℕ} (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] {D : (Ad K)ˣ}

theorem psi_local_zero (hD : IsDif D) : psi (ev v (0 : v.adicCompletion K)) = 1 := (EpsilonFactors₂.Loc.chr (v := v) hD).one 0 (by simp)

theorem psi_neg (hD : IsDif D) (x : v.adicCompletion K) : conj (psi (ev v (-x))) = psi (ev v x) := by
  have χ := EpsilonFactors₂.Loc.chr (v := v) hD
  rw [← inv_eq_conj ((adelic_analysis_additive_character K).2.1 _)]
  exact inv_eq_of_mul_eq_one_right ((χ.add _ _).symm.trans (χ.one _ (by simp)))

theorem vol (hD : IsDif D) {u : v.adicCompletion K} (hu : u ≠ 0) (x₀ : Mx n (v.adicCompletion K)) : ∫ x, BallIndicator v u x₀ x ∂muM μ n n = ballVolume μ n ‖u‖ := by
  have := (s_LocalZetaFunction_ballIndicatorTransform K v n μ D u x₀ 0 inferInstance hD hu).2.2
  simpa [LocalMatrixFourierTransform₂, psi_local_zero hD, ballVolume, Measure.real] using this

theorem fb0 (hD : IsDif D) (Φ : Mx n (v.adicCompletion K) → ℂ) : ConjTransposeFourierTransform v μ Φ 0 = conj (∫ x, Φ x ∂muM μ n n) := by simp [ConjTransposeFourierTransform, LocalMatrixFourierTransform₂, psi_local_zero hD]

theorem one {t : v.adicCompletion K} (h1 : ‖t‖ < 1) (x : Mx n (v.adicCompletion K)) :
    ex0 (fun _ => (1 : ℂ)) x * restrictToDetValuation 0 (BallIndicator v t (of.symm 1)) x = BallIndicator v t (of.symm 1) x := by
  by_cases hx : ‖x - of.symm 1‖ ≤ ‖t‖
  · obtain ⟨κ, hκ, hv⟩ := Proofs₂.CongruenceIndicator₂.exists_mem_congruenceSubgroup_val_eq (adelic_analysis_basis_statement K) v t h1 (of x) fun a b =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg t)).1 ((pi_norm_le_iff_of_nonneg (norm_nonneg t)).1 hx a) b
    have hu : IsUnit (of x) := hv ▸ κ.isUnit
    have e2 : Valued.v (of x).det = 1 := by rw [← hv]; exact Proofs₂.CongruenceIndicator₂.valued_det_eq_one_of_mem_maximalCompact₃ v κ hκ.1
    simp [ex0, hu, restrictToDetValuation, e2]
  · simp only [restrictToDetValuation, BallIndicator, if_neg hx]; simp
end Fourier
open GeneralLinearForms.GodementJacquetLocalFactors.Fourier

theorem s_fourier (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_fourier K := by
  intro v μ _ n D t hD ht h1
  have χ := EpsilonFactors₂.Loc.chr (v := v) hD
  obtain ⟨-, -, V, -, hV⟩ := congruence_indicator_is_test_function K v n μ t ht h1
  obtain ⟨-, c₁, c₂, -, -, e₁, e₂⟩ := s_LocalZetaFunction_St_loc2 K v n μ t _ χ ht h1
  have eV : (V : ℂ) = ballVolume μ n ‖t‖ := by
    have := hV _ (MonoidHom.id _) (fun _ => 1) (fun _ _ _ => rfl) 0 1
    rw [if_pos rfl, mul_one] at this
    rw [← this, ← vol μ hD ht (of.symm 1)]
    exact integral_congr_ae (.of_forall (one h1))
  have R0 : 0 ≤ ‖pv v D.val‖ / ‖t‖ := by positivity
  have ec₁ : (c₁ : ℂ) = ballVolume μ n ‖t‖ := by
    have := congrFun e₁ 0
    rw [fb0 μ hD, show (∫ x, (if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) ∂muM μ n n) = _ from vol μ hD ht (of.symm 1), conj_ofReal] at this
    simpa [TruncatedTraceCharacter₂, R0, psi_local_zero hD] using this.symm
  have ec₂ : (c₂ : ℂ) = ballVolume μ n (‖pv v D.val‖ / ‖t‖) := by
    have := congrFun e₂ (of.symm 1)
    rw [if_pos (by simp)] at this
    rw [← this, ← conj_ofReal, ← norm_div, ← vol μ hD (div_ne_zero (D.isUnit.map (pv v)).ne_zero ht) 0, ConjTransposeFourierTransform, LocalMatrixFourierTransform₂]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : ∑ a, ∑ b, x a b * (of.symm (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K))) b a = (of x).trace := by
      simp [trace, one_apply]
    simp only [this, TruncatedTraceCharacter₂, BallIndicator, sub_zero]
    split_ifs
    · rw [mul_conj, normSq_eq_norm_sq, (adelic_analysis_additive_character K).2.1]; simp
    · simp
  refine ⟨fun H _ j φ hφ e g => eV ▸ hV H j φ hφ e g, ec₁ ▸ e₁, ec₂ ▸ e₂, fun Φ y => ?_⟩
  rw [ConjTransposeFourierTransform, conj_conj, LocalMatrixFourierTransform₂, transform]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : ∑ a, ∑ b, x a b * (-y) b a = -(of x * of y).trace := by simp [trace, mul_apply]
  simp only [this, psi_neg hD]

end GeneralLinearForms.GodementJacquetLocalFactors
