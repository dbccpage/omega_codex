import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.LeviIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

instance sigmaFinite_matrixMeasure (μ : Measure K) [SigmaFinite μ] (n l : ℕ) : SigmaFinite (muM μ n l) := by
  unfold muM; infer_instance

theorem fubini_integral_parabolic_eq_sum_iterated (μ : Measure K) [SigmaFinite μ] {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (Φ : GL (Fin (i + l)) K → ℂ)
    (hinv : ∀ (u : Blk (i + l) i → K) x, Φ (uni u * x) = Φ x) (Ψ0 : Mx (i + l) K → ℂ) (s : ℂ)
    (hF : Integrable (fun p => zf Φ Ψ0 s (blockTripleMatrix p)) (PP μ i l))
    (N : ℕ) (A : Fin N → Mx i K → ℂ) (D : Fin N → Mx l K → ℂ)
    (hblk : ∀ a d, ∫ y, Ψ0 (bm a y d) ∂muM μ i l = ∑ m, A m a * D m d)
    (hT : ∀ m, Integrable (fun z : Mx i K × Mx l K => ((‖(of z.2).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s z.1 z.2 * (A m z.1 * D m z.2))
      ((muM μ i i).prod (muM μ l l))) :
    ∫ p, zf Φ Ψ0 s (blockTripleMatrix p) ∂PP μ i l =
      ∑ m, ∫ d, ∫ a, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A m a * D m d) ∂muM μ i i ∂muM μ l l := by
  set ρ : BlockTriple i l K → ℝ≥0∞ := fun x => ENNReal.ofReal (‖(of x.2.2).det‖ ^ i) with hρdef
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp ((meas_det.comp (measurable_snd.comp measurable_snd)).pow_const i)
  have hlt : ∀ᵐ x ∂((muM μ i i).prod ((muM μ i l).prod (muM μ l l))), ρ x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e1 : ∫ p, zf Φ Ψ0 s (blockTripleMatrix p) ∂PP μ i l =
      ∫ p, (ρ p).toReal • zf Φ Ψ0 s (blockTripleMatrix p) ∂((muM μ i i).prod ((muM μ i l).prod (muM μ l l))) :=
    integral_withDensity_eq_integral_toReal_smul hρ hlt _
  have hG : Integrable (fun p => (ρ p).toReal • zf Φ Ψ0 s (blockTripleMatrix p)) ((muM μ i i).prod ((muM μ i l).prod (muM μ l l))) :=
    (integrable_withDensity_iff_integrable_smul' hρ hlt).1 hF
  rw [e1, integral_prod _ hG]
  have hin : ∀ᵐ a ∂muM μ i i, ∫ yd, (ρ (a, yd)).toReal • zf Φ Ψ0 s (blockTripleMatrix (a, yd)) ∂((muM μ i l).prod (muM μ l l)) =
      ∫ d, ∑ m, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A m a * D m d) ∂muM μ l l := by
    filter_upwards [hG.prod_right_ae] with a ha
    rw [integral_prod_symm _ ha]
    refine integral_congr_ae (Eventually.of_forall fun d => ?_)
    dsimp only
    have e2 : ∀ y, (ρ (a, (y, d))).toReal • zf Φ Ψ0 s (blockTripleMatrix (a, (y, d))) =
        (((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d) * Ψ0 (bm a y d) := by
      intro y
      rw [hρdef]
      dsimp only [blockTripleMatrix]
      rw [pw hbl Φ hinv Ψ0 s a y d, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_assoc]
      rfl
    simp_rw [e2]
    rw [integral_const_mul, hblk, Finset.mul_sum]
  rw [integral_congr_ae hin]
  have hin2 : ∀ᵐ a ∂muM μ i i, ∫ d, ∑ m, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A m a * D m d) ∂muM μ l l =
      ∑ m, ∫ d, ((‖(of d).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s a d * (A m a * D m d) ∂muM μ l l := by
    filter_upwards [ae_all_iff.2 fun m => (hT m).prod_right_ae] with a ha
    exact integral_finsetSum _ fun m _ => ha m
  rw [integral_congr_ae hin2, integral_finsetSum _ fun m _ => (hT m).integral_prod_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_prod _ (hT m), integral_prod_symm _ (hT m)]

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
