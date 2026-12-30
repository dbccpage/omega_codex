import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.ChangeOfVariables

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothingBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U uv vl mulL mulL_apply)

variable {n : ℕ}

theorem int_ind (c R : ℝ) : Integrable (fun x : V n => c * Set.indicator (Metric.closedBall (0 : V n) R) (fun _ => (1 : ℝ)) x)
    (muM (volume : Measure ℝ) n n) :=
  (((continuous_const (y := (1 : ℝ))).continuousOn.integrableOn_compact (isCompact_closedBall (0 : V n) R)).integrable_indicator
    measurableSet_closedBall).const_mul c

theorem main : ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.St_r2 → ConverseTheoremPreliminaries.InducedDerivativeBounds → St_lcR → St_lin → St_ext → DifferentiationUnderIntegralGL → ConvolutionDerivativeBound := by
  intro h1 h2 _ hlc hlin hext hdui n c β N hbd hβ hβs
  have hm : Mod (fun i => realQuasiCharacter₂ (c i)) := ((hext n c).1 hbd).1
  have hl := fun g => ((hlin ℝ volume OO PolynomialGaussianFunctions hlc.2).2 n n).2.2.1 g
  have hG := good_k0 hβ hβs
  choose M R hM hb1 using fun w : List (Fin n × Fin n) => bd h2 hm (good_iteratedKernelDerivative hG w).cpt 1
  have hfin : {w : List (Fin n × Fin n) | w.length ≤ N}.Finite := List.finite_length_le _ N
  refine ⟨∑ w ∈ hfin.toFinset, M w * (muM (volume : Measure ℝ) n n).real (Metric.closedBall (0 : V n) (R w)),
    fun f hf f' B hcv hB w hw o ho => ?_⟩
  have hfc : Continuous f := (h1 n f hf.2).1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] le_rfl 1 tinv_real_one)
  have e1 : f' = fun h => ∫ x, kc (cf f x) (k0 β) x h ∂muM (volume : Measure ℝ) n n := funext fun h => by
    rw [hcv h]; exact cov hl hβ hβs hfc h
  have key := hdui n (V n) (muM (volume : Measure ℝ) n n) (fun x => kc (cf f x) (k0 β) x) (fun x => smo_kc_of_good _ hG x)
    (fun w g => by
      simp only [wd_kc_eq_kc_kw _ hG]
      exact (measurable_kc_cf hfc (good_iteratedKernelDerivative hG w).cpt.1 g).aestronglyMeasurable)
    (fun w C => by
      obtain ⟨M', R', -, hb⟩ := bd h2 hm (good_iteratedKernelDerivative hG w).cpt C
      refine ⟨_, int_ind (M' * B) R', fun x g hg => ?_⟩
      rw [wd_kc_eq_kc_kw _ hG]
      exact hb f hf.1 B hB x g hg)
  rw [e1, key.2 w o]
  simp only [wd_kc_eq_kc_kw _ hG]
  calc ‖∫ x, kc (cf f x) (kw w (k0 β)) x o ∂muM (volume : Measure ℝ) n n‖
      ≤ ∫ x, M w * B * Set.indicator (Metric.closedBall (0 : V n) (R w)) (fun _ => (1 : ℝ)) x ∂muM (volume : Measure ℝ) n n :=
        norm_integral_le_of_norm_le (int_ind _ _) (Eventually.of_forall fun x => hb1 w f hf.1 B hB x o ((h2 n).2.1 o ho))
    _ = M w * (muM (volume : Measure ℝ) n n).real (Metric.closedBall (0 : V n) (R w)) * B := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact Finset.single_le_sum (f := fun w => M w * (muM (volume : Measure ℝ) n n).real (Metric.closedBall (0 : V n) (R w)))
          (fun w _ => mul_nonneg (hM w) measureReal_nonneg) (hfin.mem_toFinset.2 hw)

end GeneralLinearForms.GodementJacquet.SmoothingBound
