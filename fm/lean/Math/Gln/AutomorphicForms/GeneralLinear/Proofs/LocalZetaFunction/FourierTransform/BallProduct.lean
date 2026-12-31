import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallProductFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.ArchimedeanFourierTransform → AdelicAnalysis.CongruenceIndicatorFourierTransform → GeneralLinearForms.LocalZetaFunction.BallIndicatorTransform → GeneralLinearForms.LocalZetaFunction.BumpTransformBallIndicators := by
  intro hbas hbox hpsi hln hftE hft hfvi k _ _ _ n ε b hB
  have hb := hbas k
  have hψ := hpsi k
  have h0 : psi (0 : Ad k) = 1 := by simpa using hψ.2.2.2.1 0
  obtain ⟨c, hc0, hc⟩ := hft k (n * n)
  obtain ⟨c', hc'⟩ := hftE k (n * n)
  have bcont : Continuous b := hB.1.continuous
  have bsupp : HasCompactSupport b := by
    refine HasCompactSupport.intro (isCompact_closedBall (GeneralLinearForms.MatrixZetaIntegrals.vec 1) ε) (fun x hx => ?_)
    by_contra h
    exact hx (mem_closedBall_iff_norm.mpr ((hB.2.2 x).2 h))
  have bCc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hB.1
  have bCs : HasCompactSupport (fun x => (b x : ℂ)) := bsupp.comp_left Complex.ofReal_zero
  have bC : Continuous (fun x => (b x : ℂ)) := Complex.continuous_ofReal.comp bcont
  obtain ⟨hv'c, hv'd, -⟩ := hc' ℂ (fun x => (b x : ℂ)) bCc bCs (fun u => ∫ x, conj (ee (x ⬝ᵥ u)) • (b x : ℂ)) (fun u => rfl)
  refine ⟨fun u => ∫ x, conj (ee (x ⬝ᵥ u)) • (b x : ℂ), hv'c, hv'd, fun D P μ hD hμ => ?_⟩
  obtain ⟨d, hd1, hd2, hd3⟩ := exists_idele_with_components₂ hb D P (fun _ => 1) (fun _ _ => one_ne_zero)
  have hBp : ∀ u ∈ P, 0 < ((μ u) {x | ‖x‖ ≤ 1}).toReal := fun u _ => (hfvi k u n (μ u) D 1 0 0 (hμ u) hD one_ne_zero).1
  refine ⟨c * ∏ u ∈ P, ((((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n))⁻¹, d, mul_pos hc0 (Finset.prod_pos fun u hu => inv_pos.2 (pow_pos (hBp u hu) _)),
    by rw [hd1]; exact hD.1, hd2, fun u hu => by rw [hd3 u hu], fun t x₀ ht => ?_⟩
  obtain ⟨M, hM0, hM1, hM2⟩ := exists_idele_with_components₂ hb 1 P t ht
  have hM0' : pinf M.val = 1 := by rw [hM0]; simp
  have hM2' : ∀ u ∉ P, pv u M.val = 1 := fun u hu => by rw [hM2 u hu]; simp
  have hce : ∀ i, pinf (ce P x₀ i) = 0 := fun i => pinf_sum_ev_eq_zero hb P _
  rw [SB_Bl_eq_ite hb P t x₀ ht M hM1 hM2']
  have hR : ∀ x : Fin (n * n) → EE k, (fun x => (b x : ℂ)) x ≠ 0 → ‖x‖ ≤ ε + ‖(GeneralLinearForms.MatrixZetaIntegrals.vec 1 : Fin (n * n) → EE k)‖ := by
    intro x hx
    have h1 := (hB.2.2 x).2 (fun h => hx (by show ((b x : ℝ) : ℂ) = 0; rw [h]; simp))
    calc ‖x‖ = ‖(x - GeneralLinearForms.MatrixZetaIntegrals.vec 1) + GeneralLinearForms.MatrixZetaIntegrals.vec 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have C1 := cut_cont hb M (ce P x₀) (fun x => (b x : ℂ)) bC
  have C2 := cut_supp (hbox k) M (archimedeanComponent_inv_eq_one M hM0') (ce P x₀) hce (fun x => (b x : ℂ)) _ hR
  have C3 := fourier_ball_product_formula hb hψ.1 h0 (hln k) hfvi c hc (fun x => (b x : ℂ)) bC bCs D P μ hD hμ d (by rw [hd1]; exact hD.1) hd2 hd3 hBp t x₀ ht M hM0' hM1 hM2' hce
  exact ⟨C1, C2, C3⟩

end GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
