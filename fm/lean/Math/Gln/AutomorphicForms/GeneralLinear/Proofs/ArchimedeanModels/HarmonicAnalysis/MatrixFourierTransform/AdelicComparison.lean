import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.AdelicProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierAdelicComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff GeneralLinearForms.Proofs₂.FourierAdelicProduct

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.ArchimedeanFourierTransform → AdelicAnalysis.CongruenceIndicatorFourierTransform → LocalZetaFunction.BallIndicatorTransform → AdelicAnalysis.St_avg → LocalZetaFunction.TestFunctionBallDecomposition → AdelicFourierTransformOfProduct := by
  intro hbas hbox hpsi hln hftE hft hfvi havg htsd k _ _ _ n D P μ hD hμ
  have hb := hbas k
  have hψ := hpsi k
  have h0 : psi (0 : Ad k) = 1 := by simpa using hψ.2.2.2.1 0
  obtain ⟨c, hc0, hc⟩ := hft k (n * n)
  obtain ⟨c', hc'⟩ := hftE k (n * n)
  obtain ⟨d, hd1, hd2, hd3⟩ := exists_idele_with_components₂ hb D P (fun _ => 1) (fun _ _ => one_ne_zero)
  have hBp : ∀ u ∈ P, 0 < ((μ u) {x | ‖x‖ ≤ 1}).toReal := fun u _ => (hfvi k u n (μ u) D 1 0 0 (hμ u) hD one_ne_zero).1
  refine ⟨c * ∏ u ∈ P, ((((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n))⁻¹, d, mul_pos hc0 (Finset.prod_pos fun u hu => inv_pos.2 (pow_pos (hBp u hu) _)),
    by rw [hd1]; exact hD.1, hd2, fun u hu => by rw [hd3 u hu], fun b bCc bCs => ?_⟩
  have bC : Continuous b := bCc.continuous
  obtain ⟨hv'c, hv'd, -⟩ := hc' ℂ b bCc bCs (tE b) (fun u => rfl)
  refine ⟨hv'c, hv'd, ?_⟩
  obtain ⟨R, hR0⟩ := bCs.isCompact.isBounded.subset_closedBall (0 : Fin (n * n) → EE k)
  have hR : ∀ x : Fin (n * n) → EE k, b x ≠ 0 → ‖x‖ ≤ R := fun x hx => by
    simpa using hR0 (subset_tsupport _ hx)
  have h4 : ∀ (t : ∀ u : Pl k, u.adicCompletion k) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)), (∀ u ∈ P, t u ≠ 0) →
      Continuous (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) b) ∧ HasCompactSupport (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) b) ∧
      ∀ y, ft (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) b) y = ((c * ∏ u ∈ P, ((((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n))⁻¹ : ℝ) : ℂ) *
        AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u))) (tE b) fun i => (d⁻¹).val * y i := by
    intro t x₀ ht
    obtain ⟨M, hM0, hM1, hM2⟩ := exists_idele_with_components₂ hb 1 P t ht
    have hM0' : pinf M.val = 1 := by rw [hM0]; simp
    have hM2' : ∀ u ∉ P, pv u M.val = 1 := fun u hu => by rw [hM2 u hu]; simp
    have hce : ∀ i, pinf (ce P x₀ i) = 0 := fun i => pinf_sum_ev_eq_zero hb P _
    rw [SB_Bl_eq_ite hb P t x₀ ht M hM1 hM2']
    have C1 := cut_cont hb M (ce P x₀) b bC
    have C2 := cut_supp (hbox k) M (archimedeanComponent_inv_eq_one M hM0') (ce P x₀) hce b _ hR
    have C3 := fourier_ball_product_formula hb hψ.1 h0 (hln k) hfvi c hc b bC bCs D P μ hD hμ d (by rw [hd1]; exact hD.1) hd2 hd3 hBp t x₀ ht M hM0' hM1 hM2' hce
    exact ⟨C1, C2, C3⟩
  generalize c * ∏ u ∈ P, ((((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n))⁻¹ = c at h4 ⊢
  refine ind (A := fun u : Pl k => Mx n (u.adicCompletion k) → ℂ) P
    (fun Ψ => Continuous (AdelicProductTestFunction P Ψ b) ∧ HasCompactSupport (AdelicProductTestFunction P Ψ b) ∧
      ∀ y, ft (AdelicProductTestFunction P Ψ b) y = c * AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (tE b) fun i => (d⁻¹).val * y i)
    (fun u f => f ∈ TsF (u.adicCompletion k) n) (fun u f => ∃ t x₀, t ≠ 0 ∧ f = BallIndicator u t x₀) ?_ ?_
  · intro Ψ v hv hT hG
    obtain ⟨t, X, ht, hX⟩ := htsd k v n (Ψ v) hT
    have G := fun x₀ => hG (BallIndicator v t x₀) ⟨t, x₀, ht, rfl⟩
    have hS : (AdelicProductTestFunction P Ψ b) = fun x => ∑ x₀ ∈ X, Ψ v x₀ * AdelicProductTestFunction P (Function.update Ψ v (BallIndicator v t x₀)) b x :=
      funext (SB_eq_sum_update P Ψ _ v hv X (fun x₀ => Ψ v x₀) (fun x₀ => BallIndicator v t x₀) hX)
    have hF : ∀ y, LocalMatrixFourierTransform₂ v (μ v) (Ψ v) y = ∑ x₀ ∈ X, Ψ v x₀ * LocalMatrixFourierTransform₂ v (μ v) (BallIndicator v t x₀) y := fun y =>
      (congrArg (fun F => LocalMatrixFourierTransform₂ v (μ v) F y) (funext hX)).trans
        (localFourier_sum hb hψ.2.2.1 hψ.2.1 v (μ v) X (fun x₀ => Ψ v x₀) (fun x₀ => BallIndicator v t x₀) (fun x₀ _ => (hfvi k v n (μ v) D t x₀ 0 (hμ v) hD ht).2.1) y)
    rw [hS]
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (G i).1, hasCompactSupport_sum_mul _ _ _ fun i _ => (G i).2.1, fun y => ?_⟩
    rw [adelicFourier_sum hψ.2.2.1 (havg k _).haar X _ _ (fun i _ => (G i).1) (fun i _ => (G i).2.1) y,
      SB_eq_sum_update P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (tE b) v hv X (fun x₀ => Ψ v x₀) (fun x₀ => LocalMatrixFourierTransform₂ v (μ v) (BallIndicator v t x₀)) hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(G i).2.2 y, update_Fv_eq_Fv_update]
    ring
  · intro Ψ h
    choose! t x₀ ht hΨ using h
    have e1 := schwartzBruhat_congr₂ P Ψ (fun u => BallIndicator u (t u) (x₀ u)) b hΨ
    have e2 := schwartzBruhat_congr₂ P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (fun u => LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u))) (tE b) (fun u hu => by rw [hΨ u hu])
    rw [e1, e2]
    exact h4 t x₀ ht

end GeneralLinearForms.Proofs₂.FourierAdelicComparison
