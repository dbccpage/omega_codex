import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.Linearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierAdelicProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem schwartzBruhat_congr₂ (P : Finset (Pl k)) (Ψ Ψ' : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (h : ∀ u ∈ P, Ψ u = Ψ' u) :
    AdelicProductTestFunction P Ψ b = AdelicProductTestFunction P Ψ' b := by
  funext x
  unfold AdelicProductTestFunction
  rw [Finset.prod_congr rfl fun u hu => by rw [h u hu]]

theorem update_Fv_eq_Fv_update (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (v : Pl k) (f : Mx n (v.adicCompletion k) → ℂ) :
    Function.update (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) v (LocalMatrixFourierTransform₂ v (μ v) f) = fun u => LocalMatrixFourierTransform₂ u (μ u) (Function.update Ψ v f u) := by
  funext u
  by_cases h : u = v
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → GeneralLinearForms.LocalZetaFunction.TestFunctionBallDecomposition → GeneralLinearForms.LocalZetaFunction.BallIndicatorTransform → GeneralLinearForms.LocalZetaFunction.BumpTransformBallIndicators → GeneralLinearForms.LocalZetaFunction.SchwartzBruhatProductFourier := by
  intro hbas hpsi havg htsd hfvi hB1 k _ _ _ n ε b hB
  have hb := hbas k
  have hψ := hpsi k
  obtain ⟨b', h1, h2, h3⟩ := hB1 k n ε b hB
  refine ⟨b', h1, h2, fun D P μ hD hμ => ?_⟩
  obtain ⟨c, d, hc, hd1, hd2, hd3, h4⟩ := h3 D P μ hD hμ
  refine ⟨c, d, hc, hd1, hd2, hd3, ?_⟩
  refine ind (A := fun u : Pl k => Mx n (u.adicCompletion k) → ℂ) P
    (fun Ψ => Continuous (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) ∧ HasCompactSupport (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) ∧
      ∀ y, ft (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) y = c * AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) b' fun i => (d⁻¹).val * y i)
    (fun u f => f ∈ TsF (u.adicCompletion k) n) (fun u f => ∃ t x₀, t ≠ 0 ∧ f = BallIndicator u t x₀) ?_ ?_
  · intro Ψ v hv hT hG
    obtain ⟨t, X, ht, hX⟩ := htsd k v n (Ψ v) hT
    have G := fun x₀ => hG (BallIndicator v t x₀) ⟨t, x₀, ht, rfl⟩
    have hS : (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) = fun x => ∑ x₀ ∈ X, Ψ v x₀ * AdelicProductTestFunction P (Function.update Ψ v (BallIndicator v t x₀)) (fun x => (b x : ℂ)) x :=
      funext (SB_eq_sum_update P Ψ _ v hv X (fun x₀ => Ψ v x₀) (fun x₀ => BallIndicator v t x₀) hX)
    have hF : ∀ y, LocalMatrixFourierTransform₂ v (μ v) (Ψ v) y = ∑ x₀ ∈ X, Ψ v x₀ * LocalMatrixFourierTransform₂ v (μ v) (BallIndicator v t x₀) y := fun y =>
      (congrArg (fun F => LocalMatrixFourierTransform₂ v (μ v) F y) (funext hX)).trans
        (localFourier_sum hb hψ.2.2.1 hψ.2.1 v (μ v) X (fun x₀ => Ψ v x₀) (fun x₀ => BallIndicator v t x₀) (fun x₀ _ => (hfvi k v n (μ v) D t x₀ 0 (hμ v) hD ht).2.1) y)
    rw [hS]
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (G i).1, hasCompactSupport_sum_mul _ _ _ fun i _ => (G i).2.1, fun y => ?_⟩
    rw [adelicFourier_sum hψ.2.2.1 (havg k _).haar X _ _ (fun i _ => (G i).1) (fun i _ => (G i).2.1) y,
      SB_eq_sum_update P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) b' v hv X (fun x₀ => Ψ v x₀) (fun x₀ => LocalMatrixFourierTransform₂ v (μ v) (BallIndicator v t x₀)) hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(G i).2.2 y, update_Fv_eq_Fv_update]
    ring
  · intro Ψ h
    choose! t x₀ ht hΨ using h
    have e1 := schwartzBruhat_congr₂ P Ψ (fun u => BallIndicator u (t u) (x₀ u)) (fun x => (b x : ℂ)) hΨ
    have e2 := schwartzBruhat_congr₂ P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (fun u => LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u))) b' (fun u hu => by rw [hΨ u hu])
    rw [e1, e2]
    exact h4 t x₀ ht

end GeneralLinearForms.Proofs₂.FourierAdelicProduct
