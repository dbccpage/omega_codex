import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.CompactSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fourier_ball_product_formula [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hψ : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (h0 : psi (0 : Ad k) = 1) (hl : IdeleLogNormProperties k) (hfvi : GeneralLinearForms.LocalZetaFunction.BallIndicatorTransform) (c : ℝ)
    (hc : ∀ (D M : (Ad k)ˣ) (e y : Fin (n * n) → Ad k) (f : (Fin (n * n) → EE k) → ℂ), IsDif D →
      pinf M.val = 1 → (∀ i, pinf (e i) = 0) → Continuous f → HasCompactSupport f →
      ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
        c * Real.exp ((n * n : ℕ) * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0)
    (f : (Fin (n * n) → EE k) → ℂ) (bC : Continuous f) (bCs : HasCompactSupport f) (D : (Ad k)ˣ) (P : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k))
    (hD : IsDif D) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (d : (Ad k)ˣ) (hd1 : pinf d.val = 1) (hd2 : ∀ u ∈ P, pv u d.val = 1) (hd3 : ∀ u ∉ P, pv u d.val = pv u D.val)
    (hBp : ∀ u ∈ P, 0 < ((μ u) {x | ‖x‖ ≤ 1}).toReal)
    (t : ∀ u : Pl k, u.adicCompletion k) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)) (ht : ∀ u ∈ P, t u ≠ 0)
    (M : (Ad k)ˣ) (hM0' : pinf M.val = 1) (hM1 : ∀ u ∈ P, pv u M.val = t u) (hM2' : ∀ u ∉ P, pv u M.val = 1) (hce : ∀ i, pinf (ce P x₀ i) = 0) (y : Fin (n * n) → Ad k) :
    ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - ce P x₀ i)) then f (pinf ∘ x) else 0) y =
      ((c * ∏ u ∈ P, ((((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n))⁻¹ : ℝ) : ℂ) * AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u))) (fun u => ∫ x, conj (ee (x ⬝ᵥ u)) • f x) fun i => (d⁻¹).val * y i := by
  rw [hc D M (ce P x₀) y _ hD hM0' hce bC bCs]
  have hdi := dual_iff P t M D d hM1 hM2' hd3 y
  have hp : (pinf ∘ fun i => (d⁻¹).val * y i) = pinf ∘ y := by
    funext i
    show pinf ((d⁻¹).val * y i) = pinf (y i)
    rw [map_mul, archimedeanComponent_inv_eq_one d hd1, one_mul]
  have hmv : ∀ u ∈ P, mv u (fun i => (d⁻¹).val * y i) = mv (n := n) u y := by
    intro u hu
    funext a b'
    show pv u ((d⁻¹).val * y _) = pv u (y _)
    rw [map_mul, localComponent_units_inv, hd2 u hu, inv_one, one_mul]
  have R1 : ∏ u ∈ P, LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u)) (mv u fun i => (d⁻¹).val * y i) =
      if ∀ u ∈ P, ∀ a b, ‖t u * mv u y a b‖ ≤ ‖pv u D.val‖ then
        ∏ u ∈ P, ((((‖t u‖ * ((μ u) {x | ‖x‖ ≤ 1}).toReal) ^ (n * n) : ℝ) : ℂ) * conj (psi (ev u (∑ a, ∑ b, x₀ u a b * mv u y a b)))) else 0 := by
    rw [← Finset.prod_ite_zero]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [hmv u hu, (hfvi k u n (μ u) D (t u) (x₀ u) (mv u y) (hμ u) hD (ht u hu)).2.2]
  simp only [AdelicProductTestFunction]
  rw [R1, hp]
  by_cases h1 : ∀ u ∉ P, ∀ i, ‖pv u ((d⁻¹).val * y i)‖ ≤ 1
  · by_cases h2 : ∀ u ∈ P, ∀ a b, ‖t u * mv u y a b‖ ≤ ‖pv u D.val‖
    · rw [if_pos (hdi.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, Finset.prod_mul_distrib, psi_dotProduct_eq_prod_local hb hψ h0, map_prod]
      have e1 : Real.exp (((n * n : ℕ) : ℝ) * ln M) = _ := exp_mul_logNorm_eq_prod_pow hl P t ht M hM0' hM1 hM2' (n * n)
      rw [e1, scal P (fun u => ‖t u‖) (fun u => ((μ u) {x | ‖x‖ ≤ 1}).toReal) hBp (n * n)]
      simp only [smul_eq_mul]
      push_cast
      ring
    · rw [if_neg (fun h => h2 (hdi.1 h).2), if_pos h1, if_neg h2]; simp
  · rw [if_neg (fun h => h1 (hdi.1 h).1), if_neg h1, mul_zero]

end GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
