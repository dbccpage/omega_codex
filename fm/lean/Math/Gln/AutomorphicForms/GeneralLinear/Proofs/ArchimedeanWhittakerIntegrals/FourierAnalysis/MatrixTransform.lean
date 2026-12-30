import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.TracePairing

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

lemma gauss (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) :
    ∫ x : Mx n 𝕜, Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x‖ ^ 2) ∂muM μ n n = 1 := by
  have := h.1
  have e : ∀ x : Mx n 𝕜, Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x‖ ^ 2) =
      ∏ a, ∏ b, Real.exp (-Real.pi * dd 𝕜 * ‖x a b‖ ^ 2) := by
    intro x
    rw [normSq_symm]
    simp only [← Real.exp_sum, ← Finset.mul_sum]
    congr 1; ring
  simp only [e, muM]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
    (fun _ (y : Fin n → 𝕜) => ∏ b, Real.exp (-Real.pi * dd 𝕜 * ‖y b‖ ^ 2))]
  simp only [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin n => μ)
    (fun _ (y : 𝕜) => Real.exp (-Real.pi * dd 𝕜 * ‖y‖ ^ 2)), h.2, Finset.prod_const_one]

theorem core (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) : ∃ Ψ' : 𝓢(Mx n 𝕜, ℂ),
    (∀ y, Ψ' y = ∫ x, Ψ x * ek (of x * of y).trace ∂muM μ n n) ∧
      ∀ x, ∫ y, Ψ' y * ek (of y * of x).trace ∂muM μ n n = Ψ (-x) := by
  have := h.1
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have hg := gauss (n := n) μ h
  have hp : ∀ u v : RealEuclideanCoordinates 𝕜 (Fin n × Fin n), (fun x y : Mx n 𝕜 => ek (of x * of y).trace) (EuclideanToMatrixEquiv u) (EuclideanToMatrixEquiv v) =
      Complex.exp ((2 * Real.pi * ⟪u, ConjTransposeIsometry v⟫ : ℝ) * I) := fun u v => pairing u v
  have h1 := @GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.fourier_pair (RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) _ _ _ _ _ (Mx n 𝕜) _ _ _ _ EuclideanToMatrixEquiv ConjTransposeIsometry Am_Am
    (fun x y : Mx n 𝕜 => ek (of x * of y).trace) hp (muM μ n n) _
  have h2 := h1 hg
  exact h2 Ψ

theorem main : St_rc → MatrixSchwartzFourierInversion := by
  intro _ 𝕜 _ _ _ μ h n Ψ
  exact core μ h Ψ

end GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
