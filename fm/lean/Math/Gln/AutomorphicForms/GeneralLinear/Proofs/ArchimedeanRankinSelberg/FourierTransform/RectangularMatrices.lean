import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FourierTransform.TransposeMeasure

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.RectangularMatrixFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MatrixFourierTransform₃ GeneralLinearForms.Proofs₂.PartialFourierInversion

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem trR {p q : ℕ} (c : Fin p → Fin q → 𝕜) (b : Fin q → Fin p → 𝕜) : (of c * of b).trace = ∑ r : Fin p × Fin q, c r.1 r.2 * b r.2 r.1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; rfl

theorem core (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (p q : ℕ) (G : 𝓢(Fin p → Fin q → 𝕜, ℂ)) : ∃ G' : 𝓢(Fin q → Fin p → 𝕜, ℂ), (∀ b, G' b = Fr μ G b) ∧ ∀ c, Fr μ G' c = G (-c) := by
  have := h.1
  have j1 := isAddHaarMeasure_matrixMeasure₃ μ p q
  have g1 := gaussR μ h p q
  have hgen := gen (𝕜 := 𝕜) (ι := Fin p × Fin q) (V := Fin p → Fin q → 𝕜) (c1 p q) id (fun _ => rfl) (muM μ p q)
  obtain ⟨Z, h1, h2⟩ := hgen g1 G
  refine ⟨compCLMOfContinuousLinearEquiv ℂ (TransposeContinuousEquiv p q) Z, fun b => ?_, fun c => ?_⟩
  · show Z (TransposeContinuousEquiv p q b) = _
    rw [h1]
    unfold Fr
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show G x * ek (∑ r : Fin p × Fin q, x r.1 r.2 * b r.2 r.1) = G x * ek (of x * of b).trace
    rw [trR]
  · rw [← h2 c, ← map_matrixMeasure_transpose μ h p q]
    have e := integral_map_equiv (μ := muM μ q p) (TransposeContinuousEquiv (𝕜 := 𝕜) p q).toHomeomorph.toMeasurableEquiv (fun y => Z y * ek (∑ r, c1 p q y r * c1 p q c (id r)))
    refine Eq.trans ?_ e.symm
    unfold Fr
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    show Z (TransposeContinuousEquiv p q b) * ek (of b * of c).trace = Z (TransposeContinuousEquiv p q b) * ek (∑ r : Fin p × Fin q, b r.2 r.1 * c r.1 r.2)
    rw [trR, ← (Equiv.prodComm (Fin p) (Fin q)).sum_comp]; rfl

theorem main : ArchimedeanWhittakerIntegrals.St_rc → ArchimedeanRankinSelberg.St_fr := by
  intro _ 𝕜 _ _ _ μ h p q G
  exact core μ h p q G

end GeneralLinearForms.Proofs₂.RectangularMatrixFourierTransform
