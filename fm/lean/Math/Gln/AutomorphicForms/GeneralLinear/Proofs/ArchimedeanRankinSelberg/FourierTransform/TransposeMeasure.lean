import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SchwartzFunctions.PartialFourierInversion

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.RectangularMatrixFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MatrixFourierTransform₃ GeneralLinearForms.Proofs₂.PartialFourierInversion

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem uniq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (c : V ≃ₗ[ℝ] (ι → 𝕜)) (ν₁ ν₂ : Measure V)
    [ν₁.IsAddHaarMeasure] [ν₂.IsAddHaarMeasure] (h1 : ∫ x, Real.exp (-Real.pi * (dd 𝕜 * ∑ i, ‖c x i‖ ^ 2)) ∂ν₁ = 1)
    (h2 : ∫ x, Real.exp (-Real.pi * (dd 𝕜 * ∑ i, ‖c x i‖ ^ 2)) ∂ν₂ = 1) : ν₁ = ν₂ := by
  have : FiniteDimensional ℝ V := c.symm.finiteDimensional
  let L : RealEuclideanCoordinates 𝕜 ι ≃L[ℝ] V := (ScaledEuclideanCoordinateEquiv.trans c.symm).toContinuousLinearEquiv
  have hLs : ∀ x i, co (L.symm x) i = ((sq 𝕜 : ℝ) : 𝕜) * c x i := fun x i => rfl
  have hn : ∀ x, ‖L.symm x‖ ^ 2 = dd 𝕜 * ∑ i, ‖c x i‖ ^ 2 := fun x => by
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hLs, norm_mul, RCLike.norm_ofReal, abs_of_pos sq_pos, mul_pow, ← sq_mul]
    ring
  exact (GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.haar_eq_map L ν₁ (by simp only [hn]; exact h1)).trans (GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.haar_eq_map L ν₂ (by simp only [hn]; exact h2)).symm

def Tm (p q : ℕ) : (Fin q → Fin p → 𝕜) ≃ₗ[ℝ] (Fin p → Fin q → 𝕜) where
  toFun b := fun a k => b k a
  invFun c := fun k a => c a k
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def TransposeContinuousEquiv (p q : ℕ) : (Fin q → Fin p → 𝕜) ≃L[ℝ] (Fin p → Fin q → 𝕜) := (Tm p q).toContinuousLinearEquiv

def c1 (p q : ℕ) : (Fin p → Fin q → 𝕜) ≃ₗ[ℝ] (Fin p × Fin q → 𝕜) where
  toFun x := fun r => x r.1 r.2
  invFun f := fun a b => f (a, b)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem gaussR (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (p q : ℕ) : ∫ x : Fin p → Fin q → 𝕜, Real.exp (-Real.pi * (dd 𝕜 * ∑ r, ‖c1 p q x r‖ ^ 2)) ∂muM μ p q = 1 := by
  have := h.1
  have e : ∀ x : Fin p → Fin q → 𝕜, Real.exp (-Real.pi * (dd 𝕜 * ∑ r, ‖c1 p q x r‖ ^ 2)) = ∏ a, ∏ b, Real.exp (-Real.pi * dd 𝕜 * ‖x a b‖ ^ 2) := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    show -Real.pi * (dd 𝕜 * ∑ a, ∑ b, ‖x a b‖ ^ 2) = _
    ring
  simp only [e, muM]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin p => Measure.pi fun _ : Fin q => μ)
    (fun _ (y : Fin q → 𝕜) => ∏ b, Real.exp (-Real.pi * dd 𝕜 * ‖y b‖ ^ 2))]
  simp only [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin q => μ)
    (fun _ (y : 𝕜) => Real.exp (-Real.pi * dd 𝕜 * ‖y‖ ^ 2)), h.2, Finset.prod_const_one]

theorem map_matrixMeasure_transpose (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (p q : ℕ) : (muM μ q p).map (TransposeContinuousEquiv p q) = muM μ p q := by
  have := h.1
  have j1 := isAddHaarMeasure_matrixMeasure₃ μ p q
  have j2 := isAddHaarMeasure_matrixMeasure₃ μ q p
  have j3 : ((muM μ q p).map (TransposeContinuousEquiv p q)).IsAddHaarMeasure := (TransposeContinuousEquiv (𝕜 := 𝕜) p q).isAddHaarMeasure_map (muM μ q p)
  have hu := uniq (𝕜 := 𝕜) (ι := Fin p × Fin q) (V := Fin p → Fin q → 𝕜) (c1 p q) ((muM μ q p).map (TransposeContinuousEquiv p q)) (muM μ p q)
  have g1 := gaussR μ h p q
  have g2 := gaussR μ h q p
  refine hu ?_ g1
  have e := integral_map_equiv (μ := muM μ q p) (TransposeContinuousEquiv (𝕜 := 𝕜) p q).toHomeomorph.toMeasurableEquiv (fun x => Real.exp (-Real.pi * (dd 𝕜 * ∑ r, ‖c1 p q x r‖ ^ 2)))
  refine e.trans (Eq.trans ?_ g2)
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  show Real.exp (-Real.pi * (dd 𝕜 * ∑ r : Fin p × Fin q, ‖b r.2 r.1‖ ^ 2)) = Real.exp (-Real.pi * (dd 𝕜 * ∑ r : Fin q × Fin p, ‖b r.1 r.2‖ ^ 2))
  rw [← (Equiv.prodComm (Fin q) (Fin p)).sum_comp]; rfl

end GeneralLinearForms.Proofs₂.RectangularMatrixFourierTransform
