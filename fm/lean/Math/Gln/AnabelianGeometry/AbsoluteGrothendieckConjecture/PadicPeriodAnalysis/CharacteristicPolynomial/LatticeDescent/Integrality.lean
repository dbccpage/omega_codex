import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.IntegralityStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

theorem integralMatrixInvertibleOfDetNormOne_thm : integralMatrixInvertibleOfDetNormOne := by
  intro F _ _ m P hP
  have hdet : ((AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype P.det) = (P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype).det :=
    RingHom.map_det _ P
  have hn : ‖(P.det : F)‖ = 1 := by
    have : ((AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype P.det) = (P.det : F) := rfl
    rw [← this, hdet, hP]
  have hne : (P.det : F) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hinv : (P.det : F)⁻¹ ∈ AbsoluteGrothendieck.ultrametricUnitBallSubring F := by
    show ‖(P.det : F)⁻¹‖ ≤ 1
    rw [norm_inv, hn, inv_one]
  have hu : IsUnit P.det := by
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : AbsoluteGrothendieck.ultrametricUnitBallSubring F)) ?_
    ext1
    exact mul_inv_cancel₀ hne
  exact ⟨P⁻¹, Matrix.mul_nonsing_inv P hu, Matrix.nonsing_inv_mul P hu⟩

theorem extendedOperatorPreservesSections_thm : extendedOperatorPreservesSections := by
  intro C' _ _ g ρ _ n m X F₁ _ _ J D' hD' x hx
  set e' := X.e.map J
  set alg := algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
  have hcol : ∀ j, e'.mulVec (fun i => J (X.U (X.col j) i)) = fun i => J (X.U (X.col j) i) := by
    intro j
    have h1 := X.U_mem _ (X.col_mem j)
    funext i
    have := RingHom.map_mulVec J X.e (X.U (X.col j)) i
    rw [h1] at this
    exact this.symm
  have hidem : e' * e' = e' := by
    show X.e.map J * X.e.map J = X.e.map J
    rw [← Matrix.map_mul, X.e_idem]
  refine ⟨e'.mulVec (fun i => D' (x i)) + ∑ j, x j • fun i => J (X.U (X.col j) i), ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hidem, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hcol]
  · funext i
    simp only [sliceExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, gaussFieldDerivation_alg]
    congr 1
    have := RingHom.map_mulVec alg e' (fun i => D' (x i)) i
    rw [this]
    have hδ : (fun i => (gaussFieldDerivation D' hD') (alg (x i))) = ⇑alg ∘ fun i => D' (x i) := by
      funext j; exact gaussFieldDerivation_alg D' hD' (x j)
    rw [hδ]
    rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
