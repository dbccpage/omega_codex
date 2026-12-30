import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.StableBasis

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
  {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
  (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
  (D' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
  (hD' : ∀ a b, D' (a * b) = D' a * b + a * D' b)

theorem sliceIdempotentMatrix_mulVec_J (w : Fin n → polyradiusTateAlgebra C' g ρ) :
    (sliceIdempotentMatrix X J).mulVec (fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
      (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (J (w i))) =
    fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
      (J (X.e.mulVec w i)) := by
  funext i
  simp [sliceIdempotentMatrix, Matrix.mulVec, dotProduct, map_sum]

theorem sliceExtendedOperator_mem (v : Fin n → tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
    (hv : v ∈ LinearMap.range (sliceIdempotentMatrix X J).mulVecLin) :
    sliceExtendedOperator X J D' hD' v ∈ LinearMap.range (sliceIdempotentMatrix X J).mulVecLin := by
  refine ⟨sliceExtendedOperator X J D' hD' v, ?_⟩
  change (sliceIdempotentMatrix X J).mulVec _ = _
  have hcol : ∀ j, X.e.mulVec (X.U (X.col j)) = X.U (X.col j) := fun j => X.U_mem _ (by
    funext l
    have := congrFun (congrFun X.e_idem l) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, gaussPointOperatorData.col] using this)
  simp only [sliceExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_add, Matrix.mulVec_sum,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, sliceIdempotentMatrix_idem]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sliceIdempotentMatrix_mulVec_J, hcol j]

theorem sliceExtendedOperator_leib (f : tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (v : Fin n → tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
    (hv : v ∈ LinearMap.range (sliceIdempotentMatrix X J).mulVecLin) :
    sliceExtendedOperator X J D' hD' (f • v) = gaussFieldDerivation D' hD' f • v + f • sliceExtendedOperator X J D' hD' v := by
  obtain ⟨w, rfl⟩ := hv
  have hev : (sliceIdempotentMatrix X J).mulVec ((sliceIdempotentMatrix X J).mulVec w) = (sliceIdempotentMatrix X J).mulVec w := by
    rw [Matrix.mulVec_mulVec, sliceIdempotentMatrix_idem]
  change sliceExtendedOperator X J D' hD' (f • (sliceIdempotentMatrix X J).mulVec w) =
    gaussFieldDerivation D' hD' f • (sliceIdempotentMatrix X J).mulVec w + f • sliceExtendedOperator X J D' hD' ((sliceIdempotentMatrix X J).mulVec w)
  set u := (sliceIdempotentMatrix X J).mulVec w
  have hδ : (fun i => gaussFieldDerivation D' hD' ((f • u) i)) =
      gaussFieldDerivation D' hD' f • u + f • fun i => gaussFieldDerivation D' hD' (u i) := by
    funext i
    simp [gaussFieldDerivation_mul]
  simp only [sliceExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hδ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hev, smul_add, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  abel

theorem gaussFieldToSliceGaussField_Ut2
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
    (hJD : ∀ a, J (X.D a) = D' (J a))
    {b : Fin m → (Fin n → tateGaussField C' g ρ)} {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (hst : X.IsStable b A) (j : Fin m) :
    sliceExtendedOperator X J D' hD' (fun i => gaussFieldToSliceGaussField J hJ (b j i)) =
      ∑ l, gaussFieldToSliceGaussField J hJ (A l j : tateGaussField C' g ρ) • fun i => gaussFieldToSliceGaussField J hJ (b l i) := by
  rw [sliceExtendedOperator_gaussFieldToSliceGaussField X J D' hD' hJ hJD, hst.2.2 j]
  funext i
  simp [Finset.sum_apply, map_sum]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
