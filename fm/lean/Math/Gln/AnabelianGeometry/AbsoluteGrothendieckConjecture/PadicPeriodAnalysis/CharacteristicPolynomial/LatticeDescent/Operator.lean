import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.Intertwining
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.Lattice

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
  {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
  (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
  (D' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
  (hD' : ∀ a b, D' (a * b) = D' a * b + a * D' b)

def sliceIdempotentMatrix : Matrix (Fin n) (Fin n) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) :=
  X.e.map fun a => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (J a)

def sliceExtendedOperator : (Fin n → tateGaussField F₁ 1 (fun _ => (1 : ℝ))) →+ (Fin n → tateGaussField F₁ 1 (fun _ => (1 : ℝ))) where
  toFun v := (sliceIdempotentMatrix X J).mulVec (fun i => gaussFieldDerivation D' hD' (v i)) +
    ∑ j, v j • fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
      (J (X.U (X.col j) i))
  map_zero' := by
    simp only [Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
    exact Matrix.mulVec_zero _
  map_add' v w := by
    have h : (fun i => gaussFieldDerivation D' hD' (v i + w i)) =
        (fun i => gaussFieldDerivation D' hD' (v i)) + (fun i => gaussFieldDerivation D' hD' (w i)) := by
      funext i; simp [map_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [h, Matrix.mulVec_add]
    abel

theorem sliceExtendedOperator_gaussFieldToSliceGaussField
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
    (hJD : ∀ a, J (X.D a) = D' (J a)) (v : Fin n → tateGaussField C' g ρ) :
    sliceExtendedOperator X J D' hD' (fun i => gaussFieldToSliceGaussField J hJ (v i)) = fun i => gaussFieldToSliceGaussField J hJ (X.GaussFieldExtendedOperator v i) := by
  funext i
  simp only [sliceExtendedOperator, gaussPointOperatorData.GaussFieldExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_add, map_sum,
    map_mul, sliceIdempotentMatrix, gaussPointOperatorData.eK, gaussPointOperatorData.ι, gaussPointOperatorData.δ, Matrix.map_apply, gaussFieldToSliceGaussField_alg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gaussFieldToSliceGaussField_delta J hJ X.D X.D_leib D' hD' hJD]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
